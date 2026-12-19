#!/usr/bin/env python3
"""Direction matching on PanoEnhance-10K. Geometry and encoder adapted from 360-JEPA (MIT)."""

import argparse
import copy
import hashlib
import json
import math
from pathlib import Path

import numpy as np
import torch
from PIL import Image
from scipy.spatial.transform import Rotation
from torch.nn import functional as F

from sigreg import randomized_sigreg


def directions(height, width, device="cpu"):
    colat, lon = torch.meshgrid(
        (torch.arange(height) + 0.5) * math.pi / height,
        (torch.arange(width) + 0.5) * 2 * math.pi / width - math.pi,
        indexing="ij",
    )
    return torch.stack(
        (colat.sin() * lon.cos(), colat.sin() * lon.sin(), colat.cos()), -1
    ).to(device)


def warp(source, rays, rotation):
    v = torch.einsum("bij,hwj->bhwi", rotation, rays)
    width = source.shape[-1]
    x = torch.atan2(v[..., 1], v[..., 0]) / math.pi * width / (width + 2)
    y = 2 * v[..., 2].clamp(-1, 1).acos() / math.pi - 1
    padded = F.pad(source, (1, 1, 0, 0), mode="circular")
    return F.grid_sample(
        padded, torch.stack((x, y), -1), padding_mode="border", align_corners=False
    )


RAYS = directions(16, 32)
AREA = ((torch.arange(512) // 32 + 0.5) * math.pi / 16).sin()


def scenes(root, split, count):
    with (root / f"{split}.jsonl").open() as manifest:
        rows = [json.loads(next(manifest)) for _ in range(count)]
    images = []
    for row in rows:
        path = (root / row["paths"]["clean"]).resolve()
        if not path.is_relative_to(root.resolve()) or hashlib.sha256(path.read_bytes()).hexdigest() != row["output_sha256"]["clean"]:
            raise ValueError(f"Invalid image path or hash: {path}")
        with Image.open(path) as im:
            if im.width != 2 * im.height:
                raise ValueError(f"Expected 2:1 panorama: {path}")
            images.append(np.array(im.convert("RGB").resize((512, 256), Image.Resampling.BICUBIC)))
    x = torch.from_numpy(np.stack(images)).permute(0, 3, 1, 2).contiguous().float() / 255
    mean = torch.tensor([0.485, 0.456, 0.406])[:, None, None]
    std = torch.tensor([0.229, 0.224, 0.225])[:, None, None]
    return (x - mean) / std, rows


def encoder(checkpoint):
    if checkpoint is None:
        from transformers import AutoModel
        return AutoModel.from_pretrained(
            "facebook/dinov2-small", revision="ed25f3a31f01632728cabb09d1542f84ab7b0056", local_files_only=True
        ).eval()
    from transformers import DINOv3ViTConfig, DINOv3ViTModel
    with checkpoint.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != "33cf1b4d0d80dc419ec8a525fbe9d3e53f911261d993707f7cb526c72cb2f82f":
            raise ValueError("Expected the released 360-JEPA-C DINOv3-L checkpoint")
    model = DINOv3ViTModel(DINOv3ViTConfig(
        hidden_size=1024, intermediate_size=4096, num_hidden_layers=24,
        num_attention_heads=16, patch_size=16, num_register_tokens=4,
        layer_norm_eps=1e-5, rope_theta=100.0, pos_embed_rescale=2.0,
        key_bias=False, query_bias=True, value_bias=True,
        use_gated_mlp=False, layerscale_value=1.0,
    ))
    weights = torch.load(checkpoint, map_location="cpu", weights_only=True, mmap=True)
    state = {k.removeprefix("body."): v for k, v in weights.items()}
    if hasattr(model, "model"):
        state = {("model." + k if k.startswith("layer.") else k): v for k, v in state.items()}
    model.load_state_dict(state)
    return model.eval()


@torch.no_grad()
def features(model, images, rotations):
    def encode(x):
        if model.config.patch_size == 14:
            x = F.interpolate(x, (224, 448), mode="bicubic", antialias=True)
        prefix = 1 + getattr(model.config, "num_register_tokens", 0)
        return model(x).last_hidden_state[:, prefix:]

    pixels = directions(256, 512)
    outputs = []
    for batch in images.split(4):
        views = [encode(batch)]
        for r in rotations:
            views.append(encode(warp(batch, pixels, r.expand(len(batch), 3, 3))))
        outputs.append(torch.stack(views, dim=1))
    return torch.cat(outputs)


def fixed_sigreg(x):
    u = F.normalize(torch.randn(x.shape[1], 256), dim=0)
    t = torch.linspace(0, 3, 17)
    g = torch.exp(-t.square() / 2)
    weights = torch.full_like(t, 6 / 16)
    weights[[0, -1]] /= 2
    a = (x @ u).unsqueeze(-1) * t
    discrepancy = (a.cos().mean(0) - g).square() + a.sin().mean(0).square()
    return (discrepancy @ (weights * g)).mean()


def fit(train, rotations, seed, penalty):
    torch.manual_seed(seed)
    head = torch.nn.Linear(train.size(-1), 64)
    teacher = copy.deepcopy(head).requires_grad_(False)
    optimizer = torch.optim.AdamW(head.parameters(), lr=0.001, weight_decay=0.04)
    sampling = torch.Generator().manual_seed(1000 + seed)
    radii = torch.Generator().manual_seed(2000 + seed)
    batch = torch.arange(len(train))
    for _ in range(100):
        view = torch.randint(len(rotations), (len(train),), generator=sampling)
        ids = torch.multinomial(AREA, len(train) * 32, replacement=True, generator=sampling)
        ids = ids.view(len(train), 32)
        rotated = train[batch, 1 + view]
        student = head(rotated[batch[:, None], ids])
        target = F.layer_norm(teacher(train[:, 0]), (64,))
        grid = target.transpose(1, 2).reshape(len(train), 64, 16, 32)
        target = warp(grid, RAYS, rotations[view]).flatten(2).transpose(1, 2)
        target = F.layer_norm(target[batch[:, None], ids], (64,))
        loss = F.l1_loss(student, target)
        # One ray per panorama keeps within-scene pairs out of the U-statistic.
        if penalty == "fixed":
            loss = loss + 0.25 * fixed_sigreg(student[:, 0])
        elif penalty == "ours":
            loss = loss + 0.25 * randomized_sigreg(student[:, 0], generator=radii)
        optimizer.zero_grad()
        loss.backward()
        torch.nn.utils.clip_grad_norm_(head.parameters(), 1, error_if_nonfinite=True)
        optimizer.step()
        with torch.no_grad():
            for ema, p in zip(teacher.parameters(), head.parameters()):
                ema.lerp_(p, 0.004)
    return head


@torch.no_grad()
def evaluate(test, rotations, head):
    rays = RAYS.flatten(0, 1)
    truth = rays @ rotations.transpose(1, 2)
    errors = []
    for scene in test:
        z = F.normalize(head(scene), dim=-1)
        ids = (z[1:] @ z[0].T).argmax(-1)
        cos = (truth * rays[ids]).sum(-1)
        errors.append(cos.clamp(-1, 1).acos().rad2deg())
    errors = torch.stack(errors)
    values, order = errors.flatten().sort()
    total = AREA.expand_as(errors).flatten()[order].cumsum(0, dtype=torch.float64)
    median = values[torch.searchsorted(total, total[-1] / 2)]
    hits = ((errors <= 10) * AREA).sum(-1).mean(-1) * 100 / AREA.sum()
    return dict(median_deg=median.item(), within10_pct=hits.mean().item(), by_scene_pct=hits.tolist())


def differences(train, tilts):
    n, _, _, d = train.shape
    field = train[:, 0].transpose(1, 2).reshape(n, d, 16, 32)
    targets = [warp(field, RAYS, r.expand(n, 3, 3)).flatten(2).transpose(1, 2) for r in tilts]
    return train[:, 1:] - torch.stack(targets, dim=1)


def whitening(samples):
    x = samples.flatten(0, -2)
    x = x - x.mean(0)
    gram = x.T @ x
    scale = gram.diag().mean()
    if not torch.isfinite(scale) or scale <= 0:
        raise ValueError("Expected finite samples with positive total variance")
    values, basis = torch.linalg.eigh(gram / scale)
    transform = (basis * (values + 0.1).rsqrt()) @ basis.T
    assert torch.isfinite(transform).all()
    return transform


def compare(train, tilts, test, rotations):
    for name in ("raw", "marginal", "residual"):
        x, y = train, test
        if name != "raw":
            w = whitening(train if name == "marginal" else differences(train, tilts))
            x, y = train @ w, test @ w
        identity = torch.nn.Identity()
        scores = evaluate(y, rotations, identity)
        scores["scene_deg"] = [evaluate(s[None], rotations, identity)["median_deg"] for s in y]
        yield dict(transform=name, **scores)
        if name == "marginal":
            continue
        for seed in (42, 43, 44):
            for penalty in ("none", "fixed", "ours"):
                head = fit(x, tilts, seed, penalty)
                yield dict(transform=name, seed=seed, penalty=penalty, **evaluate(y, rotations, head))


def demo():
    torch.manual_seed(42)
    samples = torch.randn(48, 6, dtype=torch.float64)
    w = whitening(samples)
    c = torch.cov(samples.T)
    eye = torch.eye(6, dtype=c.dtype)
    torch.testing.assert_close(w.T @ (c / c.diag().mean() + 0.1 * eye) @ w, eye)
    yaw = torch.tensor(Rotation.from_euler("z", 90, degrees=True).as_matrix()).float()[None]
    test = torch.stack((RAYS, RAYS.roll(-8, dims=1))).reshape(1, 2, 512, 3)
    assert differences(test, yaw).abs().max() < 1e-5
    assert evaluate(test, yaw, torch.nn.Identity())["median_deg"] < 0.1
    print("Synthetic rotation and whitening checks passed. Use --help for the full experiment.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path, nargs="?", help="Dataset root. Omit for the synthetic check.")
    parser.add_argument("checkpoint", type=Path, nargs="?", help="360-JEPA-C DINOv3-L weights. Omit to use cached DINOv2-S.")
    args = parser.parse_args()
    if args.data is None:
        demo()
        raise SystemExit
    root, checkpoint = args.data, args.checkpoint
    train, tr = scenes(root, "train", 16)
    test, te = scenes(root, "test", 24)
    if len({r["collection"] for r in tr + te}) != 40:
        raise ValueError("Capture sequences must be disjoint")
    tilts = torch.tensor(Rotation.from_euler("xy", [[45, 0], [-45, 0], [0, 45], [0, -45]],
                                            degrees=True).as_matrix()).float()
    rotations = torch.tensor(Rotation.random(16, random_state=731).as_matrix()).float().transpose(1, 2)
    model = encoder(checkpoint)
    name = checkpoint.name if checkpoint else "facebook/dinov2-small"
    print(json.dumps(dict(checkpoint=name, train=[r["id"] for r in tr], test=[r["id"] for r in te[8:]])))
    x = features(model, train, tilts)
    # The first eight test scenes were used for method selection.
    y = features(model, test[8:], rotations)
    for row in compare(x, tilts, y, rotations):
        print(json.dumps(row, allow_nan=False), flush=True)
