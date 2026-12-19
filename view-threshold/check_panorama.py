#!/usr/bin/env python3
"""Recompute Table 1 from the saved rows or a pair of fresh JSONL runs."""

import json
import sys
from pathlib import Path
from statistics import mean


def main():
    if len(sys.argv) not in (1, 3) or not __debug__:
        raise SystemExit("Usage: python3 check_panorama.py [zhang.jsonl dino.jsonl]")
    root = Path(__file__).parent
    record = json.loads((root / "results_panorama.json").read_text())
    assert len(record["train"]) == len(record["test"]) == 16
    assert len(set(record["train"] + record["test"])) == 32
    methods = {} if sys.argv[1:] else record["encoders"]
    for filename in sys.argv[1:]:
        with open(filename) as source:
            header = json.loads(next(source))
            assert all(header[key] == record[key] for key in ("train", "test"))
            methods[header["checkpoint"]] = [json.loads(line) for line in source]

    assert methods.keys() == record["encoders"].keys()
    paper = (root / "view-threshold.tex").read_text()
    print("Whitening   Readout                 Zhang °   ≤10° %   DINO °   ≤10° %")
    readouts = {None: "Full width", "none": "Head alone", "fixed": "Head + fixed", "ours": "Head + corrected"}
    for transform, label in (("raw", "None"), ("marginal", "Ordinary"), ("residual", "Differences")):
        for penalty, readout in readouts.items():
            if transform == "marginal" and penalty:
                continue
            values = []
            for model in ("360-jepa-c-dinov3-l.pth", "facebook/dinov2-small"):
                rows = methods[model]
                group = [r for r in rows if r["transform"] == transform and r.get("penalty") == penalty]
                assert [r.get("seed") for r in group] == ([42, 43, 44] if penalty else [None])
                values.extend(f"{mean(r[k] for r in group):.2f}" for k in ("median_deg", "within10_pct"))
            print(f"{label:12}{readout:22}", *(v.rjust(8) for v in values))
            if transform == "residual" and penalty is None:
                values = [r"\textbf{" + v + "}" for v in values]
            assert " & ".join([label, readout, *values]) in paper

    for rows in methods.values():
        scene = {r["transform"]: r["scene_deg"] for r in rows if "scene_deg" in r}
        assert len(scene["raw"]) == len(scene["residual"]) == 16
        assert all(x < y for x, y in zip(scene["residual"], scene["raw"]))
    print("Table 1 matches. Both encoders improve on all 16 scenes at full width.")


if __name__ == "__main__":
    main()
