"""Stratified radial sampling and the off-diagonal SIGReg estimator."""

import torch


def randomized_sigreg(x, num_proj=256, cells=16, *, generator=None):
    """Return the two-sided integral estimate per view, without the batch-size multiplier."""
    n, d = x.shape
    if n < 2 or cells < 1 or num_proj < 1:
        raise ValueError("Need at least two samples, one cell and one direction")
    u = torch.randn(d, num_proj, device=x.device, dtype=x.dtype)
    u = u / u.norm(dim=0, keepdim=True).clamp_min(1e-12)
    r = torch.rand(num_proj, cells, device=x.device, dtype=x.dtype, generator=generator)
    t = (torch.arange(cells, device=x.device) + r) * (3 / cells)
    g = torch.exp(-t.square() / 2)
    a = (x @ u).unsqueeze(-1) * t
    c, s = a.cos().mean(0), a.sin().mean(0)
    q = (c - g).square() + s.square() - (1 - c.square() - s.square()) / (n - 1)
    return 6 * (g * q).mean()


if __name__ == "__main__":
    torch.manual_seed(73)
    x = torch.randn(7, 3, dtype=torch.float64, requires_grad=True)
    state = torch.get_rng_state()
    loss = randomized_sigreg(x, 5, 4)
    torch.set_rng_state(state)
    u = torch.nn.functional.normalize(torch.randn(3, 5, dtype=x.dtype), dim=0)
    t = 0.75 * (torch.arange(4) + torch.rand(5, 4, dtype=x.dtype))
    g = torch.exp(-(t**2) / 2)
    h = torch.exp(1j * (x @ u).unsqueeze(-1) * t) - g
    i, j = torch.triu_indices(len(x), len(x), offset=1)
    oracle = 6 * (g * (h[i] * h[j].conj()).real).mean()
    torch.testing.assert_close(loss, oracle)
    torch.testing.assert_close(torch.autograd.grad(loss, x), torch.autograd.grad(oracle, x))
