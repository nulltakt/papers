#!/usr/bin/env python3
"""Exact finite comparison for Chen's refresh process. Requires NumPy."""

from fractions import Fraction as F
from itertools import combinations
from math import lcm

import numpy as np

ALPHA, BETA = F(199, 200), F(98, 99)
SCALE = lcm(ALPHA.denominator, BETA.denominator, (ALPHA * BETA).denominator)
GAP = min((ALPHA - BETA)**2, (BETA - ALPHA * BETA)**2)


def recover(apply, probe, k):
    """Apply the two unwanted spectral factors to a centered probe."""
    for root in (ALPHA * BETA, ALPHA):
        probe = apply(probe) - int(SCALE * root) * probe
    levels, code, counts = np.unique(probe, return_inverse=True, return_counts=True)
    if len(levels) != k or not np.all(counts == counts[0]):
        raise ValueError("Tied projected class means. Use a different probe.")
    return code


def scores(code):
    """Rows index backgrounds. Columns index current classes. Scores use exact fractions."""
    m, k = code.shape
    z = 2 * code - (k - 1)
    energy = int((z * z).sum())
    a = F(int((z.sum(1)**2).sum()), k * energy)
    b = F(int((z.sum(0)**2).sum()), m * energy)
    residual = (ALPHA - BETA)**2 * a + (BETA * (1 - ALPHA))**2 * (1 - a - b)
    joint = np.bincount((k * code + np.arange(k)).ravel(), minlength=k*k).reshape(k, k)
    assert np.all(joint.sum(1) == m)
    accuracy = (1 - BETA) / k + BETA * F(int(joint.max(1).sum()), m*k)
    loss = BETA + (1 - BETA) / k - accuracy
    bound = BETA * (k*k - 1) * residual / (6 * GAP)
    assert 0 <= loss <= bound
    return accuracy, residual, loss, bound


def main():
    m, k = 10_000, 100
    rng = np.random.default_rng(42)
    order = rng.permutation(m*k)

    def apply(v):
        # Centering cancels the term in which both factors refresh.
        x = v[order].reshape(m, k)
        rows, cols = x.sum(1, keepdims=True), x.sum(0, keepdims=True)
        assert x.sum() == 0 and not (rows % k).any() and not (cols % m).any()
        out = np.empty_like(v)
        out[order] = (int(SCALE * ALPHA * BETA) * x
                      + int(SCALE * ALPHA * (1 - BETA)) * (rows // k)
                      + int(SCALE * (1 - ALPHA) * BETA) * (cols // m)).ravel()
        return out

    probe = m * (2 * np.arange(m*k, dtype=np.int64) + 1 - m*k)
    task = recover(apply, probe, k)[order].reshape(m, k)
    background = np.broadcast_to(np.arange(m)[:, None] % k, (m, k))
    assert np.array_equal(np.sort(task.ravel()), np.sort(background.ravel()))
    before, after = scores(background), scores(task)
    assert before[0] == F(1, 100) and after[:2] == (F(99, 100), 0)
    print(f"{m*k:,} states, {k} equally frequent levels, same next-class task")
    print(f"Background optimum of white self-prediction  {before[0]}")
    print(f"Targeted residual optimum                   {after[0]}")

    swap = np.tile(np.arange(k), (m, 1))
    swap[:m//2, :2] = [1, 0]
    _, _, loss, bound = scores(swap)
    assert loss == bound == BETA / k
    print(f"Adjacent-swap witness, loss = bound          {loss}")

    optima = 0
    for ones in combinations(range(8), 4):
        code = np.zeros(8, dtype=int)
        code[list(ones)] = 1
        _, risk, loss, _ = scores(code.reshape(4, 2))
        assert (risk == 0) == (loss == 0)
        optima += risk == 0
    assert optima == 2
    print("All 70 balanced binary tables checked. Both minimizers retain the task.")


if __name__ == "__main__":
    main()
