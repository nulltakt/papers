"""Exhaust the balanced codes on a 3 x 3 refresh chain using its full transition matrix."""

from itertools import combinations

import numpy as np

alpha, beta = 199 / 200, 98 / 99


def refresh(rate):
    return rate * np.eye(3) + (1 - rate) / 3


def balanced_codes():
    for first in combinations(range(9), 3):
        for second in combinations(sorted(set(range(9)) - set(first)), 3):
            z = np.zeros(9)
            z[list(first)], z[list(second)] = -1, 1
            yield z


def main():
    z = np.stack(list(balanced_codes())) / np.sqrt(2 / 3)
    assert z.shape == (1680, 9)
    tf = z @ np.kron(refresh(alpha), refresh(beta)).T
    a = (z.reshape(-1, 3, 3).mean(2)**2).mean(1)
    b = (z.reshape(-1, 3, 3).mean(1)**2).mean(1)
    background, task = np.isclose(a, 1), np.isclose(b, 1)
    assert background.sum() == task.sum() == 6
    for rho in (0, 1/10, 1/9, 1):
        # Each cue has probability 1/3 and each state has probability 1/9.
        prediction = tf @ refresh(rho).repeat(3, axis=0) / 3
        score = (tf**2).mean(1) - (prediction**2).mean(1)
        formula = alpha**2 * (1 - rho**2) * a + beta**2 * b + (alpha*beta)**2 * (1 - a - b)
        np.testing.assert_allclose(score, formula, atol=1e-14, rtol=0)
        selects_class = beta**2 > alpha**2 * (1 - rho**2)
        expected = task if selects_class else background
        assert np.array_equal(score.max() - score < 1e-13, expected)
        print(f"cue {rho:.6f} selects", "class" if selects_class else "background")

    for tau in ((alpha*beta + beta)/2, beta, (alpha + beta)/2):
        risk = ((tf - tau*z)**2).mean(1)
        best = risk - risk.min() < 1e-13
        assert best[task].all()
        if tau == beta:
            assert np.array_equal(best, task)
        else:
            assert best[np.isclose(b, 0)].any()
        print(f"shift {tau:.6f} gives {best.sum()} minimizers")


if __name__ == "__main__":
    main()
