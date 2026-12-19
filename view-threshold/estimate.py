"""Estimate Bayes accuracy from groups with a uniform latent class.

Floating-point polynomial roots can be ill-conditioned for large k or nearly repeated roots.
"""

import numpy as np


def estimate(groups, k):
    """Each row is an independent group of at least k integer-valued views."""
    x = np.asarray(groups)
    if not isinstance(k, (int, np.integer)) or k < 2 or x.ndim != 2 or not len(x) or x.shape[1] < k:
        raise ValueError("Expected a nonempty matrix with at least k >= 2 views per group")
    if not np.issubdtype(x.dtype, np.integer):
        raise ValueError("Encode the symbols as integers")

    # Unseen first symbols give the polynomial t^k and contribute zero.
    symbols, first = np.unique(x[:, 0], return_inverse=True)
    match = np.ones(len(x), dtype=bool)
    powers = np.empty((k, len(symbols)))
    coeff = np.ones((k + 1, len(symbols)))
    for j in range(1, k + 1):
        match &= x[:, j - 1] == x[:, 0]
        powers[j - 1] = (k / len(x)) * np.bincount(first[match], minlength=len(symbols))
        coeff[j] = -(coeff[:j] * powers[:j][::-1]).sum(axis=0) / j
    value = sum(np.roots(column).real.max() for column in coeff.T) / k
    return float(np.clip(value, 1 / k, 1))


if __name__ == "__main__":
    from example import P, Q, code, measure, triple_counts

    for name, rows in (("P", P), ("Q", Q)):
        counts = triple_counts(rows)
        groups = np.repeat(list(counts), list(counts.values()), axis=0)
        raw = estimate(groups, 3)
        encoded = estimate(np.asarray(code)[groups], 3)
        _, _, raw_exact, encoded_exact, _ = measure(rows)
        # A double root can lose about half the available digits in floating point.
        np.testing.assert_allclose(
            [raw, encoded], [float(raw_exact), float(encoded_exact)], rtol=0, atol=1e-7
        )
        print(f"{name}  {len(groups)} triples  input {raw:.7f}  encoded {encoded:.7f}")
