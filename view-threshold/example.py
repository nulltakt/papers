"""Reproduce the two-population example with exact arithmetic. Run with python3 example.py."""

from fractions import Fraction
from itertools import product

# Rows are equiprobable classes. Each entry is a count out of 12.
P = ((2, 5, 5), (5, 2, 5), (5, 5, 2))
Q = ((6, 3, 3), (3, 6, 3), (3, 3, 6))
symbols = range(3)
code = (2, -1, -1)  # h(x) = code[x] / sqrt(2)


def triple_counts(rows):
    """Multiplicities of ordered triples after discarding the class label."""
    return {
        (a, b, c): sum(row[a] * row[b] * row[c] for row in rows)
        for a, b, c in product(symbols, repeat=3)
    }


def accuracy(rows):
    """Choose the most likely class separately for each observed symbol."""
    return Fraction(sum(max(column) for column in zip(*rows)), sum(map(sum, rows)))


def measure(rows):
    if any(sum(row) != 12 for row in rows):
        raise ValueError("Each class must have 12 equally likely outcomes")
    triples = triple_counts(rows)
    total = sum(triples.values())
    pair = {
        (a, b): Fraction(sum(triples[a, b, c] for c in symbols), total)
        for a, b in product(symbols, repeat=2)
    }
    # A copy with probability 1/16, otherwise a fresh uniform draw.
    if any(48 * p != 5 + (a == b) for (a, b), p in pair.items()):
        raise AssertionError(f"Unexpected pair law: {pair}")

    # Compute the conditional mean of the target code at each observed code.
    head = {}
    for z in sorted(set(code)):
        events = [(p, code[b]) for (a, b), p in pair.items() if code[a] == z]
        head[z] = sum(p * target for p, target in events) / sum(p for p, _ in events)
    if sum(code) or sum(z * z for z in code) != 6 or any(16 * head[z] != z for z in head):
        raise AssertionError(f"Invalid whitening or prediction head: {head}")
    loss = sum(p * (head[code[a]] - code[b]) ** 2 for (a, b), p in pair.items()) / 2

    encoded = [[sum(row[x] for x in symbols if code[x] == z) for z in head] for row in rows]
    agreement = Fraction(sum(triples[x, x, x] for x in symbols), total)
    return pair, loss, accuracy(rows), accuracy(encoded), agreement


if __name__ == "__main__":
    results = {"P": measure(P), "Q": measure(Q)}
    pairs = results["P"][0]
    if pairs != results["Q"][0]:
        raise AssertionError("The two pair distributions differ")

    print("Joint probabilities of the two views in both populations")
    for a in symbols:
        print(" ".join(f"{str(pairs[a, b]):>5}" for b in symbols))
    print("\nOptimal head g(z) = z/16")
    print("Population  JEPA loss   Input  Encoded   Loss (pp)   Triple agreement")
    for name, (_, loss, raw, encoded, agreement) in results.items():
        gap = 100 * (raw - encoded)
        print(f"{name:10}  {str(loss):>9}  {str(raw):>6}  {str(encoded):>7}"
              f"  {float(gap):>10.4f}   {agreement * 288}/288")
        expected_raw = Fraction(5, 12) if name == "P" else Fraction(1, 2)
        expected_agreement = Fraction(43 if name == "P" else 45, 288)
        expected = (Fraction(255, 256), expected_raw, Fraction(5, 12), expected_agreement)
        if (loss, raw, encoded, agreement) != expected:
            raise AssertionError(f"Two-population example or triple agreement failed for {name}")
