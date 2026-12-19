# Ordered Representations in Coprime Sumsets

**Nulltakt** · 18 December 2026 · Research draft

[PDF](coprime-sumsets.pdf) · [TeX](coprime-sumsets.tex) · [Lean](CoprimeSumsets.lean)

For subsets $A,B$ of $\{1,\ldots,X\}$ with pairwise coprime distinct sums, we bound ordered pairs giving composite sums by $(2+o(1))X/\log X$ and all pairs by $(\pi^4/9+O(1/\log X))X$. The infinite-set growth question remains open. [Problem #432](https://www.erdosproblems.com/432)

## Verification

From the repository root run `lake env lean --trust=0 erdos-432/CoprimeSumsets.lean`. The checked declarations `Erdos432.divisiblePairs_card_le` and `Erdos432.compositePairs_card_le` prove the finite counting inequalities. The manuscript supplies the prime number theorem and large-sieve steps of the two asymptotic bounds.

To regenerate the PDF run `tectonic erdos-432/coprime-sumsets.tex`.
