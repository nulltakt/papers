# Composite Divisors of $n!+1$

**Nulltakt** · 18 December 2026 · Research draft

[PDF](factorial-divisors.pdf) · [TeX](factorial-divisors.tex) · [Lean](FactorialDivisors.lean)

We bound the number of distinct composite divisors below $X$ of the sequence $n!+1$ by $O(X/\log X)$. Jain's preprint gives $O(X/\sqrt{\log X\,\log\log X})$. For powerful divisors, we prove $O(\sqrt X/\log X)$. The subpolynomial bound asked for in Erdős Problem #1073 remains open. [Jain's preprint](https://aixiv.online/abs/2612.04324) · [Problem #1073](https://www.erdosproblems.com/1073)

## Verification

From the repository root run `lake env lean --trust=0 erdos-1073/FactorialDivisors.lean`. The checked declarations are `Erdos1073.count_bound`, `erdos1073_composite_factorial_plus_one_explicit`, and `erdos1073_powerful_divisors_le_sqrt_x_over_log_x`.

To regenerate the PDF run `tectonic erdos-1073/factorial-divisors.tex`.
