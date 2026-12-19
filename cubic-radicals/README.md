# Rational Multiples of Cubes in Pure Cubic Fields

**Nulltakt** · 19 December 2026 · Research draft

[PDF](cubic-radicals.pdf) · [TeX](cubic-radicals.tex) · [Descent](CubicDescent.lean) · [Thue equations and classification](CubicRadicals.lean)

For a noncube integer $a$, write $w=\sqrt[3]{a}$ and $K=\mathbb Q(w)$. Then $1-w$ is a rational multiple of a cube in $K$ exactly when $a=2$ or $a=6860$.

For a primitive cube root of unity $\omega$ and $L=K(\omega)$, the same two integers satisfy $1-\omega w\in K^\times L^{\times 3}$. Infinitely many rational noncubes satisfy this second condition.

## Verification

Run from the repository root with the pinned Lean toolchain. On a fresh checkout run `lake exe cache get` first.

~~~sh
lake build CubicRadicals
lake env lean --trust=0 cubic-radicals/CubicDescent.lean
lake env lean --trust=0 cubic-radicals/CubicRadicals.lean
~~~

`CubicRadicals.rational_multiple` proves the opening statement. `CubicRadicals.classification` proves the second equivalence over the integers. `CubicRadicals.thue_solutions` proves the exhaustive list used in the descent, independently of [Hoshi’s Table 1](https://arxiv.org/abs/0810.3374). `CubicDescent.infinite_rational_radical_family` proves the rational construction and infinitude.

Rebuild the PDF with `tectonic cubic-radicals/cubic-radicals.tex`.
