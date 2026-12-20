# Equivariant Logarithms for Squarefree Algebras

**Nulltakt** · 20 December 2026 · Research draft

[PDF](squarefree-units.pdf) · [TeX](squarefree-units.tex) · [Lean](SquarefreeUnits.lean)

Let $J$ be the ideal of elements killed by 2 in a commutative ring $R$. In two variables the linear-term projection on principal units admits an equivariant group section precisely when every element of $J$ is idempotent. In three or more variables a section exists precisely when $J=0$.

In two variables a polynomial section additionally requires $J$ to have its own multiplicative identity. These conditions suffice and determine a unique section arising from graded divided powers. The paper gives a ring where polynomial sections exist at every maximal localization and fail to exist globally.

## Scope of the Lean proof

Lean starts from the multiplication and substitution equations for $1+rx+sy+q(r,s)xy$. When $J$ is Boolean, the solutions correspond to additive retractions $L$ onto $J$ satisfying $L(ur)=L(r)$ for every unit $u$. The correspondence is $q(r,s)=rs+L(r)+L(s)$.

A third-variable shear imposes $tL(r)=0$ for every $t\in J$ and $r\in R$. Lean proves that the enlarged system has a solution exactly when $J=0$.

For polynomial sections, Lean proves that $L(r)=L(1)r$ and establishes existence and uniqueness of the coefficient function on $R^2$ under the stated conditions. It also proves the cofactor and Cramer identities for composition in rank three, including singular substitutions.

The manuscript derives the coefficient equations from the algebra. The quotient description via $R/K$, the general product-coordinate transformation, the divided-power interpretation, the localization example, the finite-field comparison and the application to words also lie outside the formalization.

## Verification

Run from the repository root using the pinned toolchain. On a fresh checkout, run `lake exe cache get` first.

```sh
lake env lean --trust=0 -DwarningAsError=true squarefree-units/SquarefreeUnits.lean
tectonic squarefree-units/squarefree-units.tex
```
