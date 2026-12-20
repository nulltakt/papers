import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry

/-!
# Equivariant sections and the exterior square

## Reading guide

Let R be a commutative ring and J = {t ∈ R | 2t = 0}. The variables x and y
commute and satisfy x² = y² = 0. Lifting rx + sy to a principal unit leaves
one choice, the coefficient q(r,s) in 1 + rx + sy + q(r,s)xy.

* **Equivariant sections.** Multiplication and exchange of generators give
  q(r,s) = rs + L(r) + L(s), where L(r) = q(0,r) is additive. Shears and
  scalings force L to retract R onto J and every element of J to be idempotent.
  Conversely, when J is Boolean, multiplication embeds J into the space of
  functions J → J. Splitting this inclusion over the two-element field gives L.
  A shear involving a third generator forces t L(r) = 0 for t ∈ J. Taking
  r = t then gives t = 0.
* **Polynomial sections.** Polynomials preserve congruences. Comparing r
  with tr for each idempotent t ∈ J forces L(r) = L(1)r and makes L(1)
  a multiplicative identity for J.
* **Rank three.** In the basis yz, zx, xy the quadratic correction transforms
  under composition by the cofactor matrix. Cramer's identity follows by
  multiplying by the transpose of the outer matrix.
-/

namespace SquarefreeUnits

variable {R : Type*} [CommRing R]

/-! ## What the two axes determine

A change of generators sends x to ax + cy and y to bx + dy.
The squares vanish exactly when 2ac = 2bd = 0. The new coefficient of
xy in the product of the generators is ad + bc, the permanent.
-/

/-- The two equations for the xy coefficient of an equivariant group section. -/
structure SectionLaw (q : R → R → R) : Prop where
  /-- Multiplying two lifts contributes the two cross terms to xy. -/
  product (r s r' s' : R) :
    q (r + r') (s + s') = q r s + q r' s' + r * s' + r' * s
  /-- Substitution into the lift agrees with lifting the transformed linear form. -/
  change (a b c d : R) (det : IsUnit (a * d - b * c))
      (first : 2 * (a * c) = 0) (second : 2 * (b * d) = 0) (r s : R) :
    q (a * r + b * s) (c * r + d * s) = (a * d + b * c) * q r s

/-- The 2-torsion ideal is Boolean. It need not have its own identity. -/
def BooleanTorsion (R : Type*) [CommRing R] : Prop :=
  ∀ t : R, 2 * t = 0 → t ^ 2 = t

variable {q : R → R → R}

/-- The shear x ↦ x + ty fixes xy. Multiplicativity then determines L(tr),
since the sign of tr² is immaterial when 2t = 0. -/
private lemma shear (law : SectionLaw q) {t : R} (ht : 2 * t = 0) (r : R) :
    q 0 (t * r) = t * r ^ 2 := by
  have shear_fixes_coefficient : q r (t * r) = q r 0 := by
    simpa using law.change 1 0 t 1 (by simp) (by simpa) (by simp) r 0
  have product := law.product r 0 0 (t * r)
  simp only [add_zero, zero_add, zero_mul, shear_fixes_coefficient] at product
  linear_combination -product - r ^ 2 * ht

private lemma fixes_torsion (law : SectionLaw q) {t : R} (ht : 2 * t = 0) :
    q 0 t = t := by
  simpa using shear law ht 1

/-- Scaling x fixes the input ry and scales the output coefficient.
Scaling y by the same unit therefore leaves the axis function unchanged. -/
private lemma scale (law : SectionLaw q) {u : R} (hu : IsUnit u) (r : R) :
    q 0 (u * r) = q 0 r := by
  have scale_x : q 0 r = u * q 0 r := by
    simpa using law.change u 0 0 1 (by simpa) (by simp) (by simp) 0 r
  simpa [← scale_x] using law.change 1 0 0 u (by simpa) (by simp) (by simp) 0 r

/-- Once the shear forces t³ = t², the square-zero difference t − t²
gives a unit whose diagonal action forces that difference to vanish. -/
theorem boolean_of_section (law : SectionLaw q) : BooleanTorsion R := by
  intro t ht
  have square_torsion : 2 * (t * t) = 0 := by rw [← mul_assoc, ht, zero_mul]
  have square_eq_cube : t * t = t * t ^ 2 := by
    calc
      t * t = q 0 (t * t) := (fixes_torsion law square_torsion).symm
      _ = t * t ^ 2 := shear law ht t
  let defect := t - t * t
  have defect_torsion : 2 * defect = 0 := by
    unfold defect
    rw [mul_sub, ht, square_torsion, sub_zero]
  have square_zero : defect ^ 2 = 0 := by
    unfold defect
    linear_combination (1 - t) * square_eq_cube
  have unit : IsUnit (1 + defect) := by
    refine isUnit_iff_exists_inv.mpr ⟨1 - defect, ?_⟩
    linear_combination -square_zero
  -- Unit invariance and additivity give L(t − t²) = 0. The shear gives L(t − t²) = t − t².
  have invariant := scale law unit 1
  rw [mul_one] at invariant
  have additive := law.product 0 1 0 defect
  simp only [add_zero, invariant, fixes_torsion law defect_torsion, zero_mul] at additive
  unfold defect at additive
  linear_combination additive

/-- The two axes agree by exchange of generators. Their product determines
the coefficient at every other input. -/
theorem coefficient_formula (law : SectionLaw q) (r s : R) :
    q r s = r * s + q 0 r + q 0 s := by
  have swap : q r 0 = q 0 r := by
    simpa using law.change 0 1 1 0 (by simp) (by simp) (by simp) 0 r
  have product := law.product r 0 0 s
  simp only [add_zero, zero_add, swap, zero_mul] at product
  linear_combination product

/-- An additive map R → J that fixes J pointwise and is invariant under units.
Writing the codomain as R keeps all products in the ambient ring. -/
structure Retraction (L : R →+ R) : Prop where
  range (r : R) : 2 * L r = 0
  fixes (t : R) : 2 * t = 0 → L t = t
  invariant (u : R) : IsUnit u → ∀ r : R, L (u * r) = L r

/-- Restriction to the y-axis gives the additive parameter. Negating x fixes
the input and reverses the sign of the coefficient, so its values lie in J. -/
theorem retraction_of_section (law : SectionLaw q) :
    ∃ L : R →+ R, Retraction L ∧ ∀ r s, q r s = r * s + L r + L s := by
  let L : R →+ R := {
    toFun := q 0
    map_zero' := fixes_torsion law (mul_zero 2)
    map_add' := fun r s => by simpa using law.product 0 r 0 s }
  have lands_in_torsion (r : R) : 2 * L r = 0 := by
    change 2 * q 0 r = 0
    have sign : q 0 r = -q 0 r := by
      simpa using law.change (-1) 0 0 1 (by simp) (by simp) (by simp) 0 r
    linear_combination sign
  have retracts : Retraction L := {
    range := lands_in_torsion
    fixes _ ht := fixes_torsion law ht
    invariant _ hu := scale law hu }
  exact ⟨L, retracts, coefficient_formula law⟩

/-! ## Constructing a retraction

For Boolean J, multiplication by t ∈ J sends r² and r to the same element.
It follows that every unit acts trivially on J. These two identities replace
division by 2 throughout the converse.
-/

private lemma torsion_mul_square (isBoolean : BooleanTorsion R) {t : R} (ht : 2 * t = 0) (r : R) :
    t * r ^ 2 = t * r := by
  have idempotent := isBoolean (t * r) (by rw [← mul_assoc, ht, zero_mul])
  rwa [mul_pow, isBoolean t ht] at idempotent

private lemma unit_fixes (isBoolean : BooleanTorsion R) {t u : R} (ht : 2 * t = 0)
    (hu : IsUnit u) : t * u = t := by
  apply hu.mul_left_inj.mp
  rw [mul_assoc, ← pow_two, torsion_mul_square isBoolean ht]

/-- Multiplication on the 2-torsion J gives a map R → (J → J).
Its restriction to J is injective since evaluating at t recovers t² = t.
A linear left inverse on this function space produces an invariant retraction
without assuming that J is a direct summand as an R-module. -/
theorem exists_retraction (isBoolean : BooleanTorsion R) : ∃ L : R →+ R, Retraction L := by
  let J : AddSubgroup R := {
    carrier := {t | 2 * t = 0}
    zero_mem' := mul_zero 2
    add_mem' := fun {a b} ha hb => by
      change 2 * (a + b) = 0
      rw [mul_add, show 2 * a = 0 from ha, show 2 * b = 0 from hb, add_zero]
    neg_mem' := fun {a} ha => by
      change 2 * -a = 0
      rw [mul_neg, show 2 * a = 0 from ha, neg_zero] }
  let : Module (ZMod 2) J := AddCommGroup.zmodModule (fun t => by
    apply Subtype.ext
    rw [two_nsmul]
    change (t : R) + t = 0
    rw [← two_mul]
    exact t.property)
  -- The full function space J → J is a vector space by pointwise operations.
  let act : R →+ (J → J) := {
    toFun := fun r t => ⟨(t : R) * r, by
      change 2 * ((t : R) * r) = 0
      rw [← mul_assoc, show 2 * (t : R) = 0 from t.property, zero_mul]⟩
    map_zero' := by funext t; exact Subtype.ext (mul_zero (t : R))
    map_add' := fun r s => by funext t; exact Subtype.ext (mul_add (t : R) r s) }
  let embedding := (act.comp J.subtype).toZModLinearMap 2
  have injective : LinearMap.ker embedding = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t acts_by_zero
    have square_zero : (t : R) * t = 0 := congrArg Subtype.val (congrFun acts_by_zero t)
    rw [← pow_two, isBoolean t t.property] at square_zero
    exact Subtype.ext square_zero
  -- The projection splits an inclusion of vector spaces over the two-element field.
  obtain ⟨project, left_inverse⟩ := embedding.exists_leftInverse_of_injective injective
  let L := J.subtype.comp (project.toAddMonoidHom.comp act)
  refine ⟨L, fun r => (project (act r)).property, ?_, ?_⟩
  · intro t ht
    exact congrArg Subtype.val (LinearMap.congr_fun left_inverse (⟨t, ht⟩ : J))
  · intro u hu r
    have same_action : act (u * r) = act r := by
      funext t
      apply Subtype.ext
      change (t : R) * (u * r) = (t : R) * r
      rw [← mul_assoc, unit_fixes isBoolean (show 2 * (t : R) = 0 from t.property) hu]
    exact congrArg (fun f => (project f : R)) same_action

/-! ## Checking a general change of generators

Assume J is Boolean. For a column (a,c), invertibility gives am + cn = 1
for some m,n, and (ax + cy)² = 0 gives ac ∈ J. Together these conditions
make a + c − ac a unit. Invariance under this unit gives the coefficient
equation on that column.
-/

/-- If ac belongs to the Boolean ideal J, multiplication by a fixes ac. -/
private lemma entry_fixes_product (isBoolean : BooleanTorsion R) {a c : R} (ht : 2 * (a * c) = 0) :
    (a * c) * a = a * c := by
  calc
    (a * c) * a = (a * c) ^ 2 * a := by rw [isBoolean _ ht]
    _ = (a * c) * a ^ 2 * c := by ring
    _ = (a * c) ^ 2 := by rw [torsion_mul_square isBoolean ht]; ring
    _ = a * c := isBoolean _ ht

/-- For ac in the Boolean ideal J, multiplying a or c by a + c − ac
squares that entry. Squaring am + cn = 1 then gives the inverse am² + cn². -/
private lemma column_unit (isBoolean : BooleanTorsion R) {a c m n : R}
    (ht : 2 * (a * c) = 0) (span : a * m + c * n = 1) : IsUnit (a + c - a * c) := by
  have pa : (a + c - a * c) * a = a ^ 2 := by
    linear_combination -entry_fixes_product isBoolean ht
  have pc : (a + c - a * c) * c = c ^ 2 := by
    have swapped : 2 * (c * a) = 0 := by rwa [mul_comm c a]
    linear_combination -entry_fixes_product isBoolean swapped
  refine isUnit_iff_exists_inv.mpr ⟨a * m ^ 2 + c * n ^ 2, ?_⟩
  rw [mul_add, ← mul_assoc, pa, ← mul_assoc, pc]
  calc
    a ^ 2 * m ^ 2 + c ^ 2 * n ^ 2 = (a * m + c * n) ^ 2 := by
      linear_combination -m * n * ht
    _ = 1 := by rw [span, one_pow]

/-- For the lift of rx, the mixed term ac r² cancels the change in L. -/
private lemma column_value (isBoolean : BooleanTorsion R) {L : R →+ R} (retracts : Retraction L)
    {a c m n : R} (ht : 2 * (a * c) = 0) (span : a * m + c * n = 1) (r : R) :
    a * r * (c * r) + L (a * r) + L (c * r) = L r := by
  have value := retracts.invariant _ (column_unit isBoolean ht span) r
  rw [sub_mul, add_mul, map_sub, map_add,
    retracts.fixes (a * c * r) (by rw [← mul_assoc, ht, zero_mul])] at value
  linear_combination value + torsion_mul_square isBoolean ht r + r * ht

/-- The mixed term transforms by the permanent. It differs from the determinant
by 2bc, so both act identically on J. The determinant is a unit and fixes
the Boolean ideal J pointwise. -/
theorem section_of_retraction (isBoolean : BooleanTorsion R) {L : R →+ R} (retracts : Retraction L) :
    SectionLaw (fun r s => r * s + L r + L s) := by
  constructor
  · intro r s r' s'
    simp only [map_add]
    ring
  · intro a b c d det first second r s
    -- The rows of the inverse exhibit both columns as unimodular.
    obtain ⟨k, inverse_det⟩ := det.exists_right_inv
    have first_column := column_value isBoolean retracts first
      (show a * (d * k) + c * (-b * k) = 1 by linear_combination inverse_det) r
    have second_column := column_value isBoolean retracts second
      (show b * (-c * k) + d * (a * k) = 1 by linear_combination inverse_det) s
    have permanent_fixes (w : R) : (a * d + b * c) * L w = L w := by
      linear_combination unit_fixes isBoolean (retracts.range w) det + b * c * retracts.range w
    simp only [map_add]
    linear_combination first_column + second_column - permanent_fixes r - permanent_fixes s

/-! ## Classification and the third-variable obstruction -/

/-- The function on one axis recovers the unique additive parameter.
The Boolean condition is needed even when a retraction exists. -/
theorem section_iff_unique_retraction (q : R → R → R) :
    SectionLaw q ↔ BooleanTorsion R ∧
      ∃! L : R →+ R, Retraction L ∧ ∀ r s, q r s = r * s + L r + L s := by
  constructor
  · intro law
    obtain ⟨L, retracts, formula⟩ := retraction_of_section law
    refine ⟨boolean_of_section law, L, ⟨retracts, formula⟩, ?_⟩
    rintro M ⟨_, other⟩
    ext r
    simpa using (other 0 r).symm.trans (formula 0 r)
  · rintro ⟨isBoolean, L, ⟨retracts, formula⟩, _⟩
    rw [show q = fun r s => r * s + L r + L s from funext fun r => funext (formula r)]
    exact section_of_retraction isBoolean retracts

/-- Exact classification for the two-variable algebra in monomial coordinates. -/
theorem two_variables (R : Type*) [CommRing R] :
    (∃ q : R → R → R, SectionLaw q) ↔ BooleanTorsion R := by
  constructor
  · rintro ⟨q, law⟩
    exact boolean_of_section law
  · intro isBoolean
    obtain ⟨L, retracts⟩ := exists_retraction isBoolean
    exact ⟨_, section_of_retraction isBoolean retracts⟩

/-- In the lift of r y, the substitution x ↦ x + t z adds t q(0,r)
to the yz coefficient. Invariance under this one family of shears,
together with the two-variable equations, detects all 2-torsion. -/
theorem third_variable (R : Type*) [CommRing R] :
    (∃ q : R → R → R, SectionLaw q ∧ ∀ t : R, 2 * t = 0 → ∀ r, t * q 0 r = 0) ↔
      ∀ t : R, 2 * t = 0 → t = 0 := by
  constructor
  · rintro ⟨q, law, extra⟩ t ht
    have zero := extra t ht t
    rwa [fixes_torsion law ht, ← pow_two, boolean_of_section law t ht] at zero
  · intro noTorsion
    have isBoolean : BooleanTorsion R := by
      intro t ht
      rw [noTorsion t ht, zero_pow (by decide : 2 ≠ 0)]
    obtain ⟨q, law⟩ := (two_variables R).mpr isBoolean
    exact ⟨q, law, fun t ht r => by rw [noTorsion t ht, zero_mul]⟩

/-! ## Polynomial sections

For an idempotent t ∈ J, multiplication by t kills r − tr. If the axis
function L preserves congruences, t also kills L(r) − L(tr). Since the
retraction fixes tr, this gives t L(r) = tr. Setting r = 1 gives t L(1) = t.
-/

/-- An identity e belongs to J and fixes every element of J by multiplication.
This convention gives the zero ideal the identity zero. -/
def TorsionIdentity (e : R) : Prop :=
  2 * e = 0 ∧ ∀ t : R, 2 * t = 0 → e * t = t

/-- A congruence-preserving retraction onto Boolean J is multiplication
by the identity of J. It suffices to test each pair r,s modulo r − s. -/
theorem congruence_forces_projection {L : R →+ R} (isBoolean : BooleanTorsion R)
    (retracts : Retraction L) (congruent : ∀ r s : R, r - s ∣ L r - L s) :
    TorsionIdentity (L 1) ∧ ∀ r, L r = L 1 * r := by
  have restrict (t : R) (ht : 2 * t = 0) (r : R) : t * L r = t * r := by
    have absorbs : t * (t * r) = t * r := by rw [← mul_assoc, ← pow_two, isBoolean t ht]
    have fixed : L (t * r) = t * r :=
      retracts.fixes _ (by rw [← mul_assoc, ht, zero_mul])
    obtain ⟨factor, difference⟩ := congruent r (t * r)
    calc
      t * L r = t * (L r - L (t * r)) + t * L (t * r) := by rw [mul_sub, sub_add_cancel]
      _ = t * (r - t * r) * factor + t * L (t * r) := by rw [difference, mul_assoc]
      _ = t * r := by rw [mul_sub, absorbs, sub_self, zero_mul, zero_add, fixed, absorbs]
  have identity : TorsionIdentity (L 1) :=
    ⟨retracts.range 1, fun t ht => by rw [mul_comm, restrict t ht, mul_one]⟩
  refine ⟨identity, fun r => ?_⟩
  calc
    L r = L 1 * L r := (identity.2 (L r) (retracts.range r)).symm
    _ = L 1 * r := restrict _ identity.1 r

open Polynomial Polynomial.Bivariate in
/-- Polynomiality means equality on R-points. The coefficient function is
unique when it exists, even if several polynomials represent the same function. -/
theorem polynomial_section_iff (q : R → R → R) :
    (SectionLaw q ∧ ∃ P : R[X][Y], ∀ r s, P.evalEval r s = q r s) ↔
    BooleanTorsion R ∧ ∃ e : R, TorsionIdentity e ∧
      ∀ r s, q r s = r * s + e * r + e * s := by
  constructor
  · rintro ⟨law, P, evaluates⟩
    obtain ⟨L, retracts, formula⟩ := retraction_of_section law
    have axis (r : R) : (P.eval (C 0)).eval r = L r := by
      simpa [evalEval, formula] using evaluates r 0
    have preserves_congruences (r s : R) : r - s ∣ L r - L s := by
      rw [← axis r, ← axis s]
      exact sub_dvd_eval_sub r s _
    have isBoolean := boolean_of_section law
    obtain ⟨identity, projection⟩ :=
      congruence_forces_projection isBoolean retracts preserves_congruences
    exact ⟨isBoolean, L 1, identity, fun r s => by rw [formula, projection r, projection s]⟩
  · rintro ⟨isBoolean, e, ⟨torsion, fixes⟩, formula⟩
    have retracts : Retraction (AddMonoidHom.mulLeft e) := by
      refine ⟨fun r => ?_, fixes, fun u hu r => ?_⟩
      · change 2 * (e * r) = 0
        rw [← mul_assoc, torsion, zero_mul]
      · change e * (u * r) = e * r
        rw [← mul_assoc, unit_fixes isBoolean torsion hu]
    constructor
    · rw [show q = fun r s => r * s + e * r + e * s from funext fun r => funext (formula r)]
      exact section_of_retraction isBoolean retracts
    · -- In the iterated polynomial ring, C X is the first variable and Y the second.
      refine ⟨C X * Y + CC e * C X + CC e * Y, fun r s => ?_⟩
      simp [evalEval_C, formula]

open Polynomial Polynomial.Bivariate in
/-- A Boolean torsion ideal with an identity gives exactly one polynomial
coefficient function. Two candidate identities agree by taking their product. -/
theorem unique_polynomial_section_iff (R : Type*) [CommRing R] :
    (∃! q : R → R → R, SectionLaw q ∧ ∃ P : R[X][Y], ∀ r s, P.evalEval r s = q r s) ↔
      BooleanTorsion R ∧ ∃ e : R, TorsionIdentity e := by
  constructor
  · rintro ⟨q, polynomial, _⟩
    obtain ⟨isBoolean, e, identity, _⟩ := (polynomial_section_iff q).mp polynomial
    exact ⟨isBoolean, e, identity⟩
  · rintro ⟨isBoolean, e, identity⟩
    let q := fun r s => r * s + e * r + e * s
    refine ⟨q, (polynomial_section_iff q).mpr ⟨isBoolean, e, identity, fun _ _ => rfl⟩, ?_⟩
    intro other polynomial
    obtain ⟨_, f, other_identity, formula⟩ := (polynomial_section_iff other).mp polynomial
    have same_identity : f = e := by
      calc
        f = e * f := (identity.2 f other_identity.1).symm
        _ = f * e := mul_comm e f
        _ = e := other_identity.2 e identity.1
    funext r s
    rw [formula, same_identity]

/-! ## Composition in the exterior square

In the cyclic basis yz, zx, xy the quadratic correction has three coordinates.
Admissibility requires each column to represent a square-zero linear form.
The composition identities hold even for singular substitutions.
-/

open Matrix

/-- Pairwise products in the cyclic basis. -/
def pairs (v : Fin 3 → R) : Fin 3 → R :=
  ![v 1 * v 2, v 2 * v 0, v 0 * v 1]

/-- The three linear forms given by the columns all square to zero. -/
def Admissible (A : Matrix (Fin 3) (Fin 3) R) : Prop :=
  ∀ i j, 2 * pairs (A.col i) j = 0

/-- The contribution of column i is its vector of pairwise products
weighted by the square of the input coordinate vᵢ. -/
def correction (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) : Fin 3 → R :=
  ∑ i, v i ^ 2 • pairs (A.col i)

/-- In the product of two row evaluations, the repeated indices contribute
the square terms. On distinct indices the 2-torsion of the input pairs
turns the unsigned coefficients into the minors of the two rows. -/
private lemma product_of_rows (a b v : Fin 3 → R) (torsion : ∀ j, 2 * pairs v j = 0) :
    (a ⬝ᵥ v) * (b ⬝ᵥ v) =
      (a ⨯₃ b) ⬝ᵥ pairs v + ∑ i, v i ^ 2 * (a i * b i) := by
  have yz : 2 * (v 1 * v 2) = 0 := torsion 0
  have zx : 2 * (v 2 * v 0) = 0 := torsion 1
  have xy : 2 * (v 0 * v 1) = 0 := torsion 2
  simp [cross_apply, pairs, dotProduct, Fin.sum_univ_three]
  linear_combination a 2 * b 1 * yz + a 0 * b 2 * zx + a 1 * b 0 * xy

/-- The cyclic row cross products form the rows of the transposed adjugate. -/
private lemma transform_pairs (A : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R)
    (torsion : ∀ j, 2 * pairs v j = 0) :
    pairs (A *ᵥ v) = A.adjugateᵀ *ᵥ pairs v + correction A v := by
  have row_pair (i j : Fin 3) := product_of_rows (A i) (A j) v torsion
  simp [pairs, cross_apply, dotProduct, Fin.sum_univ_three] at row_pair
  funext i
  fin_cases i <;>
    simp [pairs, correction, adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three, col]
  · linear_combination row_pair 1 2
  · linear_combination row_pair 2 0
  · linear_combination row_pair 0 1

private lemma weighted_square (a b c : R) {weight : R} (torsion : 2 * weight = 0) :
    (a + b + c) ^ 2 * weight = a ^ 2 * weight + b ^ 2 * weight + c ^ 2 * weight := by
  linear_combination (a * b + b * c + c * a) * torsion

/-- Pairs from the outer columns are killed by 2, so the mixed terms
in the squared coordinates of the inner image vanish in the correction. -/
private lemma correction_mulVec {A : Matrix (Fin 3) (Fin 3) R} (hA : Admissible A)
    (C : Matrix (Fin 3) (Fin 3) R) (v : Fin 3 → R) :
    correction A (C *ᵥ v) = ∑ i, v i ^ 2 • correction A (C.col i) := by
  unfold correction
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm (f := fun i j => v i ^ 2 • C.col i j ^ 2 • pairs (A.col j))]
  apply Finset.sum_congr rfl
  intro j _
  funext k
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, show ∀ i j, C.col i j = C j i from fun _ _ => rfl]
  rw [weighted_square _ _ _ (hA j k)]
  ring

/-- Under composition, subtracting the correction of the outer map leaves
the cofactor action on the correction of the inner map. -/
theorem cofactor_correction {A C : Matrix (Fin 3) (Fin 3) R}
    (hA : Admissible A) (hC : Admissible C) (v : Fin 3 → R) :
    correction (A * C) v - correction A (C *ᵥ v) = A.adjugateᵀ *ᵥ correction C v := by
  rw [sub_eq_iff_eq_add, correction_mulVec hA, correction, correction,
    mulVec_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [col_mul_eq_mulVec_col, transform_pairs A _ (hC i), smul_add, mulVec_smul]

/-- Cramer's identity on the correction, including singular substitutions. -/
theorem cramer_correction {A C : Matrix (Fin 3) (Fin 3) R}
    (hA : Admissible A) (hC : Admissible C) (v : Fin 3 → R) :
    Aᵀ *ᵥ (correction (A * C) v - correction A (C *ᵥ v)) = A.det • correction C v := by
  rw [cofactor_correction hA hC, mulVec_mulVec, ← transpose_mul, adjugate_mul,
    transpose_smul, transpose_one, smul_mulVec, one_mulVec]

/-! ## Proof checks -/

assert_no_sorry boolean_of_section
assert_no_sorry coefficient_formula
assert_no_sorry retraction_of_section
assert_no_sorry exists_retraction
assert_no_sorry section_of_retraction
assert_no_sorry section_iff_unique_retraction
assert_no_sorry two_variables
assert_no_sorry third_variable
assert_no_sorry congruence_forces_projection
assert_no_sorry polynomial_section_iff
assert_no_sorry unique_polynomial_section_iff
assert_no_sorry cofactor_correction
assert_no_sorry cramer_correction

#print axioms boolean_of_section
#print axioms coefficient_formula
#print axioms retraction_of_section
#print axioms exists_retraction
#print axioms section_of_retraction
#print axioms section_iff_unique_retraction
#print axioms two_variables
#print axioms third_variable
#print axioms congruence_forces_projection
#print axioms polynomial_section_iff
#print axioms unique_polynomial_section_iff
#print axioms cofactor_correction
#print axioms cramer_correction

end SquarefreeUnits
