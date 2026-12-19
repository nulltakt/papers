import Mathlib.Tactic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# How many unlabeled views determine Bayes accuracy?

Each group starts with a uniformly chosen class. Conditional on that class, all
views in the group are independent draws from the same distribution. A channel
stores those distributions as rows, with one column per observable symbol.

Start with `threshold` and `blind_batches` at the end. In the paper, `k`, `m`,
`d`, and `N` correspond to `classCount`, `alphabetSize`, `availableViews`, and
`batchSize`. In the finite-batch result, `viewCount` is the size of one group.

* **Recovery.** For each symbol, agreement across repeated draws gives power
  sums of its column. Newton's identities recover the column polynomial. Its
  roots give the possible class scores for that symbol, so Bayes accuracy can
  be recovered column by column.
* **Obstruction.** A regular polygon gives two channels, aligned and rotated.
  Averaging over its vertices cancels the phase in every short group law.
  Rotation lowers each column maximum, so the Bayes accuracies differ.
* **Batches.** Equal group laws give equal batch laws. Under this common law,
  the triangle inequality forces one estimation error to be at least half
  the accuracy gap.

The lower example uses as many symbols as classes. The paper gives the
fixed-alphabet extension, encoder-preservation result, and minimax rates.
-/

noncomputable section

namespace MulticlassPrediction

variable {classCount alphabetSize : ℕ}

/-- A row gives the symbol probabilities conditional on its class label. -/
abbrev Channel (classCount alphabetSize : ℕ) := Fin classCount → Fin alphabetSize → ℝ

/-- Strictly positive class-conditional distributions on a finite alphabet. -/
structure Valid (channel : Channel classCount alphabetSize) : Prop where
  nonempty : 0 < classCount
  positive : ∀ label symbol, 0 < channel label symbol
  total : ∀ label, (∑ symbol, channel label symbol) = 1

/-- Ordered pair probability, averaged over the unseen class. -/
def pair (channel : Channel classCount alphabetSize)
    (firstSymbol secondSymbol : Fin alphabetSize) :=
  (∑ label, channel label firstSymbol * channel label secondSymbol) / classCount

/-- A rule chooses one class per symbol. Its success probability adds the
chosen entry from each column and divides by the class count. -/
def accuracy (channel : Channel classCount alphabetSize)
    (decisionRule : Fin alphabetSize → Fin classCount) :=
  (∑ symbol, channel (decisionRule symbol) symbol) / classCount

/-- Bayes accuracy is an attained upper bound over all decision rules. -/
def Best (channel : Channel classCount alphabetSize) (value : ℝ) :=
  (∃ decisionRule, accuracy channel decisionRule = value) ∧
    ∀ decisionRule, accuracy channel decisionRule ≤ value

/-- The probability that all the views show the given symbol. Multiplying by
the number of classes gives a power sum of the symbol's column. -/
def coincidence (channel : Channel classCount alphabetSize)
    (order : ℕ) (symbol : Fin alphabetSize) :=
  (∑ label, (channel label symbol) ^ order) / classCount

/-! ## Recovering accuracy from coincidence probabilities -/

open MvPolynomial Finset in
/-- Newton's recurrence recovers each elementary symmetric coefficient from
the power sums and the coefficients of smaller degree. -/
theorem elementary {leftValues rightValues : Fin classCount → ℝ}
    (samePowerSums : ∀ order, 1 ≤ order → order ≤ classCount →
      (∑ label, leftValues label ^ order) = ∑ label, rightValues label ^ order)
    (degree : ℕ) (degreeBound : degree ≤ classCount) :
    eval leftValues (esymm (Fin classCount) ℝ degree) =
      eval rightValues (esymm (Fin classCount) ℝ degree) := by
  induction degree using Nat.strong_induction_on with
  | ind degree lowerDegree =>
    by_cases degreeZero : degree = 0
    · simp [degreeZero]
    have degreeNonzero : (degree : ℝ) ≠ 0 := by exact_mod_cast degreeZero
    apply mul_left_cancel₀ degreeNonzero
    have step (values : Fin classCount → ℝ) :=
      congrArg (eval values) (mul_esymm_eq_sum (Fin classCount) ℝ degree)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, psum, eval_X] at step
    rw [step leftValues, step rightValues]
    congr 1
    apply sum_congr rfl
    intro orders ordersMembership
    obtain ⟨ordersSum, smallerDegree⟩ := mem_filter.mp ordersMembership
    have sumEqualsDegree := mem_antidiagonal.mp ordersSum
    rw [lowerDegree orders.1 smallerDegree (by omega), samePowerSums orders.2 (by omega) (by omega)]

open MvPolynomial Finset in
theorem product_formula (values : Fin classCount → ℝ) (point : ℝ) :
    (∏ label, (-point + values label)) =
      ∑ degree ∈ range (classCount + 1),
        eval values (esymm (Fin classCount) ℝ degree) * (-point) ^ (classCount - degree) := by
  have vietaAtPoint := congrArg (Polynomial.eval₂RingHom (eval values) (-point))
      (prod_C_add_X_eq_sum_esymm ℝ (Fin classCount))
  simp only [map_prod, map_sum, map_add, map_mul, map_pow, Fintype.card_fin] at vietaAtPoint
  simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C, eval_X]
    using vietaAtPoint

/-- Matching coincidences give the same polynomial for each symbol. Evaluating
it at a class score lets us find a matching score in the other channel. -/
theorem column_product {leftChannel rightChannel : Channel classCount alphabetSize}
    (classCountPos : 0 < classCount)
    (sameCoincidences : ∀ order, 1 ≤ order → order ≤ classCount →
      coincidence leftChannel order = coincidence rightChannel order)
    (symbol : Fin alphabetSize) (point : ℝ) :
    (∏ label, (-point + leftChannel label symbol)) =
      ∏ label, (-point + rightChannel label symbol) := by
  have classCountNonzero : (classCount : ℝ) ≠ 0 := by exact_mod_cast classCountPos.ne'
  have samePowerSums (order : ℕ) (orderPos : 1 ≤ order) (orderBound : order ≤ classCount) :
      (∑ label, (leftChannel label symbol)^order) = ∑ label, (rightChannel label symbol)^order := by
    exact (div_left_inj₀ classCountNonzero).mp (congrFun (sameCoincidences order orderPos orderBound) symbol)
  rw [product_formula (fun label => leftChannel label symbol),
    product_formula (fun label => rightChannel label symbol)]
  apply Finset.sum_congr rfl
  intro order degreeMembership
  rw [elementary (leftValues := fun label => leftChannel label symbol)
    (rightValues := fun label => rightChannel label symbol) samePowerSums order
    (Nat.le_of_lt_succ (Finset.mem_range.mp degreeMembership))]

/-- Each selected score can be matched within its own column, because the
decision rule chooses a label separately for each symbol. -/
theorem match_rule {leftChannel rightChannel : Channel classCount alphabetSize}
    (classCountPos : 0 < classCount)
    (sameCoincidences : ∀ order, 1 ≤ order → order ≤ classCount →
      coincidence leftChannel order = coincidence rightChannel order)
    (leftRule : Fin alphabetSize → Fin classCount) :
    ∃ rightRule, accuracy leftChannel leftRule = accuracy rightChannel rightRule := by
  have matchAt (symbol : Fin alphabetSize) :
      ∃ label, leftChannel (leftRule symbol) symbol = rightChannel label symbol := by
    have productZero :
        (∏ label, (-leftChannel (leftRule symbol) symbol + rightChannel label symbol)) = 0 := by
      rw [← column_product classCountPos sameCoincidences]
      exact Finset.prod_eq_zero (Finset.mem_univ (leftRule symbol)) (by ring)
    obtain ⟨matchedLabel, _, zeroFactor⟩ := Finset.prod_eq_zero_iff.mp productZero
    exact ⟨matchedLabel, by linarith⟩
  choose rightRule sameProbabilities using matchAt
  exact ⟨rightRule, by simp only [accuracy, sameProbabilities]⟩

/-- Matching rules in both directions preserves attainment and optimality. -/
theorem best_transfer {leftChannel rightChannel : Channel classCount alphabetSize}
    (classCountPos : 0 < classCount)
    (sameCoincidences : ∀ order, 1 ≤ order → order ≤ classCount →
      coincidence leftChannel order = coincidence rightChannel order)
    {value : ℝ} (leftBest : Best leftChannel value) : Best rightChannel value := by
  obtain ⟨leftMaximizer, leftAttains⟩ := leftBest.1
  obtain ⟨rightRule, sameAccuracy⟩ := match_rule classCountPos sameCoincidences leftMaximizer
  refine ⟨⟨rightRule, sameAccuracy.symm.trans leftAttains⟩, fun candidateRightRule => ?_⟩
  obtain ⟨matchingLeftRule, matchingAccuracy⟩ :=
    match_rule (leftChannel := rightChannel) (rightChannel := leftChannel) classCountPos
      (fun order orderPos orderBound => (sameCoincidences order orderPos orderBound).symm)
      candidateRightRule
  exact matchingAccuracy.le.trans (leftBest.2 matchingLeftRule)

end MulticlassPrediction

namespace MulticlassPrediction

open Finset
open scoped ComplexConjugate

variable {classCount alphabetSize viewCount : ℕ}

/-- An ordered group has one hidden class. The product is taken within that
class before the sum averages over classes. -/
def viewLaw (channel : Channel classCount alphabetSize)
    (views : Fin viewCount → Fin alphabetSize) :=
  (∑ label, ∏ view, channel label (views view)) / classCount

/-- Equality of all group laws with strictly fewer views than the cutoff. -/
def SameBelow (leftChannel rightChannel : Channel classCount alphabetSize) (cutoff : ℕ) :=
  ∀ order, order < cutoff → (viewLaw (viewCount := order) leftChannel) = viewLaw rightChannel

/-- Expected loss on a batch of independent groups. A batch is indexed first
by group and then by view within that group. -/
def risk (channel : Channel classCount alphabetSize) {batchSize : ℕ}
    (loss : (Fin batchSize → Fin viewCount → Fin alphabetSize) → ℝ) :=
  ∑ batch, (∏ group, viewLaw channel (batch group)) * loss batch

/-- Matching group laws match every term of the expected batch loss. -/
theorem same_risk {leftChannel rightChannel : Channel classCount alphabetSize} {cutoff : ℕ}
    (sameLaws : SameBelow leftChannel rightChannel cutoff) (belowCutoff : viewCount < cutoff)
    {batchSize : ℕ} (loss : (Fin batchSize → Fin viewCount → Fin alphabetSize) → ℝ) :
    risk leftChannel loss = risk rightChannel loss := by
  unfold risk
  simp only [sameLaws viewCount belowCutoff]

/-- The constant group containing only one symbol gives that symbol's
coincidence probability. Matching these probabilities determines Bayes accuracy. -/
theorem upper {leftChannel rightChannel : Channel classCount alphabetSize}
    (classCountPos : 0 < classCount)
    (sameLaws : SameBelow leftChannel rightChannel (classCount + 1))
    {leftAccuracy rightAccuracy : ℝ}
    (leftBest : Best leftChannel leftAccuracy) (rightBest : Best rightChannel rightAccuracy) :
    leftAccuracy = rightAccuracy := by
  have sameCoincidences (order : ℕ) (_ : 1 ≤ order) (orderBound : order ≤ classCount) :
      coincidence leftChannel order = coincidence rightChannel order := by
    funext symbol
    simpa [viewLaw, coincidence] using congrFun (sameLaws order (by omega)) (fun _ => symbol)
  have rightBestAtLeftAccuracy := best_transfer classCountPos sameCoincidences leftBest
  obtain ⟨ruleAtLeftAccuracy, attainsLeftAccuracy⟩ := rightBestAtLeftAccuracy.1
  obtain ⟨ruleAtRightAccuracy, attainsRightAccuracy⟩ := rightBest.1
  exact le_antisymm
    (attainsLeftAccuracy.symm.le.trans (rightBest.2 ruleAtLeftAccuracy))
    (attainsRightAccuracy.symm.le.trans (rightBestAtLeftAccuracy.2 ruleAtRightAccuracy))

/-! ## A regular-polygon witness for indistinguishability -/

private theorem unit_conj {point : ℂ} (unitNorm : ‖point‖ = 1) : point * conj point = 1 := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, unitNorm]

/-- On the unit circle this monomial has frequency equal to the difference
between the ordinary and conjugate exponents. -/
private def mode (power conjPower : ℕ) (point : ℂ) := point ^ power * (conj point) ^ conjPower

/-- Equal exponents cancel the phase at each vertex. Unequal bounded
exponents give a nonconstant geometric series whose vertex sum is zero. -/
private theorem mode_sum {root phase : ℂ}
    (primitiveRoot : IsPrimitiveRoot root classCount) (phaseUnit : ‖phase‖ = 1)
    {power conjPower : ℕ} (powerBound : power < classCount)
    (conjPowerBound : conjPower < classCount) :
    (∑ label : Fin classCount, mode power conjPower (phase * root ^ label.val)) =
      ∑ label : Fin classCount, mode power conjPower (root ^ label.val) := by
  have factor (index : ℕ) :
      mode power conjPower (phase * root ^ index) =
        mode power conjPower phase * (mode power conjPower root) ^ index := by
    simp only [mode, map_mul, map_pow, mul_pow]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm index power, Nat.mul_comm index conjPower]
    ring
  have base (index : ℕ) :
      mode power conjPower (root ^ index) = (mode power conjPower root) ^ index := by
    simpa [mode] using
      (show (root ^ index) ^ power * (conj root ^ index) ^ conjPower =
          (root ^ power * conj root ^ conjPower) ^ index by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          Nat.mul_comm index power, Nat.mul_comm index conjPower])
  simp only [factor, base, ← mul_sum]
  by_cases equalPowers : power = conjPower
  · have phaseModeOne : mode power conjPower phase = 1 := by
      rw [mode, equalPowers, ← mul_pow, unit_conj phaseUnit, one_pow]
    rw [phaseModeOne, one_mul]
  have rootModeNeOne : mode power conjPower root ≠ 1 := by
    intro rootModeOne
    apply equalPowers
    apply primitiveRoot.pow_inj powerBound conjPowerBound
    have conjPowersCancel : root^conjPower * (conj root)^conjPower = 1 := by
      rw [← mul_pow, unit_conj (primitiveRoot.norm'_eq_one (by omega)), one_pow]
    unfold mode at rootModeOne
    calc
      root ^ power = root ^ power * (root ^ conjPower * (conj root) ^ conjPower) := by
        rw [conjPowersCancel, mul_one]
      _ = (root ^ power * (conj root) ^ conjPower) * root ^ conjPower := by ring
      _ = root ^ conjPower := by rw [rootModeOne, one_mul]
  have rootModeCycle : mode power conjPower root ^ classCount = 1 := by
    rw [mode, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm power classCount, Nat.mul_comm conjPower classCount,
      pow_mul, pow_mul, ← map_pow, primitiveRoot.pow_eq_one, map_one, one_pow, one_pow, mul_one]
  have sumZero : (∑ index ∈ range classCount, mode power conjPower root ^ index) = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr rootModeNeOne)
    rw [geom_sum_mul, rootModeCycle, sub_self]
  rw [Fin.sum_univ_eq_sum_range (fun index => (mode power conjPower root)^index), sumZero, mul_zero]

/-- A polygon entry is a uniform baseline plus a cosine term of half that
amplitude. The direction is the conjugate of the symbol's vertex. -/
private def wave (classCount : ℕ) (direction vertex : ℂ) :=
  (4 + 2 * (vertex * direction).re) / (4 * classCount)

/-- Adding one view leaves the mode alone or raises one of its exponents by one. -/
private theorem wave_step (power conjPower : ℕ) (vertex direction : ℂ) (rest : ℂ) :
    mode power conjPower vertex * ((wave classCount direction vertex : ℂ) * rest) =
    (4 * (mode power conjPower vertex * rest) +
      direction * (mode (power + 1) conjPower vertex * rest) +
      conj direction * (mode power (conjPower + 1) vertex * rest)) / (4 * (classCount : ℂ)) := by
  unfold wave
  rw [Complex.ofReal_div, Complex.ofReal_add, ← Complex.add_conj, map_mul]
  push_cast
  simp only [mode, pow_succ]
  ring

/-- Adding the remaining views consumes at most one unit of either exponent
bound per view. Every resulting mode stays in range for phase cancellation. -/
private theorem products {root phase : ℂ}
    (primitiveRoot : IsPrimitiveRoot root classCount) (phaseUnit : ‖phase‖ = 1)
    (directions : Fin viewCount → ℂ) (views : Finset (Fin viewCount))
    (power conjPower : ℕ) (powerBudget : power + views.card < classCount)
    (conjPowerBudget : conjPower + views.card < classCount) :
    (∑ label : Fin classCount, mode power conjPower (phase * root ^ label.val) *
      ∏ view ∈ views, (wave classCount (directions view) (phase * root ^ label.val) : ℂ)) =
    ∑ label : Fin classCount, mode power conjPower (root ^ label.val) *
      ∏ view ∈ views, (wave classCount (directions view) (root ^ label.val) : ℂ) := by
  induction views using Finset.induction_on generalizing power conjPower with
  | empty =>
    simpa using mode_sum primitiveRoot phaseUnit (power := power) (conjPower := conjPower)
      (by simpa using powerBudget) (by simpa using conjPowerBudget)
  | @insert nextView views freshView smallerProduct =>
    rw [card_insert_of_notMem freshView] at powerBudget conjPowerBudget
    simp only [prod_insert freshView, wave_step, ← sum_div, sum_add_distrib, ← mul_sum]
    rw [smallerProduct power conjPower (by omega) (by omega),
      smallerProduct (power + 1) conjPower (by omega) (by omega),
      smallerProduct power (conjPower + 1) (by omega) (by omega)]

/-- A square channel with one class and one symbol at each polygon vertex.
The phase rotates the class vertices relative to the symbol vertices. -/
private def polygon (classCount : ℕ) (root phase : ℂ) : Channel classCount classCount :=
  fun label symbol => wave classCount (conj (root ^ symbol.val)) (phase * root ^ label.val)

/-- Below the class count, the vertex sum for each ordered group is independent
of the rotation. This gives equality of the whole group law. -/
private theorem identical {root phase : ℂ}
    (primitiveRoot : IsPrimitiveRoot root classCount) (phaseUnit : ‖phase‖ = 1) :
    SameBelow (polygon classCount root phase) (polygon classCount root 1) classCount := by
  intro order belowClassCount
  funext views
  unfold viewLaw
  congr 1
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_prod, polygon, one_mul]
  simpa only [mode, pow_zero, one_mul] using
    products primitiveRoot phaseUnit (fun view => conj (root ^ (views view).val))
      univ 0 0 (by simpa) (by simpa)

private theorem valid_polygon {root phase : ℂ} (atLeastTwoClasses : 1 < classCount)
    (primitiveRoot : IsPrimitiveRoot root classCount) (phaseUnit : ‖phase‖ = 1) :
    Valid (polygon classCount root phase) := by
  have rootUnit : ‖root‖ = 1 := primitiveRoot.norm'_eq_one (by omega)
  have classCountPos : 0 < (classCount : ℝ) := by exact_mod_cast (show 0 < classCount by omega)
  refine ⟨by omega, ?_, ?_⟩
  · intro label symbol
    apply div_pos _ (by positivity)
    have realPartBound :=
      Complex.abs_re_le_norm (phase * root ^ label.val * conj (root ^ symbol.val))
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, norm_pow, rootUnit, phaseUnit, one_pow,
      one_pow, one_mul, one_mul] at realPartBound
    linarith [(abs_le.mp realPartBound).1]
  · intro label
    have verticesSumZero : (∑ symbol : Fin classCount, root ^ symbol.val) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun index => root ^ index)]
      exact primitiveRoot.geom_sum_eq_zero atLeastTwoClasses
    have realPartsSumZero :
        (∑ symbol : Fin classCount, (phase * root ^ label.val * conj (root ^ symbol.val)).re) =
          0 := by
      rw [← Complex.re_sum, ← mul_sum, ← map_sum, verticesSumZero, map_zero, mul_zero, Complex.zero_re]
    simp only [polygon, wave, ← sum_div, sum_add_distrib, ← mul_sum, realPartsSumZero, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

private theorem strict_re {point : ℂ} (unitNorm : ‖point‖ = 1) (neOne : point ≠ 1) : point.re < 1 := by
  refine lt_of_le_of_ne ((Complex.re_le_norm point).trans_eq unitNorm) ?_
  intro realPartOne
  exact neOne (Complex.ext realPartOne
    (Complex.abs_re_eq_norm.mp (by rw [realPartOne, abs_one, unitNorm])))

/-- There are finitely many decision rules and a constant rule exists. -/
theorem best_exists (classCountPos : 0 < classCount)
    (channel : Channel classCount alphabetSize) : ∃ value, Best channel value := by
  let _ : Nonempty (Fin classCount) := ⟨⟨0, classCountPos⟩⟩
  obtain ⟨maximizer, _, maximizes⟩ := exists_max_image univ (accuracy channel) univ_nonempty
  exact ⟨_, ⟨maximizer, rfl⟩, fun decisionRule => maximizes decisionRule (mem_univ _)⟩

/-- Rotate the class vertices by half the spacing between adjacent symbols.
Every rotated class score is then strictly smaller than the corresponding
aligned column's diagonal score, while the short-group laws still agree. -/
theorem sharp (atLeastTwoClasses : 1 < classCount) :
    ∃ (rotated aligned : Channel classCount classCount) (rotatedAccuracy alignedAccuracy : ℝ),
      Valid rotated ∧ Valid aligned ∧ SameBelow rotated aligned classCount ∧
      Best rotated rotatedAccuracy ∧ Best aligned alignedAccuracy ∧
      rotatedAccuracy < alignedAccuracy := by
  have classCountPos : 0 < classCount := by omega
  have realClassCountPos : 0 < (classCount : ℝ) := by exact_mod_cast classCountPos
  let _ : Nonempty (Fin classCount) := ⟨⟨0, classCountPos⟩⟩
  let phase := Complex.exp (2 * Real.pi * Complex.I / ((2 * classCount : ℕ) : ℂ))
  let root := phase ^ 2
  have primitivePhase : IsPrimitiveRoot phase (2 * classCount) :=
    Complex.isPrimitiveRoot_exp _ (by omega)
  have primitiveRoot : IsPrimitiveRoot root classCount := primitivePhase.pow (by omega) rfl
  have phaseUnit := primitivePhase.norm'_eq_one (by omega)
  have rootUnit := primitiveRoot.norm'_eq_one classCountPos.ne'
  let rotated := polygon classCount root phase
  let aligned := polygon classCount root 1
  obtain ⟨rotatedAccuracy, rotatedBest⟩ := best_exists classCountPos rotated
  obtain ⟨alignedAccuracy, alignedBest⟩ := best_exists classCountPos aligned
  refine ⟨rotated, aligned, rotatedAccuracy, alignedAccuracy,
    valid_polygon atLeastTwoClasses primitiveRoot phaseUnit,
    valid_polygon atLeastTwoClasses primitiveRoot norm_one,
    identical primitiveRoot phaseUnit, rotatedBest, alignedBest, ?_⟩
  have gap (symbol label : Fin classCount) : rotated label symbol < aligned symbol symbol := by
    have offAxis : phase * root ^ label.val * conj (root ^ symbol.val) ≠ 1 := by
      intro onAxis
      have phaseAligns : phase * root ^ label.val = root ^ symbol.val := by
        have conjPowersCancel :=
          unit_conj (show ‖root ^ symbol.val‖ = 1 by simp [norm_pow, rootUnit])
        calc
          _ = phase * root ^ label.val * (root ^ symbol.val * conj (root ^ symbol.val)) := by
            rw [conjPowersCancel, mul_one]
          _ = (phase * root ^ label.val * conj (root ^ symbol.val)) * root ^ symbol.val := by
            ring
          _ = root ^ symbol.val := by rw [onAxis, one_mul]
      -- Rotated classes have odd exponents of the half-step root. Symbols have even ones.
      have powersEqual : phase ^ (1 + 2 * label.val) = phase ^ (2 * symbol.val) := by
        rw [pow_add, pow_one, pow_mul, pow_mul]
        exact phaseAligns
      have := primitivePhase.pow_inj (by omega) (by omega) powersEqual
      omega
    have realPartStrict := strict_re (by simp [norm_pow, phaseUnit, rootUnit]) offAxis
    unfold rotated aligned polygon wave
    rw [one_mul, unit_conj (show ‖root ^ symbol.val‖ = 1 by simp [norm_pow, rootUnit]),
      Complex.one_re]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  obtain ⟨rotatedRule, rotatedAttains⟩ := rotatedBest.1
  rw [← rotatedAttains]
  exact lt_of_lt_of_le (div_lt_div_of_pos_right
    (sum_lt_sum_of_nonempty univ_nonempty (fun symbol _ => gap symbol (rotatedRule symbol)))
    realClassCountPos) (alignedBest.2 id)

/-! ## From group laws to finite batches -/

/-- Each conditional product law has mass one, so its uniform class average does too. -/
theorem normalized {channel : Channel classCount alphabetSize}
    (validChannel : Valid channel) (viewCount : ℕ) :
    (∑ views : Fin viewCount → Fin alphabetSize, viewLaw channel views) = 1 := by
  have classCountNonzero : (classCount : ℝ) ≠ 0 := by exact_mod_cast validChannel.nonempty.ne'
  have rowProductMass (label : Fin classCount) :
      (∑ views : Fin viewCount → Fin alphabetSize, ∏ view, channel label (views view)) = 1 := by
    simpa only [validChannel.total, prod_const_one] using
      (Fintype.prod_sum
        (fun (_ : Fin viewCount) (symbol : Fin alphabetSize) => channel label symbol)).symm
  unfold viewLaw
  rw [← sum_div, sum_comm]
  simp [rowProductMass, classCountNonzero]

/-- Under one common batch law, the sum of the two expected absolute errors
covers the full gap by the triangle inequality. The larger error covers half. -/
theorem estimation_bound {leftChannel rightChannel : Channel classCount alphabetSize}
    {leftAccuracy rightAccuracy : ℝ} (leftValid : Valid leftChannel)
    (sameLaws : SameBelow leftChannel rightChannel classCount)
    (belowClassCount : viewCount < classCount) {batchSize : ℕ}
    (estimate : (Fin batchSize → Fin viewCount → Fin alphabetSize) → ℝ) :
    (rightAccuracy - leftAccuracy) / 2 ≤
      max (risk leftChannel (fun batch => |estimate batch - leftAccuracy|))
        (risk rightChannel (fun batch => |estimate batch - rightAccuracy|)) := by
  rw [← same_risk sameLaws belowClassCount]
  have batchMass :
      (∑ batch : Fin batchSize → Fin viewCount → Fin alphabetSize,
        ∏ group, viewLaw leftChannel (batch group)) = 1 := by
    simpa only [normalized leftValid viewCount, prod_const_one] using
      (Fintype.prod_sum (fun (_ : Fin batchSize) (views : Fin viewCount → Fin alphabetSize) =>
        viewLaw leftChannel views)).symm
  have sumOfErrorsBound :
      rightAccuracy - leftAccuracy ≤
        risk leftChannel (fun batch => |estimate batch - leftAccuracy|) +
        risk leftChannel (fun batch => |estimate batch - rightAccuracy|) := by
    unfold risk
    rw [← sum_add_distrib]
    calc
      rightAccuracy - leftAccuracy =
          (∑ batch : Fin batchSize → Fin viewCount → Fin alphabetSize,
            ∏ group, viewLaw leftChannel (batch group)) * (rightAccuracy - leftAccuracy) := by
        rw [batchMass, one_mul]
      _ ≤ _ := by
        rw [sum_mul]
        apply sum_le_sum
        intro batch _
        rw [← mul_add]
        have nonnegEntry (label : Fin classCount) (symbol : Fin alphabetSize) :
            0 ≤ leftChannel label symbol := (leftValid.positive label symbol).le
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun group _ =>
          div_nonneg (sum_nonneg fun label _ => prod_nonneg fun view _ => nonnegEntry label _) (by positivity))
        linarith [le_abs_self (estimate batch - leftAccuracy), neg_le_abs (estimate batch - rightAccuracy)]
  linarith [
    le_max_left (risk leftChannel (fun batch => |estimate batch - leftAccuracy|))
      (risk leftChannel (fun batch => |estimate batch - rightAccuracy|)),
    le_max_right (risk leftChannel (fun batch => |estimate batch - leftAccuracy|))
      (risk leftChannel (fun batch => |estimate batch - rightAccuracy|))]

/-! ## Main results -/

/-- The exact laws through the available view count determine Bayes accuracy
for every finite alphabet. The strict cutoff includes the available view count
by adding one. Shorter laws correspond to prefixes of a group. -/
def Identifies (classCount availableViews : ℕ) : Prop :=
  ∀ (alphabetSize : ℕ) (leftChannel rightChannel : Channel classCount alphabetSize)
      (leftAccuracy rightAccuracy : ℝ),
    Valid leftChannel → Valid rightChannel →
    SameBelow leftChannel rightChannel (availableViews + 1) →
    Best leftChannel leftAccuracy → Best rightChannel rightAccuracy →
    leftAccuracy = rightAccuracy

/-- As many views as classes suffice for every alphabet. Below that count,
the square polygon witness disproves identification across all alphabets. -/
theorem threshold (atLeastTwoClasses : 1 < classCount) (availableViews : ℕ) :
    Identifies classCount availableViews ↔ classCount ≤ availableViews := by
  constructor
  · intro identifies
    by_contra! tooFewViews
    obtain ⟨leftChannel, rightChannel, leftAccuracy, rightAccuracy, leftValid, rightValid,
      sameLaws, leftBest, rightBest, accuracyGap⟩ := sharp atLeastTwoClasses
    exact accuracyGap.ne (identifies classCount leftChannel rightChannel leftAccuracy
      rightAccuracy leftValid rightValid (fun order orderBound => sameLaws order (by omega))
      leftBest rightBest)
  · intro enoughViews alphabetSize leftChannel rightChannel leftAccuracy rightAccuracy
      leftValid _ sameLaws leftBest rightBest
    exact upper leftValid.nonempty (fun order orderBound => sameLaws order (by omega)) leftBest rightBest

/-- The same two channels work for every smaller group size and every batch
size. Any real-valued batch summary has equal expectations, and when used as
an accuracy estimate it incurs at least half the gap on one channel. -/
theorem blind_batches (atLeastTwoClasses : 1 < classCount) :
    ∃ (leftChannel rightChannel : Channel classCount classCount) (leftAccuracy rightAccuracy : ℝ),
      Valid leftChannel ∧ Valid rightChannel ∧ SameBelow leftChannel rightChannel classCount ∧
      Best leftChannel leftAccuracy ∧ Best rightChannel rightAccuracy ∧ leftAccuracy < rightAccuracy ∧
      ∀ viewCount, viewCount < classCount →
      ∀ (batchSize : ℕ) (summary : (Fin batchSize → Fin viewCount → Fin classCount) → ℝ),
        risk leftChannel summary = risk rightChannel summary ∧
        (rightAccuracy - leftAccuracy) / 2 ≤
          max (risk leftChannel (fun batch => |summary batch - leftAccuracy|))
            (risk rightChannel (fun batch => |summary batch - rightAccuracy|)) := by
  obtain ⟨leftChannel, rightChannel, leftAccuracy, rightAccuracy, leftValid, rightValid,
    sameLaws, leftBest, rightBest, accuracyGap⟩ := sharp atLeastTwoClasses
  refine ⟨leftChannel, rightChannel, leftAccuracy, rightAccuracy, leftValid, rightValid,
    sameLaws, leftBest, rightBest, accuracyGap, ?_⟩
  intro _ belowClassCount _ summary
  exact ⟨same_risk sameLaws belowClassCount summary,
    estimation_bound leftValid sameLaws belowClassCount summary⟩

end MulticlassPrediction

#print axioms MulticlassPrediction.threshold
#print axioms MulticlassPrediction.blind_batches
