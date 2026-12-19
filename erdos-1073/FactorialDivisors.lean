import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry

/-!
# Composite divisors of n! + 1

The uniform divisor bound splits by the number of prime factors, counted with multiplicity.
It treats divisors with a small prime factor by counting possible witnesses and handles the
large-prime case with a weighted cofactor sum. Powerful divisors are counted by their cube part.
-/

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos1073

/-- The reciprocal prime sum on `[√X, X]` is at most four by Legendre's formula. -/
private lemma reciprocal_primes_above_sqrt (s : Finset ℕ) (X : ℕ) (hX : 1 < X)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ X ∧ X ≤ p ^ 2) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ 4 := by
  have hx : 1 < (X : ℝ) := by exact_mod_cast hX
  apply le_of_mul_le_mul_right _ (show 0 < (X : ℝ) * log X by
    exact mul_pos (by linarith) (log_pos hx))
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ s, 4 * ((X.factorial.factorization p : ℝ) * log p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h, hpX, hX2⟩ := hs p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast h.pos
      have hdiv : X / p ≤ X.factorial.factorization p := by
        rw [Nat.factorization_factorial h (Nat.lt_succ_self _)]
        simpa using single_le_sum (f := fun i => X / p ^ i) (fun _ _ => Nat.zero_le _)
          (mem_Ico.mpr ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos h.one_lt hpX)⟩)
      have hf : (X : ℝ) / p ≤ 2 * X.factorial.factorization p := by
        apply (div_le_iff₀ hp0).mpr
        exact_mod_cast (Nat.lt_div_mul_add (a := X) h.pos).le.trans
          (show X / p * p + p ≤ 2 * X.factorial.factorization p * p by
            rw [show 2 * X.factorial.factorization p =
              X.factorial.factorization p + X.factorial.factorization p by omega, add_mul]
            exact Nat.add_le_add (Nat.mul_le_mul_right _ hdiv)
              (Nat.le_mul_of_pos_left _ ((Nat.div_pos hpX h.pos).trans_le hdiv)))
      have hl : log X ≤ 2 * log p := by
        simpa using log_le_log (by linarith : (0 : ℝ) < X)
          (show (X : ℝ) ≤ (p : ℝ) ^ 2 by exact_mod_cast hX2) |>.trans_eq (log_pow _ _)
      convert mul_le_mul hf hl (log_natCast_nonneg X) (by positivity) using 1 <;> ring
    _ ≤ 4 * log X.factorial := by
      rw [← mul_sum, log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨h, hle, _⟩ := hs p hp
        exact Nat.mem_primeFactors.mpr ⟨h, Nat.dvd_factorial h.pos hle, Nat.factorial_ne_zero _⟩
      · exact fun i _ _ => mul_nonneg (by positivity) (log_natCast_nonneg i)
    _ ≤ _ := by
      have h := log_le_log (by exact_mod_cast Nat.factorial_pos X : (0 : ℝ) < X.factorial)
        (show (X.factorial : ℝ) ≤ (X : ℝ) ^ X by exact_mod_cast Nat.factorial_le_pow X)
      rw [log_pow] at h
      exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Repeated square-root cutoffs cover the prime range in `j` steps. -/
private lemma reciprocal_prime_tail (j X : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ X ∧ X < p ^ (2 ^ j)) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ 4 * j := by
  induction j generalizing X s with
  | zero =>
    have : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨_, h, h'⟩ := hs p hp
      simp [not_lt.mpr h] at h'
    simp [this]
  | succ j ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · simp only [sum_empty]; positivity
    have hX := (hs q hq).1.one_lt.trans_le (hs q hq).2.1
    rw [← sum_filter_add_sum_filter_not s (fun p => X ≤ p ^ 2)]
    have h := reciprocal_primes_above_sqrt (s.filter fun p => X ≤ p ^ 2) X hX fun p hp => by
      obtain ⟨h, h'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1, (hs p h).2.1, h'⟩
    have h' := ih (Nat.sqrt X) (s.filter fun p => ¬X ≤ p ^ 2) fun p hp => by
      obtain ⟨h, h'⟩ := mem_filter.mp hp
      obtain ⟨hp', _, hpow⟩ := hs p h
      refine ⟨hp', Nat.le_sqrt.mpr (by simpa [sq] using (lt_of_not_ge h').le), ?_⟩
      rw [Nat.sqrt_lt, ← sq, ← pow_mul]
      simpa [pow_succ] using hpow
    push_cast
    linarith

/-- The weight `(4/3)^Ω(d)/d` gives a geometric series at every prime. -/
private def cofactorWeight : ℕ →* ℝ where
  toFun n := (4 / 3 : ℝ) ^ n.primeFactorsList.length / n
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    rw [(Nat.perm_primeFactorsList_mul hm hn).length_eq, List.length_append, pow_add,
      Nat.cast_mul, div_mul_div_comm]

private lemma cofactorWeight_prime {p : ℕ} (hp : Nat.Prime p) :
    cofactorWeight p = (4 / 3 : ℝ) / p := by
  simp [cofactorWeight, Nat.primeFactorsList_prime hp]

private lemma cofactorWeight_norm_lt_one {p : ℕ} (hp : Nat.Prime p) : ‖cofactorWeight p‖ < 1 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [cofactorWeight_prime hp, Real.norm_of_nonneg (by positivity), div_lt_iff₀ (by linarith)]
  linarith

private lemma weighted_cofactor_sum (s D : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (hd : ∀ d ∈ D, d ∈ Nat.factoredNumbers s) :
    ∑ d ∈ D, cofactorWeight d ≤ exp (4 * ∑ p ∈ s, (1 : ℝ) / p) := by
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := cofactorWeight) cofactorWeight_norm_lt_one s).2
  have he : s.filter Nat.Prime = s := filter_true_of_mem hs
  rw [he] at H
  refine le_trans ?_ (b := ∏ p ∈ s, (1 - cofactorWeight p)⁻¹) ?_
  · rw [← H.tsum_eq, ← filter_true_of_mem hd, ← sum_subtype_eq_sum_filter]
    exact H.summable.sum_le_tsum _ fun i _ => by
      change 0 ≤ (4 / 3 : ℝ) ^ (i : ℕ).primeFactorsList.length / (i : ℕ)
      positivity
  rw [mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt
      (le_abs_self _) (by simpa using cofactorWeight_norm_lt_one (hs p hp)))))
  intro p hp
  have ht : (2 : ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
  rw [cofactorWeight_prime (hs p hp)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hpos : 0 < 1 - (4 / 3 : ℝ) / p := by
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    linarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  have hp0 : (0 : ℝ) < p := by linarith
  field_simp
  linarith

private lemma cofactor_bound (X r : ℕ) (hr : 0 < r) (s D : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ X ∧ X < p ^ r)
    (hd : ∀ d ∈ D, d ∈ Nat.factoredNumbers s) :
    ∑ d ∈ D, cofactorWeight d ≤ (2 * (r : ℝ)) ^ 32 := by
  let j := Nat.log 2 r + 1
  have hj : r ≤ 2 ^ j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
  have h2 : (2 : ℝ) ^ j ≤ 2 * r := by
    exact_mod_cast (show 2 ^ j ≤ 2 * r by
      rw [show j = Nat.log 2 r + 1 from rfl, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hr.ne'))
  have ht := reciprocal_prime_tail j X s fun p hp => by
    obtain ⟨h, hle, hlt⟩ := hs p hp
    exact ⟨h, hle, hlt.trans_le (Nat.pow_le_pow_right h.pos hj)⟩
  refine (weighted_cofactor_sum s D (fun p hp => (hs p hp).1) hd).trans ?_
  apply le_trans _ (pow_le_pow_left₀ (by positivity) h2 32)
  apply (le_log_iff_exp_le (by positivity)).mp
  rw [log_pow, log_pow]
  have hl : 1 / 2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) j)]

private lemma primes_for_cofactor_bound (X r d : ℕ) (s : Finset ℕ) (hd : d ≠ 0)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ X < p ^ r) :
    ((s.filter (fun p => p * d ≤ X)).card : ℝ) * log X ≤
      3 * r * X * (1 / (d : ℝ)) := by
  let t := s.filter fun p => p * d ≤ X
  calc
    _ = ∑ _p ∈ t, log X := by simp [t]
    _ ≤ ∑ p ∈ t, (r : ℝ) * log p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h, hlt⟩ := hs p (mem_filter.mp hp).1
      rw [← log_pow]
      by_cases hX : X = 0
      · simp [hX, log_pow, mul_nonneg (Nat.cast_nonneg r) (log_natCast_nonneg p)]
      exact log_le_log (by positivity) (by exact_mod_cast hlt.le)
    _ ≤ r * Chebyshev.theta (X / d : ℕ) := by
      rw [← mul_sum, Chebyshev.theta_eq_sum_primesLE_log]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => log_natCast_nonneg p
      intro p hp
      obtain ⟨h, hle⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le (by omega)).mpr hle, (hs p h).1⟩
    _ ≤ (r : ℝ) * (3 * ((X : ℝ) / d)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
      exact mul_le_mul (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)])
        Nat.cast_div_le (by positivity) (by norm_num)
    _ = _ := by ring

/-- Removing any prime leaves a cofactor of length `k - 1` with the same prime cutoff. -/
private lemma large_prime_layer (X r k : ℕ) (hr : 0 < r) (U : Finset ℕ)
    (hu : ∀ u ∈ U, 1 < u ∧ u ≤ X ∧ u.primeFactorsList.length = k ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ u → X < p ^ r) :
    (U.card : ℝ) * log X ≤ 4 * r * (2 * (r : ℝ)) ^ 32 * (3 / 4) ^ k * X := by
  let s := X.primesLE.filter fun p => X < p ^ r
  let D := (Icc 1 X).filter fun d => d ∈ Nat.factoredNumbers s ∧
    d.primeFactorsList.length + 1 = k
  let P := fun d : ℕ => s.filter fun p => p * d ≤ X
  have hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ X ∧ X < p ^ r := by
    intro p hp
    obtain ⟨hp', ht⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primesLE.mp hp').2, (Nat.mem_primesLE.mp hp').1, ht⟩
  have hsub : U ⊆ D.biUnion (fun d => (P d).image (· * d)) := by
    intro u h
    obtain ⟨hu1, hX, hk, hp⟩ := hu u h
    have hf : u ∈ Nat.factoredNumbers s := by
      refine Nat.mem_factoredNumbers'.mpr fun p hpr hd => mem_filter.mpr ⟨?_, hp p hpr hd⟩
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) hd).trans hX, hpr⟩
    obtain ⟨p, hpr, d, rfl⟩ := Nat.exists_prime_and_dvd hu1.ne'
    have hd : 0 < d := Nat.pos_of_ne_zero fun he => by simp [he] at hu1
    have hlen := (Nat.perm_primeFactorsList_mul hpr.ne_zero hd.ne').length_eq
    rw [List.length_append, hk, Nat.primeFactorsList_prime hpr, List.length_singleton] at hlen
    refine mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, ?_⟩,
      Nat.mem_factoredNumbers_of_dvd hf (dvd_mul_left _ _), by omega⟩,
      mem_image.mpr ⟨p, mem_filter.mpr ⟨?_, hX⟩, rfl⟩⟩
    · exact (Nat.le_mul_of_pos_left d hpr.pos).trans hX
    · exact Nat.mem_factoredNumbers'.mp hf p hpr (dvd_mul_right _ _)
  have hc : U.card ≤ ∑ d ∈ D, (P d).card :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
  have hD := cofactor_bound X r hr s D hs fun _ h => (mem_filter.mp h).2.1
  calc
    _ ≤ (∑ d ∈ D, ((P d).card : ℝ)) * log X :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (log_natCast_nonneg _)
    _ ≤ ∑ d ∈ D, (4 * (r : ℝ) * (3 / 4) ^ k * X) * cofactorWeight d := by
      rw [sum_mul]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨h, _, hk⟩ := mem_filter.mp hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp h).1
      refine (primes_for_cofactor_bound X r d s hd0 (fun p hp => ⟨(hs p hp).1, (hs p hp).2.2⟩)).trans_eq ?_
      change _ = _ * ((4 / 3 : ℝ) ^ d.primeFactorsList.length / d)
      rw [← hk, pow_succ]
      have e : (3 / 4 : ℝ) ^ d.primeFactorsList.length *
          (4 / 3 : ℝ) ^ d.primeFactorsList.length = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination (norm := ring) -3 * (r : ℝ) * X / d * e
    _ ≤ (4 * (r : ℝ) * (3 / 4) ^ k * X) * (2 * (r : ℝ)) ^ 32 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by ring

private lemma two_pow_factor_count_le {m : ℕ} (hm : m ≠ 0) :
    2 ^ m.primeFactorsList.length ≤ m := by
  exact (List.pow_length_le_prod m.primeFactorsList 2 fun _ h =>
    (Nat.prime_of_mem_primeFactorsList h).two_le).trans_eq (Nat.prod_primeFactorsList hm)

/-- Products of `k` primes dividing `m`, with repetition allowed. -/
private def primeTupleProducts (m k : ℕ) : Finset ℕ :=
  univ.image fun a : Fin k → m.primeFactors => ∏ i, (a i : ℕ)

private lemma mem_primeTupleProducts {u m k : ℕ} (hu : u ≠ 0) (hm : m ≠ 0) (hd : u ∣ m)
    (hk : u.primeFactorsList.length = k) : u ∈ primeTupleProducts m k := by
  subst k
  let a : Fin u.primeFactorsList.length → m.primeFactors := fun i =>
    ⟨u.primeFactorsList.get i, Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr
      (Nat.primeFactorsList_subset_of_dvd hd hm (List.get_mem _ i))⟩
  refine mem_image.mpr ⟨a, mem_univ _, ?_⟩
  change ∏ i, u.primeFactorsList.get i = u
  rw [← List.prod_ofFn, List.ofFn_get, Nat.prod_primeFactorsList hu]

/-- The cutoff leaves room for ordered prime tuples and a factor `2^k` in the square-root bound. -/
private lemma small_prime_layer (f : ℕ → ℕ) (A X k : ℕ) (hk : 0 < k) (U : Finset ℕ)
    (hu : ∀ u ∈ U, u ≠ 0 ∧ u.primeFactorsList.length = k ∧
      ∃ n, f n ≠ 0 ∧ f n ≤ 2 ^ ((n + 2) ^ A) ∧ u ∣ f n ∧
        (n + 2) ^ ((A + 2) * k * 2) ≤ X) :
    (U.card : ℝ) * log X ≤ 2 * (1 / 2 : ℝ) ^ k * X := by
  let I := (range X).filter fun n => f n ≠ 0 ∧ f n ≤ 2 ^ ((n + 2) ^ A) ∧
    (n + 2) ^ ((A + 2) * k * 2) ≤ X
  have hsub : U ⊆ I.biUnion fun n => primeTupleProducts (f n) k := by
    intro u h
    obtain ⟨hu0, hlen, n, hn, hf, hd, hpow⟩ := hu u h
    have hx : n + 2 ≤ X :=
      (Nat.le_self_pow (by positivity : (A + 2) * k * 2 ≠ 0) _).trans hpow
    exact mem_biUnion.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr (by omega), hn, hf, hpow⟩,
      mem_primeTupleProducts hu0 hn hd hlen⟩
  rcases I.eq_empty_or_nonempty with he | hi
  · simp [he] at hsub
    rw [hsub, card_empty, Nat.cast_zero, zero_mul]
    positivity
  let N := I.max' hi + 2
  have hc : U.card ≤ N * (N ^ A) ^ k := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    have hiN : I ⊆ range N := fun i hi' => mem_range.mpr
      (by have := le_max' I i hi'; unfold N; omega)
    calc
      _ ≤ ∑ _n ∈ I, (N ^ A) ^ k := by
        refine sum_le_sum fun n hn => card_image_le.trans ?_
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        obtain ⟨h, hf, _⟩ := (mem_filter.mp hn).2
        have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
          ((two_pow_factor_count_le h).trans hf)
        exact Nat.pow_le_pow_left ((List.toFinset_card_le _).trans
          (hl.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max' I n hn) 2) A))) _
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card hiN).trans_eq (card_range N))
  have hN : N ^ ((A + 2) * k * 2) ≤ X := (mem_filter.mp (max'_mem I hi)).2.2.2
  have h2 : (2 ^ k * U.card) ^ 2 ≤ X := by
    refine le_trans ?_ hN
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    calc
      _ ≤ N ^ k * (N * (N ^ A) ^ k) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by unfold N; omega) k) hc
      _ = N ^ (k + (1 + A * k)) := by rw [pow_add, pow_add, pow_one, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by unfold N; omega) (by rw [add_mul]; omega)
  have hroot : (2 : ℝ) ^ k * U.card ≤ √X :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast h2)
  have hlog : log X ≤ 2 * √X := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) X) (by norm_num : (0 : ℝ) < 1/2)
    rw [Real.sqrt_eq_rpow]
    linarith
  have hmul := mul_le_mul hroot hlog (log_natCast_nonneg X) (Real.sqrt_nonneg _)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith only [hmul, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) X)]

private def scale (A B : ℕ) := B * (A + 2) * 2

private lemma factor_count_layer (f : ℕ → ℕ) (A B X k : ℕ) (hB : 0 < B) (hk : 0 < k)
    (U : Finset ℕ) (hu : ∀ u ∈ U, 1 < u ∧ u ≤ X ∧ u.primeFactorsList.length = k ∧
      ∃ n, f n ≠ 0 ∧ f n ≤ 2 ^ ((n + 2) ^ A) ∧ u ∣ f n ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ u → n + 2 ≤ p ^ B) :
    (U.card : ℝ) * log X ≤ (2 * (1 / 2 : ℝ) ^ k +
      4 * (scale A B * k : ℝ) * (2 * (scale A B * k : ℝ)) ^ 32 * (3 / 4) ^ k) * X := by
  let r := scale A B * k
  let Q := fun u : ℕ => ∀ p : ℕ, Nat.Prime p → p ∣ u → X < p ^ r
  have hr : 0 < r := by unfold r scale; positivity
  have h1 := large_prime_layer X r k hr (U.filter Q) fun u h => by
    obtain ⟨h', hQ⟩ := mem_filter.mp h
    obtain ⟨hu1, hX, hlen, _⟩ := hu u h'
    exact ⟨hu1, hX, hlen, hQ⟩
  have h2 := small_prime_layer f A X k hk (U.filter fun u => ¬ Q u) fun u h => by
    obtain ⟨h', hQ⟩ := mem_filter.mp h
    obtain ⟨hu1, _, hlen, n, hn, hf, hd, hp⟩ := hu u h'
    refine ⟨by omega, hlen, n, hn, hf, hd, ?_⟩
    unfold Q at hQ
    push Not at hQ
    obtain ⟨p, hpr, hdiv, hle⟩ := hQ
    apply le_trans (Nat.pow_le_pow_left (hp p hpr hdiv) _)
    rw [← pow_mul, show B * ((A + 2) * k * 2) = r by unfold r scale; ring]
    exact hle
  rw [← card_filter_add_card_filter_not Q, Nat.cast_add, add_mul, add_mul, add_comm]
  unfold r at h1
  push_cast at h1
  exact add_le_add h2 h1

/-- Uniform in the sequence and in the starting index. -/
def bound (A B : ℕ) : ℝ :=
  7 * (2 + 2 * (16 * (scale A B : ℝ)) ^ 33 * Nat.factorial 33)

theorem bound_pos (A B : ℕ) : 0 < bound A B := by unfold bound; positivity

private lemma geometric_layer_bound (L k : ℕ) :
    2 * (1 / 2 : ℝ) ^ k + 4 * (L * k : ℝ) * (2 * (L * k : ℝ)) ^ 32 * (3 / 4) ^ k ≤
      (2 + 2 * (16 * (L : ℝ)) ^ 33 * Nat.factorial 33) * (6 / 7) ^ k := by
  have hexp : ((k : ℝ) / 8) ^ 33 ≤ (8 / 7 : ℝ) ^ k * Nat.factorial 33 := by
    apply (div_le_iff₀ (by positivity)).mp
    refine (Real.pow_div_factorial_le_exp _ (by positivity) _).trans ?_
    rw [div_eq_mul_one_div, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le
      ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)) _
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)) ?_
  calc
    _ = 2 * (16 * (L : ℝ)) ^ 33 * ((k : ℝ) / 8) ^ 33 * (3 / 4) ^ k := by ring
    _ ≤ 2 * (16 * (L : ℝ)) ^ 33 * ((8 / 7) ^ k * Nat.factorial 33) * (3 / 4) ^ k := by
      gcongr
    _ = _ := by
      rw [show (6 / 7 : ℝ) = 8 / 7 * (3 / 4) by norm_num, mul_pow (8 / 7 : ℝ) (3 / 4)]
      ring

/-- Only primes in the selected divisor need to satisfy the lower bound. -/
theorem count_bound (f : ℕ → ℕ) (A B X : ℕ) (hB : 0 < B) (U : Finset ℕ)
    (hu : ∀ u ∈ U, 1 < u ∧ u ≤ X ∧
      ∃ n, f n ≠ 0 ∧ f n ≤ 2 ^ ((n + 2) ^ A) ∧ u ∣ f n ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ u → n + 2 ≤ p ^ B) :
    (U.card : ℝ) * log X ≤ bound A B * X := by
  let K := U.image fun u => u.primeFactorsList.length
  let F := fun k => U.filter fun u => u.primeFactorsList.length = k
  let C : ℝ := 2 + 2 * (16 * (scale A B : ℝ)) ^ 33 * Nat.factorial 33
  have hc : U.card ≤ ∑ k ∈ K, (F k).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := K) (t := F))
    exact fun u h => mem_biUnion.mpr ⟨_, mem_image_of_mem _ h, mem_filter.mpr ⟨h, rfl⟩⟩
  calc
    _ ≤ (∑ k ∈ K, ((F k).card : ℝ)) * log X :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (log_natCast_nonneg _)
    _ ≤ ∑ k ∈ K, C * (6 / 7) ^ k * X := by
      rw [sum_mul]
      refine sum_le_sum fun k hk => ?_
      have hk0 : 0 < k := by
        obtain ⟨u, h, rfl⟩ := mem_image.mp hk
        exact List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil u).mpr (hu u h).1)
      apply le_trans (factor_count_layer f A B X k hB hk0 (F k) ?_)
      · exact mul_le_mul_of_nonneg_right (geometric_layer_bound (scale A B) k) (by positivity)
      intro u h
      obtain ⟨h', hlen⟩ := mem_filter.mp h
      obtain ⟨hu1, hX, hw⟩ := hu u h'
      exact ⟨hu1, hX, hlen, hw⟩
    _ ≤ C * 7 * X := by
      rw [← sum_mul, ← mul_sum]
      have H := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 6/7) (by norm_num)
      have hle : ∑ k ∈ K, (6/7 : ℝ) ^ k ≤ 7 :=
        (H.summable.sum_le_tsum K (fun _ _ => by positivity)).trans_eq
          (H.tsum_eq.trans (by norm_num))
      have : 0 < C := by unfold C; positivity
      gcongr
    _ = _ := by rw [mul_comm C]; rfl

private lemma factorial_growth_le_pow {n m : ℕ} {M : ℝ}
    (hm : (m : ℝ) ≤ (n : ℝ) ^ (M * n)) :
    m ≤ 2 ^ ((n + 2) ^ (⌈M⌉₊ + 2)) := by
  by_cases hn : n = 0
  · subst n
    simp at hm
    exact hm.trans (Nat.one_le_pow _ _ (by decide))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h : m ≤ n ^ (⌈M⌉₊ * n) := by
    have he : M * n ≤ ((⌈M⌉₊ * n : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil M) (by positivity)
    have hh := hm.trans (Real.rpow_le_rpow_of_exponent_le hn1 he)
    rw [Real.rpow_natCast] at hh
    exact_mod_cast hh
  have hD : ⌈M⌉₊ ≤ (n + 2) ^ ⌈M⌉₊ := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (2 ^ n) ^ (⌈M⌉₊ * n) := h.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ ≤ _ := by
      rw [← pow_mul, pow_add, sq, show n * (⌈M⌉₊ * n) = ⌈M⌉₊ * (n * n) by ring]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hD (by gcongr <;> omega))

private lemma prime_power_ge_index {c : ℝ} (hc : 0 < c) {n p : ℕ} (hp : Nat.Prime p)
    (h : c * n ≤ p) : n + 2 ≤ p ^ (⌈1 / c⌉₊ + 1) := by
  have h1 : n ≤ ⌈1 / c⌉₊ * p := by
    have h' : (n : ℝ) ≤ (1 / c) * p := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact h
    exact_mod_cast h'.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg p))
  rw [pow_succ]
  have ht : ⌈1 / c⌉₊ + 1 ≤ p ^ ⌈1 / c⌉₊ :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  exact (Nat.add_le_add h1 hp.two_le).trans (by simpa [add_mul] using Nat.mul_le_mul_right p ht)

end Erdos1073

open Erdos1073

theorem universal_rough_factorial_growth_composite_divisors_le_x_over_log_x
    (c M : ℝ) (hc : 0 < c) (_hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ (f : ℕ → ℕ) (n₀ : ℕ),
      (∀ n ≥ n₀, 1 ≤ f n ∧ (f n : ℝ) ≤ (n : ℝ) ^ (M * n) ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ f n → c * n ≤ p) →
      ∀ X : ℕ, X0 ≤ X →
        (((range X).filter (fun u => 2 ≤ u ∧ ¬ Nat.Prime u ∧
          ∃ n ≥ n₀, u ∣ f n)).card : ℝ) ≤ C * X / log X := by
  refine ⟨bound (⌈M⌉₊ + 2) (⌈1 / c⌉₊ + 1), bound_pos _ _, 2, ?_⟩
  intro f n₀ hf X hX
  apply (le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < X from hX)))).mpr
  apply count_bound f _ _ _ (by omega)
  intro u h
  obtain ⟨h, hu, _, n, hn, hd⟩ := mem_filter.mp h
  obtain ⟨h0, hg, hp⟩ := hf n hn
  exact ⟨hu, (mem_range.mp h).le, n, by omega, factorial_growth_le_pow hg, hd,
    fun p hpr hdiv => prime_power_ge_index hc hpr (hp p hpr (hdiv.trans hd))⟩

namespace Erdos1073

private lemma factorialPlusOne_le_pow (n : ℕ) :
    n.factorial + 1 ≤ 2 ^ ((n + 2) ^ 2) := by
  have factorial_le := (Nat.factorial_le_pow n).trans
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  rw [← pow_mul] at factorial_le
  exact factorial_le.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith))

private lemma factorialPlusOne_bound (X : ℕ) (U : Finset ℕ)
    (hu : ∀ u ∈ U, 1 < u ∧ u ≤ X ∧ ∃ n : ℕ, u ∣ n.factorial + 1) :
    (U.card : ℝ) * log X ≤ bound 2 2 * X := by
  apply count_bound (fun n => n.factorial + 1) _ _ _ (by decide)
  intro u huMem
  obtain ⟨u_gt_one, u_le_X, n, dividesFactorialPlusOne⟩ := hu u huMem
  refine ⟨u_gt_one, u_le_X, n, Nat.succ_ne_zero _, factorialPlusOne_le_pow n,
    dividesFactorialPlusOne, ?_⟩
  intro p hp divides_u
  have n_lt_p : n < p := by
    by_contra! p_le_n
    have dividesFactorial := Nat.dvd_factorial hp.pos p_le_n
    have dividesOne := (Nat.dvd_add_right dividesFactorial).mp
      (divides_u.trans dividesFactorialPlusOne)
    exact hp.not_dvd_one dividesOne
  nlinarith [hp.two_le]

end Erdos1073

theorem erdos1073_composite_factorial_plus_one_explicit (X : ℕ) (hX : 2 ≤ X) :
    ((Finset.filter (fun u => 2 ≤ u ∧ ¬ Nat.Prime u ∧ ∃ n : ℕ, 1 ≤ n ∧ u ∣ (Nat.factorial n + 1))
      (Finset.range X)).card : ℝ) ≤ bound 2 2 * X / Real.log X := by
  apply (le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < X from hX)))).mpr
  apply factorialPlusOne_bound
  intro u h
  obtain ⟨h, hu, _, n, _, hd⟩ := mem_filter.mp h
  exact ⟨hu, (mem_range.mp h).le, n, hd⟩

theorem erdos1073_composite_factorial_plus_one_le_x_over_log_x :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      ((Finset.filter (fun u => 2 ≤ u ∧ ¬ Nat.Prime u ∧ ∃ n : ℕ, 1 ≤ n ∧ u ∣ (Nat.factorial n + 1))
        (Finset.range X)).card : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ) :=
  ⟨bound 2 2, bound_pos _ _, 2, erdos1073_composite_factorial_plus_one_explicit⟩

namespace Erdos1073

/-- Even exponents go into the square. Odd exponents contribute a cube and an even remainder. -/
private lemma powerful_decomposition {u : ℕ} (hu : u ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ u → p ^ 2 ∣ u) :
    ∃ a b : ℕ, u = a ^ 2 * b ^ 3 := by
  have he (p : u.primeFactors) : ∃ i j : ℕ, u.factorization p = i * 2 + j * 3 := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    have h2 := (hp.pow_dvd_iff_le_factorization hu).mp
      (h _ hp (Nat.dvd_of_mem_primeFactors p.property))
    by_cases h0 : u.factorization p % 2 = 0
    · exact ⟨u.factorization p / 2, 0, by omega⟩
    · exact ⟨u.factorization p / 2 - 1, 1, by omega⟩
  choose i j hij using he
  refine ⟨∏ p : u.primeFactors, (p : ℕ) ^ i p, ∏ p : u.primeFactors, (p : ℕ) ^ j p, ?_⟩
  refine (Nat.prod_primeFactors_coe_pow_factorization hu).trans ?_
  rw [← prod_pow, ← prod_pow, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ => by rw [hij, pow_add, pow_mul, pow_mul]

private lemma factorialPlusOne_bound_including_one (Y : ℕ) (hY : 1 ≤ Y) (D : Finset ℕ)
    (hd : ∀ a ∈ D, 1 ≤ a ∧ a ≤ Y ∧ ∃ n : ℕ, a ∣ n.factorial + 1) :
    (D.card : ℝ) * log Y ≤ (bound 2 2 + 1) * Y := by
  have h := factorialPlusOne_bound Y (D.erase 1) fun a ha => by
    obtain ⟨hne, ha⟩ := mem_erase.mp ha
    obtain ⟨ha1, hle, hf⟩ := hd a ha
    exact ⟨by omega, hle, hf⟩
  have hc : D.card ≤ (D.erase 1).card + 1 := by rw [card_erase_eq_ite]; split <;> omega
  have hlog := log_le_sub_one_of_pos (by exact_mod_cast (show 0 < Y from hY) : (0 : ℝ) < Y)
  have hc' : (D.card : ℝ) ≤ (D.erase 1).card + (1 : ℝ) := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hc' (log_natCast_nonneg Y)]

/-- For `b³ ≤ X`, the enlarged cutoff `√X / b^(5/4)` is at least `X^(1/12)`. -/
private lemma powerful_cube_layer (X b : ℕ) (hb : 1 ≤ b) (hbX : b ^ 3 ≤ X)
    (D : Finset ℕ) (hd : ∀ a ∈ D, 1 ≤ a ∧ a ^ 2 * b ^ 3 ≤ X ∧ ∃ n : ℕ, a ∣ n.factorial + 1) :
    (D.card : ℝ) * log X ≤ 24 * (bound 2 2 + 1) * √X * (1 / (b : ℝ) ^ (5 / 4 : ℝ)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hx : (0 : ℝ) < X := by exact_mod_cast (Nat.pow_pos (show 0 < b from hb)).trans_le hbX
  let q : ℝ := (b : ℝ) ^ (5 / 4 : ℝ)
  let z := √X / q
  let Y := ⌊z⌋₊ + 1
  have hq : 0 < q := by unfold q; positivity
  have hq2 : q ^ 2 ≤ (b : ℝ) ^ 3 := by
    unfold q
    rw [← Real.rpow_mul_natCast hb0.le, ← Real.rpow_natCast (b : ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  have hz (a : ℕ) (ha : a ^ 2 * b ^ 3 ≤ X) : (a : ℝ) ≤ z := by
    apply (le_div_iff₀ hq).mpr
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)).trans (by exact_mod_cast ha)
  have hz1 : 1 ≤ z := by simpa using hz 1 (by simpa using hbX)
  have hzY : z ≤ Y := by simpa [Y] using (Nat.lt_floor_add_one z).le
  have hY : (Y : ℝ) ≤ 2 * z := by
    unfold Y
    push_cast
    linarith [Nat.floor_le (show 0 ≤ z by linarith)]
  have hlog : log X ≤ 12 * log Y := by
    have h2 := log_le_log (by positivity : (0 : ℝ) < (b : ℝ) ^ 3)
      (show (b : ℝ) ^ 3 ≤ X by exact_mod_cast hbX)
    have h3 := log_le_log (by linarith : 0 < z) hzY
    unfold z q at h3
    rw [log_div (by positivity) (by positivity), log_sqrt hx.le, log_rpow hb0] at h3
    rw [log_pow] at h2
    push_cast at h2
    linarith
  have hD := factorialPlusOne_bound_including_one Y (Nat.succ_pos _) D fun a ha => by
    obtain ⟨h1, h2, h3⟩ := hd a ha
    exact ⟨h1, by exact_mod_cast (hz a h2).trans hzY, h3⟩
  calc
    _ ≤ (D.card : ℝ) * (12 * log Y) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 12 * ((bound 2 2 + 1) * Y) := by linarith
    _ ≤ 12 * ((bound 2 2 + 1) * (2 * z)) := by have := bound_pos 2 2; gcongr
    _ = _ := by unfold z q; ring

end Erdos1073

theorem erdos1073_powerful_divisors_le_sqrt_x_over_log_x :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      (((range X).filter (fun u => 2 ≤ u ∧ ¬ Nat.Prime u ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ u → p ^ 2 ∣ u) ∧
        ∃ n : ℕ, 1 ≤ n ∧ u ∣ n.factorial + 1)).card : ℝ) ≤ C * √X / log X := by
  let w := fun b : ℕ => 1 / (b : ℝ) ^ (5 / 4 : ℝ)
  have hw : Summable w := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hw0 : ∀ b, 0 ≤ w b := by intro b; unfold w; positivity
  have hw1 : 0 < ∑' b, w b := hw.tsum_pos hw0 1 (by simp [w])
  let C := 24 * (bound 2 2 + 1)
  have hC : 0 < C := by unfold C; have := bound_pos 2 2; positivity
  refine ⟨C * ∑' b, w b, mul_pos hC hw1, 2, fun X hX => ?_⟩
  let B := (Icc 1 X).filter fun b => b ^ 3 ≤ X
  let D := fun b => (Icc 1 X).filter fun a =>
    a ^ 2 * b ^ 3 ≤ X ∧ ∃ n : ℕ, a ∣ n.factorial + 1
  apply (le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < X from hX)))).mpr
  refine le_trans (b := (∑ b ∈ B, ((D b).card : ℝ)) * log X) ?_ ?_
  · apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
    rw [← Nat.cast_sum, Nat.cast_le]
    let F := fun b => (D b).image (fun a => a ^ 2 * b ^ 3)
    refine (card_le_card (t := B.biUnion F) ?_).trans
      (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le))
    intro u h
    obtain ⟨h, hu, _, hs, n, _, hd⟩ := mem_filter.mp h
    obtain ⟨a, b, rfl⟩ := powerful_decomposition (by omega) hs
    have hX' := (mem_range.mp h).le
    have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun he => by simp [he] at hu
    have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun he => by simp [he] at hu
    have hbX : b ^ 3 ≤ X := (Nat.le_mul_of_pos_left _ (Nat.pow_pos ha)).trans hX'
    have haD : a ∣ a ^ 2 * b ^ 3 := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
    have haX := (Nat.le_of_dvd (by omega) haD).trans hX'
    have hB : b ∈ B := mem_filter.mpr ⟨mem_Icc.mpr ⟨hb,
      (Nat.le_self_pow (by decide : 3 ≠ 0) b).trans hbX⟩, hbX⟩
    have hD : a ∈ D b := mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, haX⟩, hX', n, haD.trans hd⟩
    exact mem_biUnion.mpr ⟨b, hB, mem_image.mpr ⟨a, hD, rfl⟩⟩
  calc
    _ ≤ ∑ b ∈ B, C * √X * w b := by
      rw [sum_mul]
      refine sum_le_sum fun b hb => ?_
      obtain ⟨h, h3⟩ := mem_filter.mp hb
      apply powerful_cube_layer X b (mem_Icc.mp h).1 h3
      intro a ha
      obtain ⟨ha', hD⟩ := mem_filter.mp ha
      exact ⟨(mem_Icc.mp ha').1, hD⟩
    _ ≤ C * √X * ∑' b, w b := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hw.sum_le_tsum B fun b _ => hw0 b) (by positivity)
    _ = _ := by ring

assert_no_sorry Erdos1073.count_bound
assert_no_sorry erdos1073_composite_factorial_plus_one_explicit
assert_no_sorry erdos1073_composite_factorial_plus_one_le_x_over_log_x
assert_no_sorry universal_rough_factorial_growth_composite_divisors_le_x_over_log_x
assert_no_sorry erdos1073_powerful_divisors_le_sqrt_x_over_log_x

#print axioms Erdos1073.count_bound
#print axioms erdos1073_composite_factorial_plus_one_explicit
#print axioms erdos1073_composite_factorial_plus_one_le_x_over_log_x
#print axioms universal_rough_factorial_growth_composite_divisors_le_x_over_log_x
#print axioms erdos1073_powerful_divisors_le_sqrt_x_over_log_x
