import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.FLT.Three
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CubicDescent

open Polynomial

/-! ## The identity for `a = 6860 = 1 + 19³ = 2² · 5 · 7³` -/

/-- Over any commutative ring `R`, if `z ^ 3 = 20`, then
    `(z ^ 2 - 4 * z - 20) ^ 3 = 720 * (1 - 7 * z)`. -/
theorem cubic_radical_6860_commring_identity (R : Type*) [CommRing R] (z : R)
    (hz : z ^ 3 = 20) :
    (z ^ 2 - 4 * z - 20) ^ 3 = 720 * (1 - 7 * z) := by
  linear_combination (z ^ 3 - 12 * z ^ 2 - 12 * z + 436) * hz

/-- In any field `K` with `(90 : K) ≠ 0` and `(7 : K) ≠ 0` (i.e. `char K ∉ {2, 3, 5, 7}`),
    if `w ^ 3 = 6860` and `om ^ 2 + om + 1 = 0`, then setting `z = w / 7`,
    `1 - w * om = (1 / 90) * ((z ^ 2 * om ^ 2 - 4 * z * om - 20) / 2) ^ 3`. -/
theorem cubic_radical_6860_field_form {K : Type*} [Field K]
    (h90 : (90 : K) ≠ 0) (h7 : (7 : K) ≠ 0) (w om : K)
    (hw : w ^ 3 = 6860) (hom : om ^ 2 + om + 1 = 0) :
    1 - w * om =
      (1 / 90 : K) * (((w / 7) ^ 2 * om ^ 2 - 4 * (w / 7) * om - 20) / 2) ^ 3 := by
  have h2 : (2 : K) ≠ 0 := fun h => h90 (by linear_combination 45 * h)
  have hom3 : om ^ 3 = 1 := by linear_combination (om - 1) * hom
  have hzw3 : (w / 7 * om) ^ 3 = 20 := by
    rw [mul_pow, div_pow, hw, hom3, mul_one]
    have h343 : (7 : K) ^ 3 ≠ 0 := pow_ne_zero 3 h7
    field_simp [h343]
    norm_num
  have hid := cubic_radical_6860_commring_identity K (w / 7 * om) hzw3
  have h7z : 7 * (w / 7 * om) = w * om := by field_simp [h7]
  have hpow : (w / 7) ^ 2 * om ^ 2 - 4 * (w / 7) * om - 20 =
      (w / 7 * om) ^ 2 - 4 * (w / 7 * om) - 20 := by ring
  rw [hpow, div_pow, show (2 : K) ^ 3 = 8 by norm_num, hid, h7z]
  have h8 : (8 : K) ≠ 0 := by
    rw [show (8 : K) = 2 ^ 3 by norm_num]; exact pow_ne_zero 3 h2
  field_simp [h90, h8]
  ring

/-- `6860` is not a cube in `ℤ`. -/
theorem not_isCube_6860 : ¬ ∃ c : ℤ, c ^ 3 = 6860 := by
  rintro ⟨c, hc⟩
  by_cases h19 : c ≤ 19
  · have hpos : 0 ≤ (19 - c) * (c ^ 2 + 19 * c + 361) := by
      have hq : 0 ≤ c ^ 2 + 19 * c + 361 := by nlinarith [sq_nonneg (2 * c + 19)]
      exact mul_nonneg (by omega) hq
    have hfac : 19 ^ 3 - c ^ 3 = (19 - c) * (c ^ 2 + 19 * c + 361) := by ring
    norm_num [hc] at hfac
    omega
  · have hpos : 0 ≤ (c - 20) * (c ^ 2 + 20 * c + 400) := by
      have hq : 0 ≤ c ^ 2 + 20 * c + 400 := by nlinarith [sq_nonneg (2 * c + 20)]
      exact mul_nonneg (by omega) hq
    have hfac : c ^ 3 - 20 ^ 3 = (c - 20) * (c ^ 2 + 20 * c + 400) := by ring
    norm_num [hc] at hfac
    omega

theorem witness_6860 :
    (6860 : ℤ) = 1 + 19 ^ 3 ∧
    (6860 : ℕ) = 2 ^ 2 * 5 * 7 ^ 3 ∧
    (6860 : ℤ) ≠ 2 ∧
    (¬ ∃ c : ℤ, c ^ 3 = 6860) ∧
    ∀ (K L : Type*) [Field K] [Field L]
      [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
      (w : K) (om : L),
      w ^ 3 = 6860 → om ^ 2 + om + 1 = 0 →
      (∃ l : L, l ≠ 0 ∧ (90 : L) * (1 - algebraMap K L w * om) = l ^ 3) ∧
      (∃ k : K, k ≠ 0 ∧ ∃ l : L, l ≠ 0 ∧
        1 - algebraMap K L w * om = algebraMap K L k * l ^ 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, not_isCube_6860, ?_⟩
  intro K L _ _ _ _ _ _ w om hw hom
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have h90L : (90 : L) ≠ 0 := by norm_num
  have h7L : (7 : L) ≠ 0 := by norm_num
  have h90K : (90 : K) ≠ 0 := by norm_num
  have hwL : (algebraMap K L w) ^ 3 = 6860 := by
    rw [← map_pow, hw, map_ofNat]
  have hid := cubic_radical_6860_field_form h90L h7L (algebraMap K L w) om hwL hom
  let l : L := ((algebraMap K L w / 7) ^ 2 * om ^ 2 - 4 * (algebraMap K L w / 7) * om - 20) / 2
  have h1sub_ne : 1 - algebraMap K L w * om ≠ 0 := by
    intro h0
    have hmul : algebraMap K L w * om = 1 := (sub_eq_zero.mp h0).symm
    have hom3 : om ^ 3 = 1 := by linear_combination (om - 1) * hom
    have h6860_eq_1 : (6860 : L) = 1 := by
      calc (6860 : L) = (algebraMap K L w) ^ 3 * om ^ 3 := by rw [hwL, hom3, mul_one]
        _ = (algebraMap K L w * om) ^ 3 := by ring
        _ = 1 ^ 3 := by rw [hmul]
        _ = 1 := one_pow 3
    norm_num at h6860_eq_1
  have hl3 : (90 : L) * (1 - algebraMap K L w * om) = l ^ 3 := by
    have h := congrArg (fun x : L => (90 : L) * x) hid
    rw [h]
    change (90 : L) * ((1 / 90 : L) * l ^ 3) = l ^ 3
    field_simp [h90L]
  have hl_ne : l ≠ 0 := fun h0 => by
    have : (90 : L) * (1 - algebraMap K L w * om) = 0 := by
      rw [hl3, h0, zero_pow (by decide)]
    exact (mul_ne_zero h90L h1sub_ne) this
  refine ⟨⟨l, hl_ne, hl3⟩, ⟨(1 / 90 : K), div_ne_zero one_ne_zero h90K, l, hl_ne, ?_⟩⟩
  have hmap : algebraMap K L (1 / 90 : K) = (1 / 90 : L) := by
    rw [map_div₀, map_one, map_ofNat]
  rw [hmap]
  exact hid

/-! ## Universal `CommRing` Identities & Eisenstein Cube GCD Lemma -/

/-- Over any commutative ring `R`, whenever `w ^ 3 + t ^ 3 = 1`,
    `(1 - w - t) ^ 3 = -3 * (w + t) * (1 - w) * (1 - t)`. -/
theorem step2_core_identity {R : Type*} [CommRing R] (w t : R)
    (h : w ^ 3 + t ^ 3 = 1) :
    (1 - w - t) ^ 3 = -3 * (w + t) * (1 - w) * (1 - t) := by
  linear_combination -h

/-- Over any commutative ring `R`, whenever `w ^ 3 + t ^ 3 = 1` and `om ^ 2 + om + 1 = 0`,
    `(1 - om * w - om ^ 2 * t) ^ 3 * (1 - w) * (1 - om * t) =
     om * (1 - w - om * t) ^ 3 * (1 - om * w) * (1 - om ^ 2 * t)`. -/
theorem step2_ratio_cross_identity {R : Type*} [CommRing R] (w t om : R)
    (h : w ^ 3 + t ^ 3 = 1) (hom : om ^ 2 + om + 1 = 0) :
    (1 - om * w - om ^ 2 * t) ^ 3 * (1 - w) * (1 - om * t) =
      om * (1 - w - om * t) ^ 3 * (1 - om * w) * (1 - om ^ 2 * t) := by
  have hom3 : om ^ 3 = 1 := by linear_combination (om - 1) * hom
  have h1 : (om * w) ^ 3 + (om ^ 2 * t) ^ 3 = 1 := by
    calc (om * w) ^ 3 + (om ^ 2 * t) ^ 3
        = om ^ 3 * w ^ 3 + (om ^ 3) ^ 2 * t ^ 3 := by ring
      _ = w ^ 3 + t ^ 3 := by rw [hom3]; ring
      _ = 1 := h
  have h2 : w ^ 3 + (om * t) ^ 3 = 1 := by
    calc w ^ 3 + (om * t) ^ 3
        = w ^ 3 + om ^ 3 * t ^ 3 := by ring
      _ = w ^ 3 + t ^ 3 := by rw [hom3]; ring
      _ = 1 := h
  rw [step2_core_identity (om * w) (om ^ 2 * t) h1,
      step2_core_identity w (om * t) h2]
  ring

/-- Over any commutative ring `R` with `om ^ 2 + om + 1 = 0`,
    `(r + s * om) ^ 3 = (r ^ 3 + s ^ 3 - 3 * r * s ^ 2) + (3 * r * s * (r - s)) * om`. -/
theorem eisenstein_cube_coords {R : Type*} [CommRing R] (r s om : R)
    (hom : om ^ 2 + om + 1 = 0) :
    (r + s * om) ^ 3 =
      (r ^ 3 + s ^ 3 - 3 * r * s ^ 2) + (3 * r * s * (r - s)) * om := by
  linear_combination (3 * r * s ^ 2 + s ^ 3 * (om - 1)) * hom

/-- for coprime integers `r, s`, no prime `p` divides both
    `A = r^3 + s^3 - 3*r*s^2` and `r * s * (r - s)`. -/
private lemma not_prime_dvd_A_and_rsrs {r s : ℤ} (hcop : IsCoprime r s)
    {p : ℤ} (hp : Prime p)
    (hA : p ∣ r ^ 3 + s ^ 3 - 3 * r * s ^ 2)
    (hR : p ∣ r * s * (r - s)) : False := by
  have hcases : p ∣ r ∨ p ∣ s ∨ p ∣ r - s := by
    rcases hp.dvd_or_dvd hR with hrs | hsub
    · rcases hp.dvd_or_dvd hrs with hr | hs
      · exact Or.inl hr
      · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr hsub)
  have hnot_both : ¬ (p ∣ r ∧ p ∣ s) := by
    rintro ⟨hr, hs⟩
    exact hp.not_isUnit (hcop.isUnit_of_dvd' hr hs)
  rcases hcases with hr | hs | hsub
  · have hs3 : p ∣ s ^ 3 := by
      have : s ^ 3 = (r ^ 3 + s ^ 3 - 3 * r * s ^ 2) - r * (r ^ 2 - 3 * s ^ 2) := by ring
      rw [this]
      exact dvd_sub hA (dvd_mul_of_dvd_left hr _)
    exact hnot_both ⟨hr, hp.dvd_of_dvd_pow hs3⟩
  · have hr3 : p ∣ r ^ 3 := by
      have : r ^ 3 = (r ^ 3 + s ^ 3 - 3 * r * s ^ 2) - s * (s ^ 2 - 3 * r * s) := by ring
      rw [this]
      exact dvd_sub hA (dvd_mul_of_dvd_left hs _)
    exact hnot_both ⟨hp.dvd_of_dvd_pow hr3, hs⟩
  · have hs3 : p ∣ s ^ 3 := by
      have : s ^ 3 = (r - s) * (r ^ 2 + r * s - 2 * s ^ 2) - (r ^ 3 + s ^ 3 - 3 * r * s ^ 2) := by
        ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hsub _) hA
    have hs' : p ∣ s := hp.dvd_of_dvd_pow hs3
    have hr' : p ∣ r := by
      have : r = (r - s) + s := by ring
      rw [this]
      exact dvd_add hsub hs'
    exact hnot_both ⟨hr', hs'⟩

/-- For any integers `r, s` with `Int.gcd r s = 1`,
    `Int.gcd (r ^ 3 + s ^ 3 - 3 * r * s ^ 2) (3 * r * s * (r - s)) ∈ ({1, 3} : Set ℕ)`. -/
theorem eisenstein_cube_gcd_mem (r s : ℤ) (hgcd : Int.gcd r s = 1) :
    Int.gcd (r ^ 3 + s ^ 3 - 3 * r * s ^ 2) (3 * r * s * (r - s)) ∈ ({1, 3} : Set ℕ) := by
  let A : ℤ := r ^ 3 + s ^ 3 - 3 * r * s ^ 2
  let B : ℤ := 3 * r * s * (r - s)
  let d : ℕ := Int.gcd A B
  have hcop : IsCoprime r s := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have hdA : (d : ℤ) ∣ A := Int.gcd_dvd_left A B
  have hdB : (d : ℤ) ∣ B := Int.gcd_dvd_right A B
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hA0 : A = 0 := by
      rw [hd0, Nat.cast_zero, zero_dvd_iff] at hdA
      exact hdA
    have hB0 : B = 0 := by
      rw [hd0, Nat.cast_zero, zero_dvd_iff] at hdB
      exact hdB
    have h2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact not_prime_dvd_A_and_rsrs hcop h2 (show (2 : ℤ) ∣ A by rw [hA0]; exact dvd_zero 2)
      (by
        have : r * s * (r - s) = 0 := by
          have : (3 : ℤ) * (r * s * (r - s)) = 0 := by linear_combination hB0
          exact (mul_eq_zero.mp this).resolve_left (by decide)
        rw [this]; exact dvd_zero 2)
  have hprime_eq_3 : ∀ p : ℕ, p.Prime → p ∣ d → p = 3 := by
    intro p hp hpd
    by_contra hp3
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have h3Z : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have hpA : (p : ℤ) ∣ A := dvd_trans (Int.ofNat_dvd.mpr hpd) hdA
    have hpB : (p : ℤ) ∣ (3 : ℤ) * (r * s * (r - s)) := by
      have := dvd_trans (Int.ofNat_dvd.mpr hpd) hdB
      simpa [B, mul_assoc] using this
    have hpR : (p : ℤ) ∣ r * s * (r - s) := by
      rcases hpZ.dvd_or_dvd hpB with h3 | hR
      · exfalso
        have hnat : p ∣ 3 := Int.ofNat_dvd.mp h3
        exact hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p hnat).resolve_left hp.ne_one)
      · exact hR
    exact not_prime_dvd_A_and_rsrs hcop hpZ hpA hpR
  have hnot_9 : ¬ 9 ∣ d := by
    intro h9
    have h3Z : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have h3A : (3 : ℤ) ∣ A := dvd_trans (Int.ofNat_dvd.mpr (dvd_trans (by decide : 3 ∣ 9) h9)) hdA
    have h9B : (9 : ℤ) ∣ (3 : ℤ) * (r * s * (r - s)) := by
      have := dvd_trans (Int.ofNat_dvd.mpr h9) hdB
      simpa [B, mul_assoc] using this
    have h3R : (3 : ℤ) ∣ r * s * (r - s) := by
      obtain ⟨k, hk⟩ := h9B
      exact ⟨k, by linarith⟩
    exact not_prime_dvd_A_and_rsrs hcop h3Z h3A h3R
  show d = 1 ∨ d = 3
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have h3_dvd : 3 ∣ d := by
      have hmin_p : d.minFac.Prime := Nat.minFac_prime hd1
      have hmin_eq : d.minFac = 3 := hprime_eq_3 d.minFac hmin_p (Nat.minFac_dvd d)
      rw [← hmin_eq]
      exact Nat.minFac_dvd d
    obtain ⟨m, hm⟩ := h3_dvd
    by_cases hm1 : m = 1
    · rw [hm, hm1, mul_one]
    · exfalso
      have hm_pos : 0 < m := by
        by_contra h0
        push Not at h0
        have : m = 0 := Nat.eq_zero_of_le_zero h0
        exact hd_ne (by rw [hm, this, mul_zero])
      have hmin_p : m.minFac.Prime := Nat.minFac_prime hm1
      have hmin_eq : m.minFac = 3 :=
        hprime_eq_3 m.minFac hmin_p (dvd_trans (Nat.minFac_dvd m) ⟨3, by rw [hm, mul_comm]⟩)
      have h3m : 3 ∣ m := by rw [← hmin_eq]; exact Nat.minFac_dvd m
      obtain ⟨k, hk⟩ := h3m
      exact hnot_9 ⟨k, by rw [hm, hk]; ring⟩

/-! ## Galois descent for a noncube `a : ℤ` -/

/-- `X ^ 2 + X + 1` has no root in `ℚ`. -/
private lemma not_isRoot_cyclotomic3_rat (q : ℚ) : q ^ 2 + q + 1 ≠ 0 := by
  nlinarith [sq_nonneg (q + 1 / 2)]

/-- `X ^ 2 + X + 1` is irreducible over `ℚ`. -/
private lemma irreducible_cyclotomic3_rat :
    Irreducible (X ^ 2 + X + 1 : ℚ[X]) := by
  have hdeg : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) ?_
  · intro q hq
    simp only [Polynomial.IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hq
    exact not_isRoot_cyclotomic3_rat q hq

/-- for any noncube `a : ℚ`, `X ^ 3 - C a` is irreducible over `ℚ`. -/
private lemma irreducible_X3_sub_C_of_noncube {a : ℚ} (hnc : ¬ ∃ c : ℚ, c ^ 3 = a) :
    Irreducible (X ^ 3 - C a : ℚ[X]) := by
  have hdeg : (X ^ 3 - C a : ℚ[X]).natDegree = 3 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) ?_
  · intro q hq
    simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hq
    exact hnc ⟨q, sub_eq_zero.mp hq⟩

/-- An integer with a rational cube root has an integer cube root. -/
private lemma int_cube_of_rat_cube {a : ℤ} {q : ℚ} (hq : q ^ 3 = (a : ℚ)) :
    ∃ c : ℤ, c ^ 3 = a := by
  have hmulQ : (q.num : ℚ) ^ 3 = (a : ℚ) * (q.den : ℚ) ^ 3 := by
    have hnd : (q.num : ℚ) / q.den = q := q.num_div_den
    have hdne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have := congrArg (fun x : ℚ => x ^ 3 * (q.den : ℚ) ^ 3) hnd
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hdne), hq] at this
    exact this
  have hmulZ : q.num ^ 3 = a * (q.den : ℤ) ^ 3 := by exact_mod_cast hmulQ
  have hdvd : q.den ^ 3 ∣ q.num.natAbs ^ 3 := by
    have hZ : ((q.den : ℤ) ^ 3) ∣ q.num ^ 3 := ⟨a, by rw [hmulZ, mul_comm]⟩
    have := Int.natAbs_dvd_natAbs.mpr hZ
    simpa [Int.natAbs_pow] using this
  have hcop : Nat.Coprime (q.den ^ 3) (q.num.natAbs ^ 3) := (q.reduced.symm.pow 3 3)
  have hd1 : q.den ^ 3 = 1 := Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  have hden : q.den = 1 := by
    by_contra h
    have h2 : 2 ≤ q.den := by have := q.den_pos; omega
    have h8 : 2 ^ 3 ≤ q.den ^ 3 := Nat.pow_le_pow_left h2 3
    norm_num at h8
    omega
  refine ⟨q.num, ?_⟩
  rw [hden] at hmulZ
  simpa using hmulZ

private lemma rat_noncube_of_int_noncube {a : ℤ} (hnc : ¬ ∃ c : ℤ, c ^ 3 = a) :
    ¬ ∃ q : ℚ, q ^ 3 = (a : ℚ) :=
  fun ⟨_, hq⟩ => hnc (int_cube_of_rat_cube hq)

/-- if `n ^ 2 = m ^ 3` in `ℕ`, then `n` is a cube in `ℕ`. -/
private lemma exists_cube_of_sq_eq_cube {n m : ℕ} (h : n ^ 2 = m ^ 3) :
    ∃ k : ℕ, k ^ 3 = n := by
  by_cases hn : n = 0
  · exact ⟨0, by simp [hn]⟩
  · have hm : m ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at h
      exact hn (eq_zero_of_pow_eq_zero h)
    have hq : ((n : ℚ) / (m : ℚ)) ^ 3 = ((n : ℤ) : ℚ) := by
      have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hQ : (n : ℚ) ^ 2 = (m : ℚ) ^ 3 := by exact_mod_cast h
      rw [div_pow, ← hQ]
      have hnQ : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn)
      push_cast
      field_simp [hnQ]
    obtain ⟨c, hc⟩ := int_cube_of_rat_cube hq
    refine ⟨c.natAbs, ?_⟩
    have := congrArg Int.natAbs hc
    simpa [Int.natAbs_pow] using this

/-- `X ^ 2 + X + 1` is irreducible over any field `K` of degree `3` over `ℚ`. -/
private lemma irreducible_cyclotomic3_of_finrank_three {K : Type*} [Field K] [Algebra ℚ K]
    (hdeg : Module.finrank ℚ K = 3) :
    Irreducible (X ^ 2 + X + 1 : K[X]) := by
  have hd : (X ^ 2 + X + 1 : K[X]).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) ?_
  · intro r hr
    simp only [Polynomial.IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hr
    have hmin : minpoly ℚ r = X ^ 2 + X + 1 := by
      refine (minpoly.eq_of_irreducible_of_monic irreducible_cyclotomic3_rat ?_ ?_).symm
      · simp [hr]
      · monicity!
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({r} : Set K)) = 2 := by
      have hInt : IsIntegral ℚ r := ⟨X ^ 2 + X + 1, by monicity!, by simp [hr]⟩
      rw [IntermediateField.adjoin.finrank hInt, hmin,
        show (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 by compute_degree!]
    have hdvd : Module.finrank ℚ (IntermediateField.adjoin ℚ ({r} : Set K)) ∣
        Module.finrank ℚ K :=
      ⟨_, (Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({r} : Set K)) K).symm⟩
    rw [h2, hdeg] at hdvd
    norm_num at hdvd

/-- `PowerBasis` of a field `F` generated by a single integral element `α` over `k`. -/
private noncomputable def powerBasisOfAdjoinTop {k F : Type*} [Field k] [Field F] [Algebra k F]
    {α : F} (hInt : IsIntegral k α) (hgen : Algebra.adjoin k ({α} : Set F) = ⊤) :
    PowerBasis k F :=
  (Algebra.adjoin.powerBasis' hInt).map
    ((Subalgebra.equivOfEq _ _ hgen).trans Subalgebra.topEquiv)

@[simp]
private lemma powerBasisOfAdjoinTop_gen {k F : Type*} [Field k] [Field F] [Algebra k F]
    {α : F} (hInt : IsIntegral k α) (hgen : Algebra.adjoin k ({α} : Set F) = ⊤) :
    (powerBasisOfAdjoinTop hInt hgen).gen = α := by
  simp [powerBasisOfAdjoinTop]

/-- structural data extracted from an abstract cubic-quadratic tower
    `ℚ → K = ℚ(w) → L = K(om)` with `w ^ 3 = a` (noncube in `ℚ`) and `om ^ 2 + om + 1 = 0`. -/
private structure CubicTowerData (a : ℚ) (K L : Type*) [Field K] [Field L]
    [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
    (w : K) (om : L) where
  E : IntermediateField ℚ L
  hom_mem_E : om ∈ E
  τ : L ≃ₐ[K] L
  τ_om : τ om = om ^ 2
  τ_fixes_q : ∀ q : ℚ, τ (algebraMap ℚ L q) = algebraMap ℚ L q
  τ_fixes_K : ∀ x : K, τ (algebraMap K L x) = algebraMap K L x
  σ : L ≃ₐ[E] L
  σ_w : σ (algebraMap K L w) = om * algebraMap K L w
  σ_om : σ om = om
  σ_fixes_q : ∀ q : ℚ, σ (algebraMap ℚ L q) = algebraMap ℚ L q
  E_coords : ∀ r : E, ∃ c d : ℚ, (r : L) = algebraMap ℚ L c + algebraMap ℚ L d * om
  E_lin_indep : ∀ c d : ℚ, algebraMap ℚ L c + algebraMap ℚ L d * om = 0 → c = 0 ∧ d = 0
  kummer_E : ∀ (x : E) (y : L), x ≠ 0 → y ^ 3 = (x : L) →
    ∃ (r : E) (j : Fin 3), (x : L) = algebraMap ℚ L a ^ (j : ℕ) * (r : L) ^ 3
  descend_rat : ∀ (x : ℚ) (r : E), x ≠ 0 → (r : L) ^ 3 = algebraMap ℚ L x →
    ∃ q : ℚ, q ^ 3 = x
  om_not_rat : ∀ q : ℚ, om ≠ algebraMap ℚ L q
  a_not_cube : ¬ ∃ c : ℚ, c ^ 3 = a

/-- Build all structural automorphisms and Kummer descent lemmas for any abstract tower
    `ℚ → K = ℚ(w) → L = K(om)` with `a : ℚ` a noncube. -/
private noncomputable def buildCubicTowerData {a : ℚ} (hnc : ¬ ∃ c : ℚ, c ^ 3 = a)
    {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
    (w : K) (om : L)
    (hw : w ^ 3 = algebraMap ℚ K a)
    (hom : om ^ 2 + om + 1 = 0)
    (hKgen : Algebra.adjoin ℚ ({w} : Set K) = ⊤)
    (hLgen : Algebra.adjoin K ({om} : Set L) = ⊤) :
    CubicTowerData a K L w om := by
  have hom3 : om ^ 3 = 1 := by linear_combination (om - 1) * hom
  have hminK : minpoly ℚ w = X ^ 3 - C a := by
    refine (minpoly.eq_of_irreducible_of_monic (irreducible_X3_sub_C_of_noncube hnc) ?_ ?_).symm
    · simp [hw]
    · monicity!
  have hIntK : IsIntegral ℚ w := ⟨X ^ 3 - C a, by monicity!, by simp [hw]⟩
  let pbK : PowerBasis ℚ K := powerBasisOfAdjoinTop hIntK hKgen
  have hKdim : Module.finrank ℚ K = 3 := by
    rw [pbK.finrank, show pbK.dim = (minpoly ℚ pbK.gen).natDegree from pbK.natDegree_minpoly.symm,
      powerBasisOfAdjoinTop_gen, hminK]
    compute_degree!
  have hirrLK : Irreducible (X ^ 2 + X + 1 : K[X]) := irreducible_cyclotomic3_of_finrank_three hKdim
  have hminLK : minpoly K om = X ^ 2 + X + 1 := by
    refine (minpoly.eq_of_irreducible_of_monic hirrLK ?_ ?_).symm
    · simp [hom]
    · monicity!
  have hIntLK : IsIntegral K om := ⟨X ^ 2 + X + 1, by monicity!, by simp [hom]⟩
  let pbL : PowerBasis K L := powerBasisOfAdjoinTop hIntLK hLgen
  have hpbL_gen : pbL.gen = om := powerBasisOfAdjoinTop_gen hIntLK hLgen
  have hτ_root : aeval (om ^ 2) (minpoly K pbL.gen) = 0 := by
    rw [hpbL_gen, hminLK]
    simp only [map_add, map_pow, aeval_X, map_one]
    linear_combination (om ^ 2 - om + 1) * hom
  let τHom : L →ₐ[K] L := pbL.lift (om ^ 2) hτ_root
  have hτ_om : τHom om = om ^ 2 := by
    have h := pbL.lift_gen (om ^ 2) hτ_root
    rwa [hpbL_gen] at h
  have hτ_sq : τHom.comp τHom = AlgHom.id K L := by
    apply pbL.algHom_ext
    rw [hpbL_gen, AlgHom.comp_apply, AlgHom.id_apply, hτ_om, map_pow, hτ_om]
    linear_combination om * hom3
  let τ : L ≃ₐ[K] L := AlgEquiv.ofAlgHom τHom τHom hτ_sq hτ_sq
  have hτ_fixes_K : ∀ x : K, τ (algebraMap K L x) = algebraMap K L x := fun x => τ.commutes x
  have hτ_fixes_q : ∀ q : ℚ, τ (algebraMap ℚ L q) = algebraMap ℚ L q := fun q => by
    rw [IsScalarTower.algebraMap_apply ℚ K L q, hτ_fixes_K]
  let E : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({om} : Set L)
  have hom_mem_E : om ∈ E := IntermediateField.subset_adjoin ℚ {om} (Set.mem_singleton om)
  have hIntOmQ : IsIntegral ℚ om := ⟨X ^ 2 + X + 1, by monicity!, by simp [hom]⟩
  have hminOmQ : minpoly ℚ om = X ^ 2 + X + 1 := by
    refine (minpoly.eq_of_irreducible_of_monic irreducible_cyclotomic3_rat ?_ ?_).symm
    · simp [hom]
    · monicity!
  have hE_finrank : Module.finrank ℚ E = 2 := by
    rw [IntermediateField.adjoin.finrank hIntOmQ, hminOmQ,
      show (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 by compute_degree!]
  have hE_lin_indep : ∀ c d : ℚ,
      algebraMap ℚ L c + algebraMap ℚ L d * om = 0 → c = 0 ∧ d = 0 := by
    intro c d hcd
    by_cases hd : d = 0
    · subst hd
      simp only [map_zero, zero_mul, add_zero] at hcd
      exact ⟨(map_eq_zero (algebraMap ℚ L)).mp hcd, rfl⟩
    · exfalso
      have hom_eq : om = algebraMap ℚ L (-c / d) := by
        rw [map_div₀, map_neg]
        have hdL : algebraMap ℚ L d ≠ 0 := (map_ne_zero (algebraMap ℚ L)).mpr hd
        field_simp [hdL]
        linear_combination hcd
      have hq : (-c / d) ^ 2 + (-c / d) + 1 = 0 := by
        apply (algebraMap ℚ L).injective
        simp only [map_add, map_pow, map_one, map_zero, ← hom_eq, hom]
      exact not_isRoot_cyclotomic3_rat (-c / d) hq
  have hom_not_rat : ∀ q : ℚ, om ≠ algebraMap ℚ L q := by
    intro q hq
    have := hE_lin_indep (-q) 1 (by simp [map_neg, hq])
    norm_num at this
  have hE_coords : ∀ r : E, ∃ c d : ℚ, (r : L) = algebraMap ℚ L c + algebraMap ℚ L d * om := by
    let F : IntermediateField ℚ L :=
      { carrier := {y : L | ∃ c d : ℚ, y = algebraMap ℚ L c + algebraMap ℚ L d * om}
        add_mem' := by
          rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
          exact ⟨c₁ + c₂, d₁ + d₂, by simp only [map_add]; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
          refine ⟨c₁ * c₂ - d₁ * d₂, c₁ * d₂ + d₁ * c₂ - d₁ * d₂, ?_⟩
          simp only [map_add, map_sub, map_mul]
          linear_combination (algebraMap ℚ L d₁ * algebraMap ℚ L d₂) * hom
        one_mem' := ⟨1, 0, by simp⟩
        inv_mem' := by
          rintro _ ⟨c, d, rfl⟩
          by_cases hy : algebraMap ℚ L c + algebraMap ℚ L d * om = 0
          · rw [hy, inv_zero]; exact ⟨0, 0, by simp⟩
          · have hn_ne : (c ^ 2 - c * d + d ^ 2 : ℚ) ≠ 0 := by
              intro h0
              have hc0d0 : c = 0 ∧ d = 0 := by
                by_cases hd : d = 0
                · subst hd; norm_num at h0; exact ⟨by nlinarith, rfl⟩
                · nlinarith [sq_nonneg (c - d / 2), sq_pos_of_ne_zero hd]
              exact hy (by rw [hc0d0.1, hc0d0.2]; simp)
            refine ⟨(c - d) / (c ^ 2 - c * d + d ^ 2), -d / (c ^ 2 - c * d + d ^ 2), ?_⟩
            have hprod : (algebraMap ℚ L c + algebraMap ℚ L d * om) *
                (algebraMap ℚ L ((c - d) / (c ^ 2 - c * d + d ^ 2)) +
                 algebraMap ℚ L (-d / (c ^ 2 - c * d + d ^ 2)) * om) = 1 := by
              have hnL : algebraMap ℚ L (c ^ 2 - c * d + d ^ 2) ≠ 0 :=
                (map_ne_zero (algebraMap ℚ L)).mpr hn_ne
              have hnum : (algebraMap ℚ L c + algebraMap ℚ L d * om) *
                  (algebraMap ℚ L (c - d) + algebraMap ℚ L (-d) * om) =
                  algebraMap ℚ L (c ^ 2 - c * d + d ^ 2) := by
                simp only [map_add, map_sub, map_mul, map_neg, map_pow]
                linear_combination -(algebraMap ℚ L d) ^ 2 * hom
              calc (algebraMap ℚ L c + algebraMap ℚ L d * om) *
                     (algebraMap ℚ L ((c - d) / (c ^ 2 - c * d + d ^ 2)) +
                      algebraMap ℚ L (-d / (c ^ 2 - c * d + d ^ 2)) * om)
                  = ((algebraMap ℚ L c + algebraMap ℚ L d * om) *
                     (algebraMap ℚ L (c - d) + algebraMap ℚ L (-d) * om)) /
                     algebraMap ℚ L (c ^ 2 - c * d + d ^ 2) := by
                      simp only [map_div₀]; ring
                _ = 1 := by rw [hnum, div_self hnL]
            exact (eq_inv_of_mul_eq_one_right hprod).symm
        algebraMap_mem' := fun q => ⟨q, 0, by simp⟩ }
    have hle : E ≤ F :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨0, 1, by simp⟩)
    exact fun r => hle r.2
  let omE : E := ⟨om, hom_mem_E⟩
  let wL : L := algebraMap K L w
  have hwL3 : wL ^ 3 = algebraMap ℚ L a := by
    change (algebraMap K L w) ^ 3 = algebraMap ℚ L a
    rw [← map_pow, hw, ← IsScalarTower.algebraMap_apply ℚ K L a]
  have hirrLE : Irreducible (X ^ 3 - C (algebraMap ℚ E a) : E[X]) := by
    have hd : (X ^ 3 - C (algebraMap ℚ E a) : E[X]).natDegree = 3 := by compute_degree!
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) ?_
    intro r hr
    simp only [Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hr
    have hr3 : (r : L) ^ 3 = algebraMap ℚ L a := by
      have h := congrArg Subtype.val (sub_eq_zero.mp hr)
      rw [show algebraMap ℚ L a = ((algebraMap ℚ E a : E) : L) from
        IsScalarTower.algebraMap_apply ℚ E L a]
      simpa using h
    obtain ⟨c, d, hcd⟩ := hE_coords r
    have hcube : algebraMap ℚ L (c ^ 3 + d ^ 3 - 3 * c * d ^ 2 - a) +
        algebraMap ℚ L (3 * c * d * (c - d)) * om = 0 := by
      have h1 := eisenstein_cube_coords (algebraMap ℚ L c) (algebraMap ℚ L d) om hom
      rw [← hcd, hr3] at h1
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      linear_combination -h1
    have ⟨hA, hB⟩ := hE_lin_indep _ _ hcube
    have hcases : c = 0 ∨ d = 0 ∨ c = d := by
      have h3 : c * d * (c - d) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with hcd0 | hsub
      · rcases mul_eq_zero.mp hcd0 with hc0 | hd0
        · exact Or.inl hc0
        · exact Or.inr (Or.inl hd0)
      · exact Or.inr (Or.inr (sub_eq_zero.mp hsub))
    rcases hcases with rfl | rfl | rfl
    · exact hnc ⟨d, by linarith⟩
    · exact hnc ⟨c, by linarith⟩
    · exact hnc ⟨-c, by linarith⟩
  have hminLE : minpoly E wL = X ^ 3 - C (algebraMap ℚ E a) := by
    refine (minpoly.eq_of_irreducible_of_monic hirrLE ?_ ?_).symm
    · simp only [map_sub, map_pow, aeval_X, aeval_C]
      have : algebraMap E L (algebraMap ℚ E a) = algebraMap ℚ L a :=
        (IsScalarTower.algebraMap_apply ℚ E L a).symm
      rw [this, hwL3, sub_self]
    · monicity!
  have hIntLE : IsIntegral E wL :=
    ⟨X ^ 3 - C (algebraMap ℚ E a), by monicity!, by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      have : algebraMap E L (algebraMap ℚ E a) = algebraMap ℚ L a :=
        (IsScalarTower.algebraMap_apply ℚ E L a).symm
      rw [this, hwL3, sub_self]⟩
  have hLEgen : Algebra.adjoin E ({wL} : Set L) = ⊤ := by
    rw [eq_top_iff]
    let S : Subalgebra ℚ L := (Algebra.adjoin E ({wL} : Set L)).restrictScalars ℚ
    have hK_in_S : ∀ x : K, algebraMap K L x ∈ S := by
      intro x
      have hx : x ∈ Algebra.adjoin ℚ ({w} : Set K) := by rw [hKgen]; trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz
        exact Algebra.subset_adjoin (Set.mem_singleton wL)
      · intro q
        rw [← IsScalarTower.algebraMap_apply ℚ K L q]
        exact S.algebraMap_mem q
      · intro _ _ _ _ h1 h2; rw [map_add]; exact add_mem h1 h2
      · intro _ _ _ _ h1 h2; rw [map_mul]; exact mul_mem h1 h2
    have hom_in_S : om ∈ S := (Algebra.adjoin E ({wL} : Set L)).algebraMap_mem omE
    intro y _
    have hy : y ∈ Algebra.adjoin K ({om} : Set L) := by rw [hLgen]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; exact hom_in_S
    · intro x; exact hK_in_S x
    · intro _ _ _ _ h1 h2; exact add_mem h1 h2
    · intro _ _ _ _ h1 h2; exact mul_mem h1 h2
  let pbLE : PowerBasis E L := powerBasisOfAdjoinTop hIntLE hLEgen
  have hpbLE_gen : pbLE.gen = wL := powerBasisOfAdjoinTop_gen hIntLE hLEgen
  have hpbLE_dim : pbLE.dim = 3 := by
    rw [show pbLE.dim = (minpoly E pbLE.gen).natDegree from pbLE.natDegree_minpoly.symm,
      hpbLE_gen, hminLE]
    compute_degree!
  have hσ_root : aeval (om * wL) (minpoly E pbLE.gen) = 0 := by
    rw [hpbLE_gen, hminLE]
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    have : algebraMap E L (algebraMap ℚ E a) = algebraMap ℚ L a :=
      (IsScalarTower.algebraMap_apply ℚ E L a).symm
    rw [this, mul_pow, hom3, one_mul, hwL3, sub_self]
  let σHom : L →ₐ[E] L := pbLE.lift (om * wL) hσ_root
  have hσ_w : σHom wL = om * wL := by
    have h := pbLE.lift_gen (om * wL) hσ_root
    rwa [hpbLE_gen] at h
  have hσ_om : σHom om = om := σHom.commutes omE
  have hσ_cube : σHom.comp (σHom.comp σHom) = AlgHom.id E L := by
    apply pbLE.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, hpbLE_gen, hσ_w, map_mul, hσ_om]
    linear_combination wL * hom3
  have hσ_cube' : (σHom.comp σHom).comp σHom = AlgHom.id E L := by
    rw [AlgHom.comp_assoc]; exact hσ_cube
  let σ : L ≃ₐ[E] L := AlgEquiv.ofAlgHom σHom (σHom.comp σHom) hσ_cube hσ_cube'
  have hσ_fixes_q : ∀ q : ℚ, σ (algebraMap ℚ L q) = algebraMap ℚ L q := fun q => by
    rw [IsScalarTower.algebraMap_apply ℚ E L q]
    exact σ.commutes (algebraMap ℚ E q)
  have hkummer_E : ∀ (x : E) (y : L), x ≠ 0 → y ^ 3 = (x : L) →
      ∃ (r : E) (j : Fin 3), (x : L) = algebraMap ℚ L a ^ (j : ℕ) * (r : L) ^ 3 := by
    intro x y hx hy
    have hy_ne : y ≠ 0 := fun h0 => hx (Subtype.ext (by rw [← hy, h0, zero_pow (by decide)]; rfl))
    have hwL_ne : wL ≠ 0 := fun h0 => by
      have ha0 : a = 0 := by
        have : algebraMap ℚ L a = 0 := by rw [← hwL3, h0, zero_pow (by decide)]
        exact (map_eq_zero (algebraMap ℚ L)).mp this
      exact hnc ⟨0, by simp [ha0]⟩
    have hσy3 : (σ y) ^ 3 = y ^ 3 := by
      rw [← map_pow, hy]
      exact σ.commutes x
    let ζ : L := σ y / y
    have hζ3 : ζ ^ 3 = 1 := by
      rw [div_pow, hσy3, div_self (pow_ne_zero 3 hy_ne)]
    have hfac : (ζ - 1) * (ζ - om) * (ζ - om ^ 2) = 0 := by
      rw [show (ζ - 1) * (ζ - om) * (ζ - om ^ 2) =
        ζ ^ 3 - 1 - ζ ^ 2 * (om ^ 2 + om + 1) + ζ * (om ^ 3 + om ^ 2 + om) - (om ^ 3 - 1) by ring,
        hζ3, hom, show om ^ 3 + om ^ 2 + om = om * (om ^ 2 + om + 1) by ring, hom, hom3]
      ring
    have hζ_cases : ζ = 1 ∨ ζ = om ∨ ζ = om ^ 2 := by
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
    have hfixed_in_E : ∀ z : L, σ z = z → ∃ r : E, (r : L) = z := by
      intro z hz
      let b := pbLE.basis
      let i0 : Fin pbLE.dim := ⟨0, by omega⟩
      let i1 : Fin pbLE.dim := ⟨1, by omega⟩
      let i2 : Fin pbLE.dim := ⟨2, by omega⟩
      have hdecomp : z = (b.repr z i0 : L) + (b.repr z i1 : L) * wL + (b.repr z i2 : L) * wL ^ 2 := by
        have hr := (b.sum_repr z).symm
        have hsum : ∑ i : Fin pbLE.dim, b.repr z i • b i =
            b.repr z i0 • b i0 + b.repr z i1 • b i1 + b.repr z i2 • b i2 := by
          rw [← (finCongr hpbLE_dim.symm).sum_comp]
          exact Fin.sum_univ_three _
        rw [hsum] at hr
        have h0 : b i0 = 1 := by simp [b, i0, PowerBasis.basis_eq_pow]
        have h1 : b i1 = wL := by simp [b, i1, PowerBasis.basis_eq_pow, hpbLE_gen]
        have h2 : b i2 = wL ^ 2 := by simp [b, i2, PowerBasis.basis_eq_pow, hpbLE_gen]
        rw [h0, h1, h2] at hr
        simpa [Algebra.smul_def, add_assoc] using hr
      have hσz : σ z = (b.repr z i0 : L) + (omE * b.repr z i1 : L) * wL +
          (omE ^ 2 * b.repr z i2 : L) * wL ^ 2 := by
        conv_lhs => rw [hdecomp]
        simp only [map_add, map_mul, map_pow]
        rw [show σ (b.repr z i0 : L) = (b.repr z i0 : L) from σ.commutes _,
            show σ (b.repr z i1 : L) = (b.repr z i1 : L) from σ.commutes _,
            show σ (b.repr z i2 : L) = (b.repr z i2 : L) from σ.commutes _,
            show σ wL = om * wL from hσ_w]
        change _ = _ + (om * (b.repr z i1 : L)) * wL + (om ^ 2 * (b.repr z i2 : L)) * wL ^ 2
        ring
      have hdiff : ((omE - 1) * b.repr z i1 : E) • b i1 +
          ((omE ^ 2 - 1) * b.repr z i2 : E) • b i2 = 0 := by
        have h1 : b i1 = wL := by simp [b, i1, PowerBasis.basis_eq_pow, hpbLE_gen]
        have h2 : b i2 = wL ^ 2 := by simp [b, i2, PowerBasis.basis_eq_pow, hpbLE_gen]
        rw [h1, h2]
        have h0 := sub_eq_zero.mpr (hσz.symm.trans hz)
        change ((om - 1) * (b.repr z i1 : L)) * wL + ((om ^ 2 - 1) * (b.repr z i2 : L)) * wL ^ 2 = 0
        rw [show ((om - 1) * (b.repr z i1 : L)) * wL + ((om ^ 2 - 1) * (b.repr z i2 : L)) * wL ^ 2 =
          ((b.repr z i0 : L) + (omE * b.repr z i1 : L) * wL + (omE ^ 2 * b.repr z i2 : L) * wL ^ 2) -
          ((b.repr z i0 : L) + (b.repr z i1 : L) * wL + (b.repr z i2 : L) * wL ^ 2) by
            change _ = ((b.repr z i0 : L) + (om * (b.repr z i1 : L)) * wL +
              (om ^ 2 * (b.repr z i2 : L)) * wL ^ 2) - _; ring]
        rw [← hdecomp]
        exact h0
      let f : Fin pbLE.dim → E := fun i =>
        if i = i1 then (omE - 1) * b.repr z i1
        else if i = i2 then (omE ^ 2 - 1) * b.repr z i2
        else 0
      have h10 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have h20 : i2 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
      have h21 : i2 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
      have hsum0 : ∑ i : Fin pbLE.dim, f i • b i = 0 := by
        have htriple : ∑ i : Fin pbLE.dim, f i • b i =
            f i0 • b i0 + f i1 • b i1 + f i2 • b i2 := by
          rw [← (finCongr hpbLE_dim.symm).sum_comp]
          exact Fin.sum_univ_three _
        rw [htriple]
        simp [f, h10.symm, h20.symm, h21, hdiff]
      have hf0 := Fintype.linearIndependent_iff.mp b.linearIndependent f hsum0
      have hc1 : (omE - 1) * b.repr z i1 = 0 := by simpa [f] using hf0 i1
      have hc2 : (omE ^ 2 - 1) * b.repr z i2 = 0 := by simpa [f, h21] using hf0 i2
      have hom_ne_1 : omE - 1 ≠ 0 := fun h => by
        have : om = 1 := sub_eq_zero.mp (congrArg Subtype.val h)
        exact hom_not_rat 1 (by simpa using this)
      have hom2_ne_1 : omE ^ 2 - 1 ≠ 0 := fun h => by
        have h2 : om ^ 2 = 1 := sub_eq_zero.mp (congrArg Subtype.val h)
        have : om = 1 := by
          calc om = om * om ^ 2 := by rw [h2, mul_one]
            _ = om ^ 3 := by ring
            _ = 1 := hom3
        exact hom_not_rat 1 (by simpa using this)
      have hb1 : b.repr z i1 = 0 := (mul_eq_zero.mp hc1).resolve_left hom_ne_1
      have hb2 : b.repr z i2 = 0 := (mul_eq_zero.mp hc2).resolve_left hom2_ne_1
      refine ⟨b.repr z i0, ?_⟩
      conv_rhs => rw [hdecomp, hb1, hb2]
      simp only [ZeroMemClass.coe_zero, zero_mul, add_zero]
    have hstep : ∀ j : Fin 3, ζ = om ^ (j : ℕ) →
        ∃ r : E, (x : L) = algebraMap ℚ L a ^ (j : ℕ) * (r : L) ^ 3 := by
      intro j hj
      have hσy_eq : σ y = om ^ (j : ℕ) * y := by
        have := div_eq_iff hy_ne |>.mp hj
        exact this
      have hfixed : σ (y / wL ^ (j : ℕ)) = y / wL ^ (j : ℕ) := by
        rw [map_div₀, map_pow, hσy_eq, show σ wL = om * wL from hσ_w, mul_pow]
        have homj_ne : om ^ (j : ℕ) ≠ 0 :=
          pow_ne_zero _ (fun h0 => by rw [h0] at hom3; norm_num at hom3)
        field_simp [homj_ne, pow_ne_zero (j : ℕ) hwL_ne]
      obtain ⟨r, hr⟩ := hfixed_in_E (y / wL ^ (j : ℕ)) hfixed
      refine ⟨r, ?_⟩
      rw [hr, div_pow, ← pow_mul, mul_comm (j : ℕ) 3, pow_mul, hwL3, hy]
      have haL_ne : algebraMap ℚ L a ≠ 0 :=
        (map_ne_zero (algebraMap ℚ L)).mpr (fun ha0 => hnc ⟨0, by simp [ha0]⟩)
      exact (mul_div_cancel₀ _ (pow_ne_zero (j : ℕ) haL_ne)).symm
    rcases hζ_cases with h0 | h1 | h2
    · obtain ⟨r, hr⟩ := hstep ⟨0, by decide⟩ (by simpa using h0)
      exact ⟨r, ⟨0, by decide⟩, hr⟩
    · obtain ⟨r, hr⟩ := hstep ⟨1, by decide⟩ (by simpa using h1)
      exact ⟨r, ⟨1, by decide⟩, hr⟩
    · obtain ⟨r, hr⟩ := hstep ⟨2, by decide⟩ (by simpa using h2)
      exact ⟨r, ⟨2, by decide⟩, hr⟩
  have hdescend_rat : ∀ (x : ℚ) (r : E), x ≠ 0 → (r : L) ^ 3 = algebraMap ℚ L x →
      ∃ q : ℚ, q ^ 3 = x := by
    intro x r hx hr
    obtain ⟨c, d, hcd⟩ := hE_coords r
    let n : ℚ := c ^ 2 - c * d + d ^ 2
    have hnorm : (r : L) * τ (r : L) = algebraMap ℚ L n := by
      rw [hcd, map_add, map_mul, hτ_fixes_q, hτ_fixes_q, show τ om = om ^ 2 from hτ_om]
      simp only [n, map_add, map_sub, map_mul, map_pow]
      rw [show (algebraMap ℚ L c + algebraMap ℚ L d * om) *
            (algebraMap ℚ L c + algebraMap ℚ L d * om ^ 2) =
            (algebraMap ℚ L c ^ 2 - algebraMap ℚ L c * algebraMap ℚ L d + algebraMap ℚ L d ^ 2) +
            algebraMap ℚ L c * algebraMap ℚ L d * (om ^ 2 + om + 1) +
            algebraMap ℚ L d ^ 2 * (om ^ 3 - 1) by ring,
          hom, hom3]
      ring
    have hn3 : n ^ 3 = x ^ 2 := by
      have hL : algebraMap ℚ L (n ^ 3) = algebraMap ℚ L (x ^ 2) := by
        rw [map_pow, ← hnorm, mul_pow, ← map_pow, hr, hτ_fixes_q, map_pow, sq]
      exact (algebraMap ℚ L).injective hL
    have hn_ne : n ≠ 0 := fun h0 => by
      have : x ^ 2 = 0 := by rw [← hn3, h0, zero_pow (by decide)]
      exact hx (eq_zero_of_pow_eq_zero this)
    refine ⟨x / n, ?_⟩
    rw [div_pow, hn3]
    field_simp [pow_ne_zero 2 hx]
  exact ⟨E, hom_mem_E, τ, hτ_om, hτ_fixes_q, hτ_fixes_K, σ, hσ_w, hσ_om, hσ_fixes_q,
    hE_coords, hE_lin_indep, hkummer_E, hdescend_rat, hom_not_rat, hnc⟩

/-- if `1 - a = a ^ j * q ^ 3` with `a : ℤ` noncube, `q : ℚ`, `j : Fin 3`, then `j = 0`
    and `∃ t : ℤ, 1 - a = t ^ 3`. -/
private lemma force_one_sub_a_is_cube {a : ℤ} (hnc : ¬ ∃ c : ℤ, c ^ 3 = a)
    {q : ℚ} {j : Fin 3} (hq : (1 - a : ℚ) = (a : ℚ) ^ (j : ℕ) * q ^ 3) :
    ∃ t : ℤ, 1 - a = t ^ 3 := by
  have hmulQ : ((1 - a : ℤ) : ℚ) * (q.den : ℚ) ^ 3 = (a : ℚ) ^ (j : ℕ) * (q.num : ℚ) ^ 3 := by
    have hdne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    calc ((1 - a : ℤ) : ℚ) * (q.den : ℚ) ^ 3
        = (a : ℚ) ^ (j : ℕ) * (q ^ 3 * (q.den : ℚ) ^ 3) := by push_cast; rw [hq]; ring
      _ = (a : ℚ) ^ (j : ℕ) * (((q.num : ℚ) / q.den) ^ 3 * (q.den : ℚ) ^ 3) := by
            rw [q.num_div_den]
      _ = (a : ℚ) ^ (j : ℕ) * (q.num : ℚ) ^ 3 := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hdne)]
  have hmulZ : (1 - a) * (q.den : ℤ) ^ 3 = a ^ (j : ℕ) * q.num ^ 3 := by exact_mod_cast hmulQ
  have hcop_a : IsCoprime (a ^ (j : ℕ)) (1 - a) :=
    IsCoprime.pow_left (⟨1, 1, by ring⟩ : IsCoprime a (1 - a))
  have hcop_q : IsCoprime ((q.den : ℤ) ^ 3) (q.num ^ 3) := by
    have h1 : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact q.reduced.symm
    exact h1.pow
  have hd1 : (a ^ (j : ℕ)).natAbs ∣ q.den ^ 3 := by
    have hZ : a ^ (j : ℕ) ∣ (q.den : ℤ) ^ 3 :=
      hcop_a.dvd_of_dvd_mul_left ⟨q.num ^ 3, by linear_combination hmulZ⟩
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hZ
  have hd2 : q.den ^ 3 ∣ (a ^ (j : ℕ)).natAbs := by
    have hZ : (q.den : ℤ) ^ 3 ∣ a ^ (j : ℕ) :=
      hcop_q.dvd_of_dvd_mul_right ⟨1 - a, by linear_combination -hmulZ⟩
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hZ
  have heq : a.natAbs ^ (j : ℕ) = q.den ^ 3 := by
    simpa [Int.natAbs_pow] using Nat.dvd_antisymm hd1 hd2
  have hint_cube_of_natAbs : ∀ k : ℕ, k ^ 3 = a.natAbs → ∃ c : ℤ, c ^ 3 = a := by
    intro k hk
    rcases Int.natAbs_eq a with hpos | hneg
    · exact ⟨k, by rw [hpos, ← hk]; push_cast; rfl⟩
    · exact ⟨-(k : ℤ), by rw [hneg, ← hk]; push_cast; ring⟩
  fin_cases j
  · simp only [pow_zero, one_mul] at hq
    obtain ⟨c, hc⟩ := int_cube_of_rat_cube (a := 1 - a) (by push_cast; exact hq.symm)
    exact ⟨c, hc.symm⟩
  · exfalso
    simp only [pow_one] at heq
    exact hnc (hint_cube_of_natAbs q.den heq.symm)
  · exfalso
    change a.natAbs ^ 2 = q.den ^ 3 at heq
    obtain ⟨k, hk⟩ := exists_cube_of_sq_eq_cube heq
    exact hnc (hint_cube_of_natAbs k hk)

/-- if `a : ℤ` is a noncube and `a ^ 2` or `a ^ 4` is a cube in `ℚ`, contradiction. -/
private lemma absurd_of_a_pow_cube {a : ℤ} (hnc : ¬ ∃ c : ℤ, c ^ 3 = a)
    {j : Fin 3} (hj : j ≠ 0) {q : ℚ} (hq : q ^ 3 = (a : ℚ) ^ (2 * (j : ℕ))) : False := by
  have ha_ne : a ≠ 0 := fun h0 => hnc ⟨0, by simp [h0]⟩
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
  fin_cases j
  · exact hj rfl
  · change q ^ 3 = (a : ℚ) ^ 2 at hq
    have : ((a : ℚ) / q) ^ 3 = (a : ℚ) := by
      have hq_ne : q ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by decide)] at hq; exact pow_ne_zero 2 haQ hq.symm
      rw [div_pow, hq]
      field_simp [pow_ne_zero 2 haQ]
    exact hnc (int_cube_of_rat_cube this)
  · change q ^ 3 = (a : ℚ) ^ 4 at hq
    have : (q / (a : ℚ)) ^ 3 = (a : ℚ) := by
      rw [div_pow, hq]
      field_simp [pow_ne_zero 3 haQ]
    exact hnc (int_cube_of_rat_cube this)

/-- For any noncube integer `a : ℤ` and any tower `ℚ → K = ℚ(w) → L = K(om)` with `w ^ 3 = a`
    and `om ^ 2 + om + 1 = 0`, if `1 - w * om ∈ Kˣ · Lˣ³`, then `∃ t : ℤ, 1 - a = t ^ 3`
    (with `t ≠ 0` and `t ≠ 1`). -/
theorem noncube_radical_forces_one_sub_a_is_cube (a : ℤ) (hnc : ¬ ∃ c : ℤ, c ^ 3 = a)
    {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
    (w : K) (om : L)
    (hw : w ^ 3 = (a : K))
    (hom : om ^ 2 + om + 1 = 0)
    (hKgen : Algebra.adjoin ℚ ({w} : Set K) = ⊤)
    (hLgen : Algebra.adjoin K ({om} : Set L) = ⊤)
    (hcond : ∃ k : K, k ≠ 0 ∧ ∃ l : L, l ≠ 0 ∧
      1 - algebraMap K L w * om = algebraMap K L k * l ^ 3) :
    ∃ t : ℤ, 1 - a = t ^ 3 ∧ t ≠ 0 ∧ t ≠ 1 := by
  have hncQ : ¬ ∃ q : ℚ, q ^ 3 = (a : ℚ) := rat_noncube_of_int_noncube hnc
  have hwQ : w ^ 3 = algebraMap ℚ K (a : ℚ) := by simpa using hw
  let T := buildCubicTowerData hncQ w om hwQ hom hKgen hLgen
  obtain ⟨k, hk_ne, l, hl_ne, hkl⟩ := hcond
  have hom3 : om ^ 3 = 1 := by linear_combination (om - 1) * hom
  let wL : L := algebraMap K L w
  have hwL3 : wL ^ 3 = algebraMap ℚ L (a : ℚ) := by
    change (algebraMap K L w) ^ 3 = algebraMap ℚ L (a : ℚ)
    rw [← map_pow, hwQ, ← IsScalarTower.algebraMap_apply ℚ K L (a : ℚ)]
  have h1sub_a_ne : (1 - (a : ℚ)) ≠ 0 := by
    intro h0
    have : (a : ℤ) = 1 := by exact_mod_cast (sub_eq_zero.mp h0).symm
    exact hnc ⟨1, by simp [this]⟩
  have hprod : (1 - wL) * (1 - wL * om) * (1 - wL * om ^ 2) = algebraMap ℚ L (1 - (a : ℚ)) := by
    rw [map_sub, map_one, ← hwL3,
      show (1 - wL) * (1 - wL * om) * (1 - wL * om ^ 2) =
        1 - wL ^ 3 - wL * (om ^ 2 + om + 1) + wL ^ 2 * om * (om ^ 2 + om + 1) -
        wL ^ 3 * (om ^ 3 - 1) by ring,
      hom, hom3]
    ring
  have hprod_ne : (1 - wL) * (1 - wL * om) * (1 - wL * om ^ 2) ≠ 0 := by
    rw [hprod]; exact (map_ne_zero (algebraMap ℚ L)).mpr h1sub_a_ne
  have h1w_ne : 1 - wL ≠ 0 := fun h0 => hprod_ne (by rw [h0, zero_mul, zero_mul])
  have h1wom_ne : 1 - wL * om ≠ 0 := fun h0 => hprod_ne (by rw [h0, mul_zero, zero_mul])
  have h1wom2_ne : 1 - wL * om ^ 2 ≠ 0 := fun h0 => hprod_ne (by rw [h0, mul_zero])
  have hkL_ne : algebraMap K L k ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hk_ne
  have hτl_ne : T.τ l ≠ 0 := (map_ne_zero T.τ).mpr hl_ne
  have hkl2 : 1 - wL * om ^ 2 = algebraMap K L k * (T.τ l) ^ 3 := by
    have h := congrArg T.τ hkl
    simp only [map_sub, map_one, map_mul, map_pow, T.τ_fixes_K, T.τ_om] at h
    exact h
  let c₁ : L := l / T.τ l
  have hq₁ : (1 - wL * om) / (1 - wL * om ^ 2) = c₁ ^ 3 := by
    rw [hkl, hkl2, show c₁ ^ 3 = l ^ 3 / (T.τ l) ^ 3 from div_pow l (T.τ l) 3]
    field_simp [hkL_ne, pow_ne_zero 3 hτl_ne]
  let c₂ : L := T.σ c₁
  have hq₂ : (1 - wL * om ^ 2) / (1 - wL) = c₂ ^ 3 := by
    have h := congrArg T.σ hq₁
    simp only [map_div₀, map_sub, map_one, map_mul, map_pow, T.σ_om] at h
    have hσwL : T.σ wL = om * wL := T.σ_w
    rw [hσwL] at h
    have hnum : om * wL * om = wL * om ^ 2 := by ring
    have hden : om * wL * om ^ 2 = wL := by linear_combination wL * hom3
    rw [hnum, hden] at h
    exact h
  let y : L := (1 - wL) * c₁ * c₂ ^ 2
  have hy3 : y ^ 3 = algebraMap ℚ L (1 - (a : ℚ)) := by
    rw [← hprod]
    calc ((1 - wL) * c₁ * c₂ ^ 2) ^ 3
        = (1 - wL) ^ 3 * c₁ ^ 3 * (c₂ ^ 3) ^ 2 := by ring
      _ = (1 - wL) ^ 3 * ((1 - wL * om) / (1 - wL * om ^ 2)) *
          ((1 - wL * om ^ 2) / (1 - wL)) ^ 2 := by rw [← hq₁, ← hq₂]
      _ = (1 - wL) * (1 - wL * om) * (1 - wL * om ^ 2) := by
          field_simp [h1w_ne, h1wom2_ne]
  let xE : T.E := algebraMap ℚ T.E (1 - (a : ℚ))
  have hxE_ne : xE ≠ 0 := (map_ne_zero (algebraMap ℚ T.E)).mpr h1sub_a_ne
  have hxE_val : (xE : L) = algebraMap ℚ L (1 - (a : ℚ)) :=
    (IsScalarTower.algebraMap_apply ℚ T.E L (1 - (a : ℚ))).symm
  obtain ⟨r, j, hrj⟩ := T.kummer_E xE y hxE_ne (hy3.trans hxE_val.symm)
  have haQ_ne : (a : ℚ) ≠ 0 := fun h0 => hnc ⟨0, by simp [show a = 0 by exact_mod_cast h0]⟩
  have hrat_eq : (r : L) ^ 3 = algebraMap ℚ L ((1 - (a : ℚ)) / (a : ℚ) ^ (j : ℕ)) := by
    rw [hxE_val] at hrj
    rw [map_div₀, map_pow, hrj]
    have : (algebraMap ℚ L (a : ℚ)) ^ (j : ℕ) ≠ 0 :=
      pow_ne_zero (j : ℕ) ((map_ne_zero (algebraMap ℚ L)).mpr haQ_ne)
    exact (mul_div_cancel_left₀ ((r : L) ^ 3) this).symm
  obtain ⟨q, hq⟩ := T.descend_rat ((1 - (a : ℚ)) / (a : ℚ) ^ (j : ℕ)) r
    (div_ne_zero h1sub_a_ne (pow_ne_zero _ haQ_ne)) hrat_eq
  have h1a : (1 - a : ℚ) = (a : ℚ) ^ (j : ℕ) * q ^ 3 := by
    rw [hq]
    field_simp [pow_ne_zero (j : ℕ) haQ_ne]
  obtain ⟨t, ht⟩ := force_one_sub_a_is_cube hnc h1a
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at ht
    exact hnc ⟨1, by omega⟩
  have ht1 : t ≠ 1 := fun h1 => by
    rw [h1, one_pow] at ht
    exact hnc ⟨0, by omega⟩
  exact ⟨t, ht, ht0, ht1⟩

/-- For any noncube `a : ℤ` and any tower `ℚ → K = ℚ(w) → L = K(om)` with `w ^ 3 = a` and
    `om ^ 2 + om + 1 = 0`, if `1 - w * om ∈ Kˣ · Lˣ³`, then there exist `t, r, s : ℤ` such that:
    - `1 - a = t ^ 3`, `t ≠ 0`, `t ≠ 1`,
    - `IsCoprime r s`,
    - `-r ^ 3 - s ^ 3 + 3 * r ^ 2 * s = 1 ∨ -r ^ 3 - s ^ 3 + 3 * r ^ 2 * s = 3`,
    - `r ^ 3 + s ^ 3 - 3 * r * s ^ 2 = t * (-r ^ 3 - s ^ 3 + 3 * r ^ 2 * s)`.
    (Equivalently, setting `X = -s, Y = r`, `IsCoprime X Y` and `X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3 ∈ {1, 3}`.) -/
theorem noncube_radical_descent_to_eisenstein (a : ℤ) (hnc : ¬ ∃ c : ℤ, c ^ 3 = a)
    {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
    (w : K) (om : L)
    (hw : w ^ 3 = (a : K))
    (hom : om ^ 2 + om + 1 = 0)
    (hKgen : Algebra.adjoin ℚ ({w} : Set K) = ⊤)
    (hLgen : Algebra.adjoin K ({om} : Set L) = ⊤)
    (hcond : ∃ k : K, k ≠ 0 ∧ ∃ l : L, l ≠ 0 ∧
      1 - algebraMap K L w * om = algebraMap K L k * l ^ 3) :
    ∃ t r s : ℤ,
      1 - a = t ^ 3 ∧ t ≠ 0 ∧ t ≠ 1 ∧
      IsCoprime r s ∧
      (-r ^ 3 - s ^ 3 + 3 * r ^ 2 * s = 1 ∨ -r ^ 3 - s ^ 3 + 3 * r ^ 2 * s = 3) ∧
      (r ^ 3 + s ^ 3 - 3 * r * s ^ 2) = t * (-r ^ 3 - s ^ 3 + 3 * r ^ 2 * s) := by
  obtain ⟨t, ht, ht0, ht1⟩ :=
    noncube_radical_forces_one_sub_a_is_cube a hnc w om hw hom hKgen hLgen hcond
  have hncQ : ¬ ∃ q : ℚ, q ^ 3 = (a : ℚ) := rat_noncube_of_int_noncube hnc
  have hwQ : w ^ 3 = algebraMap ℚ K (a : ℚ) := by simpa using hw
  let T := buildCubicTowerData hncQ w om hwQ hom hKgen hLgen
  obtain ⟨k, hk_ne, l, hl_ne, hkl⟩ := hcond
  have hom3 : om ^ 3 = 1 := by linear_combination (om - 1) * hom
  let wL : L := algebraMap K L w
  let tL : L := algebraMap ℚ L (t : ℚ)
  have hwL3 : wL ^ 3 = algebraMap ℚ L (a : ℚ) := by
    change (algebraMap K L w) ^ 3 = algebraMap ℚ L (a : ℚ)
    rw [← map_pow, hwQ, ← IsScalarTower.algebraMap_apply ℚ K L (a : ℚ)]
  have hwt : wL ^ 3 + tL ^ 3 = 1 := by
    rw [hwL3]
    change algebraMap ℚ L (a : ℚ) + (algebraMap ℚ L (t : ℚ)) ^ 3 = 1
    rw [← map_pow, ← map_add]
    have : (a : ℚ) + (t : ℚ) ^ 3 = 1 := by exact_mod_cast (by linarith : a + t ^ 3 = 1)
    rw [this, map_one]
  have h1sub_a_ne : (1 - (a : ℚ)) ≠ 0 := by
    intro h0
    have : a = 1 := by exact_mod_cast (sub_eq_zero.mp h0).symm
    exact hnc ⟨1, by simp [this]⟩
  have hprod_w : (1 - wL) * (1 - om * wL) * (1 - om ^ 2 * wL) = algebraMap ℚ L (1 - (a : ℚ)) := by
    rw [map_sub, map_one, ← hwL3,
      show (1 - wL) * (1 - om * wL) * (1 - om ^ 2 * wL) =
        1 - wL ^ 3 - wL * (om ^ 2 + om + 1) + wL ^ 2 * om * (om ^ 2 + om + 1) -
        wL ^ 3 * (om ^ 3 - 1) by ring,
      hom, hom3]
    ring
  have hprod_w_ne : (1 - wL) * (1 - om * wL) * (1 - om ^ 2 * wL) ≠ 0 := by
    rw [hprod_w]; exact (map_ne_zero (algebraMap ℚ L)).mpr h1sub_a_ne
  have h1w_ne : 1 - wL ≠ 0 := fun h0 => hprod_w_ne (by rw [h0, zero_mul, zero_mul])
  have h1omw_ne : 1 - om * wL ≠ 0 := fun h0 => hprod_w_ne (by rw [h0, mul_zero, zero_mul])
  have h1om2w_ne : 1 - om ^ 2 * wL ≠ 0 := fun h0 => hprod_w_ne (by rw [h0, mul_zero])
  have htQ_ne : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht0
  have h1omt_ne : 1 - om * tL ≠ 0 := by
    intro h0
    have := T.E_lin_indep 1 (-(t : ℚ)) (by simpa [tL, sub_eq_add_neg, neg_mul, mul_comm] using h0)
    norm_num at this
  have h1om2t_ne : 1 - om ^ 2 * tL ≠ 0 := by
    intro h0
    have h2 : om ^ 2 = -om - 1 := by linear_combination hom
    rw [h2] at h0
    have hlin : algebraMap ℚ L (1 + (t : ℚ)) + algebraMap ℚ L (t : ℚ) * om = 0 := by
      simp only [map_add, map_one]
      linear_combination h0
    exact htQ_ne (T.E_lin_indep _ _ hlin).2
  have hw_not_E : ∀ r : T.E, wL ≠ (r : L) := by
    intro r hr
    have hr3 : (r : L) ^ 3 = algebraMap ℚ L (a : ℚ) := by rw [← hr, hwL3]
    have haQ_ne : (a : ℚ) ≠ 0 := fun h0 => hnc ⟨0, by simp [show a = 0 by exact_mod_cast h0]⟩
    exact hncQ (T.descend_rat (a : ℚ) r haQ_ne hr3)
  have hden_ne : 1 - wL - om * tL ≠ 0 := by
    intro h0
    have hmem : (1 - om * tL) ∈ T.E :=
      sub_mem (one_mem T.E) (mul_mem T.hom_mem_E (T.E.algebraMap_mem (t : ℚ)))
    exact hw_not_E ⟨1 - om * tL, hmem⟩ (by linear_combination -h0)
  have hnum_ne : 1 - om * wL - om ^ 2 * tL ≠ 0 := by
    intro h0
    have hw_eq : wL = om ^ 2 - om * tL := by
      calc wL = om ^ 3 * wL := by rw [hom3, one_mul]
        _ = om ^ 2 * (om * wL) := by ring
        _ = om ^ 2 * (1 - om ^ 2 * tL) := by rw [show om * wL = 1 - om ^ 2 * tL by linear_combination -h0]
        _ = om ^ 2 - om * tL := by linear_combination -om * tL * hom3
    have hmem : (om ^ 2 - om * tL) ∈ T.E :=
      sub_mem (pow_mem T.hom_mem_E 2) (mul_mem T.hom_mem_E (T.E.algebraMap_mem (t : ℚ)))
    exact hw_not_E ⟨om ^ 2 - om * tL, hmem⟩ hw_eq
  let c₁ : L := l / T.τ l
  have hτl_ne : T.τ l ≠ 0 := (map_ne_zero T.τ).mpr hl_ne
  have hkL_ne : algebraMap K L k ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hk_ne
  have hkl2 : 1 - wL * om ^ 2 = algebraMap K L k * (T.τ l) ^ 3 := by
    have h := congrArg T.τ hkl
    simp only [map_sub, map_one, map_mul, map_pow, T.τ_fixes_K, T.τ_om] at h
    exact h
  have hq₁ : (1 - om * wL) / (1 - om ^ 2 * wL) = c₁ ^ 3 := by
    rw [show om * wL = wL * om by ring, show om ^ 2 * wL = wL * om ^ 2 by ring,
      hkl, hkl2, show c₁ ^ 3 = l ^ 3 / (T.τ l) ^ 3 from div_pow l (T.τ l) 3]
    field_simp [hkL_ne, pow_ne_zero 3 hτl_ne]
  let c₂ : L := T.σ c₁
  have hq₂ : (1 - om ^ 2 * wL) / (1 - wL) = c₂ ^ 3 := by
    have h := congrArg T.σ hq₁
    simp only [map_div₀, map_sub, map_one, map_mul, map_pow, T.σ_om] at h
    have hσwL : T.σ wL = om * wL := T.σ_w
    rw [hσwL] at h
    have hn : om * (om * wL) = om ^ 2 * wL := by ring
    have hd : om ^ 2 * (om * wL) = wL := by linear_combination wL * hom3
    rw [hn, hd] at h
    exact h
  have hratio_w : (1 - om * wL) / (1 - wL) = (c₁ * c₂) ^ 3 := by
    rw [mul_pow, ← hq₁, ← hq₂]
    field_simp [h1w_ne, h1om2w_ne]
  let uL : L := algebraMap ℚ L (t : ℚ) + algebraMap ℚ L (1 + (t : ℚ)) * om
  have huL_eq : uL = om * (1 - om * tL) := by
    dsimp only [uL, tL]
    simp only [map_add, map_one]
    linear_combination tL * hom
  have hτuL_eq : T.τ uL = om ^ 2 * (1 - om ^ 2 * tL) := by
    dsimp only [uL]
    simp only [map_add, map_mul, T.τ_fixes_q, T.τ_om, map_one]
    have h : algebraMap ℚ L (t : ℚ) + (1 + algebraMap ℚ L (t : ℚ)) * om ^ 2 -
        om ^ 2 * (1 - om ^ 2 * algebraMap ℚ L (t : ℚ)) =
        algebraMap ℚ L (t : ℚ) * (1 + om ^ 2 + om * om ^ 3) := by ring
    have h0 : (1 + om ^ 2 + om * om ^ 3 : L) = 0 := by rw [hom3]; linear_combination hom
    rw [h0, mul_zero] at h
    exact sub_eq_zero.mp h
  have hτuL_eq' : T.τ uL = om ^ 2 - om * tL := by
    rw [hτuL_eq]; linear_combination -om * tL * hom3
  have hom_ne : om ≠ 0 := fun h0 => by rw [h0] at hom3; norm_num at hom3
  have huL_ne : uL ≠ 0 := by rw [huL_eq]; exact mul_ne_zero hom_ne h1omt_ne
  have hτuL_ne : T.τ uL ≠ 0 := by rw [hτuL_eq]; exact mul_ne_zero (pow_ne_zero 2 hom_ne) h1om2t_ne
  have hu_mem : uL ∈ T.E :=
    add_mem (T.E.algebraMap_mem (t : ℚ))
      (mul_mem (T.E.algebraMap_mem (1 + (t : ℚ))) T.hom_mem_E)
  have hτu_mem : T.τ uL ∈ T.E := by
    rw [hτuL_eq']
    exact sub_mem (pow_mem T.hom_mem_E 2) (mul_mem T.hom_mem_E (T.E.algebraMap_mem (t : ℚ)))
  let uE : T.E := ⟨uL, hu_mem⟩
  let τuE : T.E := ⟨T.τ uL, hτu_mem⟩
  have hstep2 := step2_ratio_cross_identity wL tL om hwt hom
  let y : L := c₁ * c₂ * ((1 - wL - om * tL) / (1 - om * wL - om ^ 2 * tL))
  have hy3 : y ^ 3 = ((uE / τuE : T.E) : L) := by
    show y ^ 3 = uL / T.τ uL
    have hu_rat : uL / T.τ uL = om ^ 2 * (1 - om * tL) / (1 - om ^ 2 * tL) := by
      rw [hτuL_eq, huL_eq]
      field_simp [hom_ne, h1om2t_ne]
      exact hom3.symm
    rw [hu_rat]
    calc y ^ 3
        = (c₁ * c₂) ^ 3 * ((1 - wL - om * tL) ^ 3 / (1 - om * wL - om ^ 2 * tL) ^ 3) := by
            dsimp only [y]; rw [mul_pow, div_pow]
      _ = ((1 - om * wL) / (1 - wL)) *
          ((1 - wL - om * tL) ^ 3 / (1 - om * wL - om ^ 2 * tL) ^ 3) := by rw [hratio_w]
      _ = om ^ 2 * (1 - om * tL) / (1 - om ^ 2 * tL) := by
          rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1w_ne (pow_ne_zero 3 hnum_ne)) h1om2t_ne]
          calc (1 - om * wL) * (1 - wL - om * tL) ^ 3 * (1 - om ^ 2 * tL)
              = om ^ 3 * ((1 - wL - om * tL) ^ 3 * (1 - om * wL) * (1 - om ^ 2 * tL)) := by
                  rw [hom3]; ring
            _ = om ^ 2 * (om * (1 - wL - om * tL) ^ 3 * (1 - om * wL) * (1 - om ^ 2 * tL)) := by
                  ring
            _ = om ^ 2 * ((1 - om * wL - om ^ 2 * tL) ^ 3 * (1 - wL) * (1 - om * tL)) := by
                  rw [← hstep2]
            _ = om ^ 2 * (1 - om * tL) * ((1 - wL) * (1 - om * wL - om ^ 2 * tL) ^ 3) := by ring
  have hq_mem_ne : (uE / τuE : T.E) ≠ 0 :=
    div_ne_zero (fun h => huL_ne (congrArg Subtype.val h))
      (fun h => hτuL_ne (congrArg Subtype.val h))
  obtain ⟨rE, j, hrEj⟩ := T.kummer_E (uE / τuE) y hq_mem_ne hy3
  have hrE_ne : rE ≠ 0 := fun h0 => by
    have : ((uE / τuE : T.E) : L) = 0 := by rw [hrEj, h0]; simp
    exact hq_mem_ne (Subtype.ext this)
  obtain ⟨rc, rd, hrcd⟩ := T.E_coords rE
  have hnorm_r : (rE : L) * T.τ (rE : L) = algebraMap ℚ L (rc ^ 2 - rc * rd + rd ^ 2) := by
    rw [hrcd, map_add, map_mul, T.τ_fixes_q, T.τ_fixes_q, T.τ_om]
    simp only [map_add, map_sub, map_mul, map_pow]
    rw [show (algebraMap ℚ L rc + algebraMap ℚ L rd * om) *
          (algebraMap ℚ L rc + algebraMap ℚ L rd * om ^ 2) =
          (algebraMap ℚ L rc ^ 2 - algebraMap ℚ L rc * algebraMap ℚ L rd + algebraMap ℚ L rd ^ 2) +
          algebraMap ℚ L rc * algebraMap ℚ L rd * (om ^ 2 + om + 1) +
          algebraMap ℚ L rd ^ 2 * (om ^ 3 - 1) by ring,
        hom, hom3]
    ring
  have hτ2_u : T.τ (T.τ uL) = uL := by
    have h1 : ∀ z : L, T.τ (T.τ z) = z := by
      intro z
      have h : z ∈ Algebra.adjoin K ({om} : Set L) := by rw [hLgen]; trivial
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ h
      · intro v hv; rw [Set.mem_singleton_iff] at hv
        rw [hv, T.τ_om, map_pow, T.τ_om]; linear_combination om * hom3
      · intro x; rw [T.τ_fixes_K, T.τ_fixes_K]
      · intro _ _ _ _ h1 h2; simp only [map_add, h1, h2]
      · intro _ _ _ _ h1 h2; simp only [map_mul, h1, h2]
    exact h1 uL
  have hprod_τ : (1 : L) = algebraMap ℚ L (a : ℚ) ^ (2 * (j : ℕ)) *
      ((rE : L) * T.τ (rE : L)) ^ 3 := by
    have h1 : uL / T.τ uL = algebraMap ℚ L (a : ℚ) ^ (j : ℕ) * (rE : L) ^ 3 := hrEj
    have h2 : T.τ uL / uL = algebraMap ℚ L (a : ℚ) ^ (j : ℕ) * (T.τ (rE : L)) ^ 3 := by
      have := congrArg T.τ h1
      simp only [map_div₀, map_mul, map_pow, T.τ_fixes_q, hτ2_u] at this
      exact this
    calc (1 : L) = (uL / T.τ uL) * (T.τ uL / uL) := by field_simp [huL_ne, hτuL_ne]
      _ = (algebraMap ℚ L (a : ℚ) ^ (j : ℕ) * (rE : L) ^ 3) *
          (algebraMap ℚ L (a : ℚ) ^ (j : ℕ) * (T.τ (rE : L)) ^ 3) := by rw [h1, h2]
      _ = algebraMap ℚ L (a : ℚ) ^ (2 * (j : ℕ)) * ((rE : L) * T.τ (rE : L)) ^ 3 := by
          rw [two_mul, pow_add]; ring
  have hj0 : j = 0 := by
    by_contra hj
    have hnr_ne : (rc ^ 2 - rc * rd + rd ^ 2 : ℚ) ≠ 0 := by
      intro h0
      rw [hnorm_r, h0, map_zero, zero_pow (by decide), mul_zero] at hprod_τ
      exact one_ne_zero hprod_τ
    have hq_cube : algebraMap ℚ L ((rc ^ 2 - rc * rd + rd ^ 2)⁻¹ ^ 3) =
        algebraMap ℚ L ((a : ℚ) ^ (2 * (j : ℕ))) := by
      rw [map_pow, map_inv₀, ← hnorm_r, map_pow, inv_pow]
      exact inv_eq_of_mul_eq_one_left hprod_τ.symm
    exact absurd_of_a_pow_cube hnc hj ((algebraMap ℚ L).injective hq_cube)
  have hu_div_cube : uL / T.τ uL = (rE : L) ^ 3 := by
    have : uL / T.τ uL = algebraMap ℚ L (a : ℚ) ^ (j : ℕ) * (rE : L) ^ 3 := hrEj
    rw [hj0] at this
    simpa using this
  let nu : ℚ := (t : ℚ) ^ 2 + (t : ℚ) + 1
  have hnu : uL * T.τ uL = algebraMap ℚ L nu := by
    dsimp only [uL, nu]
    rw [hτuL_eq']
    simp only [map_add, map_pow, map_one]
    change (tL + (1 + tL) * om) * (om ^ 2 - om * tL) = tL ^ 2 + tL + 1
    rw [show (tL + (1 + tL) * om) * (om ^ 2 - om * tL) =
      tL ^ 2 + tL + 1 + (1 + tL) * (om ^ 3 - 1) - tL ^ 2 * (om ^ 2 + om + 1) by ring,
      hom3, hom]
    ring
  have hnu_ne : nu ≠ 0 := fun h0 => by
    have : uL * T.τ uL = 0 := by rw [hnu, h0, map_zero]
    exact mul_ne_zero huL_ne hτuL_ne this
  let vE : T.E := rE ^ 2 / uE
  have hv_eq : uL = algebraMap ℚ L (nu ^ 2) * (vE : L) ^ 3 := by
    change uL = algebraMap ℚ L (nu ^ 2) * ((rE : L) ^ 2 / uL) ^ 3
    rw [map_pow, ← hnu, div_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, ← hu_div_cube]
    field_simp [huL_ne, hτuL_ne]
  obtain ⟨vx, vy, hvxy⟩ := T.E_coords vE
  have hv_nonzero : vx ≠ 0 ∨ vy ≠ 0 := by
    by_contra h
    push Not at h
    have hv0 : (vE : L) = 0 := by rw [hvxy, h.1, h.2]; simp
    rw [hv0, zero_pow (by decide), mul_zero] at hv_eq
    exact huL_ne hv_eq
  let M : ℕ := vx.den * vy.den
  have hM_pos : 0 < M := Nat.mul_pos vx.den_pos vy.den_pos
  let r₀ : ℤ := vx.num * vy.den
  let s₀ : ℤ := vy.num * vx.den
  have hrv : (r₀ : ℚ) / M = vx := by
    have hd2 : (vy.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr vy.den_pos.ne'
    calc (r₀ : ℚ) / M = ((vx.num : ℚ) / vx.den) * ((vy.den : ℚ) / vy.den) := by
            dsimp only [r₀, M]; push_cast; ring
      _ = vx := by rw [vx.num_div_den, div_self hd2, mul_one]
  have hsv : (s₀ : ℚ) / M = vy := by
    have hd1 : (vx.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr vx.den_pos.ne'
    calc (s₀ : ℚ) / M = ((vy.num : ℚ) / vy.den) * ((vx.den : ℚ) / vx.den) := by
            dsimp only [s₀, M]; push_cast; ring
      _ = vy := by rw [vy.num_div_den, div_self hd1, mul_one]
  let g : ℕ := Int.gcd r₀ s₀
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
    have hr0 : r₀ = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.1
    have hs0 : s₀ = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.2
    rcases hv_nonzero with hx | hy
    · exact hx (by rw [← hrv, hr0]; simp)
    · exact hy (by rw [← hsv, hs0]; simp)
  let r₁ : ℤ := r₀ / g
  let s₁ : ℤ := s₀ / g
  have hgr₁ : (g : ℤ) * r₁ = r₀ := Int.mul_ediv_cancel' (Int.gcd_dvd_left r₀ s₀)
  have hgs₁ : (g : ℤ) * s₁ = s₀ := Int.mul_ediv_cancel' (Int.gcd_dvd_right r₀ s₀)
  have hgcd₁ : Int.gcd r₁ s₁ = 1 := by
    have hmul : g * Int.gcd r₁ s₁ = g := by
      calc g * Int.gcd r₁ s₁
          = Int.gcd ((g : ℤ) * r₁) ((g : ℤ) * s₁) := by
              rw [Int.gcd_mul_left, Int.natAbs_natCast]
        _ = Int.gcd r₀ s₀ := by rw [hgr₁, hgs₁]
        _ = g := rfl
    exact mul_left_cancel₀ hg_pos.ne' (by simpa using hmul)
  let q₁ : ℚ := nu ^ 2 * ((g : ℚ) / M) ^ 3
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hv_scale : (vE : L) = algebraMap ℚ L ((g : ℚ) / M) *
      (algebraMap ℚ L (r₁ : ℚ) + algebraMap ℚ L (s₁ : ℚ) * om) := by
    rw [hvxy, ← hrv, ← hsv]
    have h1 : (r₀ : ℚ) / M = ((g : ℚ) / M) * r₁ := by
      have : (r₀ : ℚ) = (g : ℚ) * r₁ := by exact_mod_cast hgr₁.symm
      rw [this]; ring
    have h2 : (s₀ : ℚ) / M = ((g : ℚ) / M) * s₁ := by
      have : (s₀ : ℚ) = (g : ℚ) * s₁ := by exact_mod_cast hgs₁.symm
      rw [this]; ring
    rw [h1, h2, map_mul, map_mul]
    ring
  let A₁ : ℤ := r₁ ^ 3 + s₁ ^ 3 - 3 * r₁ * s₁ ^ 2
  let B₁ : ℤ := 3 * r₁ * s₁ * (r₁ - s₁)
  have hu_cube : algebraMap ℚ L (t : ℚ) + algebraMap ℚ L (1 + (t : ℚ)) * om =
      algebraMap ℚ L (q₁ * (A₁ : ℚ)) + algebraMap ℚ L (q₁ * (B₁ : ℚ)) * om := by
    change uL = _
    rw [hv_eq, hv_scale, mul_pow, eisenstein_cube_coords _ _ om hom]
    dsimp only [q₁, A₁, B₁]
    simp only [map_mul, map_pow, map_div₀]
    push_cast
    simp only [map_ofNat]
    ring
  have hlin_diff : algebraMap ℚ L ((t : ℚ) - q₁ * A₁) +
      algebraMap ℚ L ((1 + (t : ℚ)) - q₁ * B₁) * om = 0 := by
    simp only [map_sub]
    linear_combination hu_cube
  have ⟨hEqA, hEqB⟩ := T.E_lin_indep _ _ hlin_diff
  have htA : (t : ℚ) = q₁ * A₁ := sub_eq_zero.mp hEqA
  have h1tB : (1 + (t : ℚ)) = q₁ * B₁ := sub_eq_zero.mp hEqB
  have hqBA : q₁ * ((B₁ - A₁ : ℤ) : ℚ) = 1 := by
    push_cast; linarith
  have hBA_ne : B₁ - A₁ ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, mul_zero] at hqBA
    norm_num at hqBA
  have hA_eq : A₁ = t * (B₁ - A₁) := by
    have hQ : (A₁ : ℚ) = (t : ℚ) * ((B₁ - A₁ : ℤ) : ℚ) := by
      have := congrArg (fun x : ℚ => x * ((B₁ - A₁ : ℤ) : ℚ)) htA
      rw [mul_assoc, mul_comm (A₁ : ℚ), ← mul_assoc, hqBA, one_mul] at this
      exact this.symm
    exact_mod_cast hQ
  have hB_eq : B₁ = (1 + t) * (B₁ - A₁) := by
    have hQ : (B₁ : ℚ) = (1 + (t : ℚ)) * ((B₁ - A₁ : ℤ) : ℚ) := by
      have := congrArg (fun x : ℚ => x * ((B₁ - A₁ : ℤ) : ℚ)) h1tB
      rw [mul_assoc, mul_comm (B₁ : ℚ), ← mul_assoc, hqBA, one_mul] at this
      exact this.symm
    exact_mod_cast hQ
  have hdvd_gcd : (B₁ - A₁).natAbs ∣ Int.gcd A₁ B₁ := by
    have hdA : ((B₁ - A₁).natAbs : ℤ) ∣ A₁ := Int.natAbs_dvd.mpr ⟨t, by linear_combination hA_eq⟩
    have hdB : ((B₁ - A₁).natAbs : ℤ) ∣ B₁ := Int.natAbs_dvd.mpr ⟨1 + t, by linear_combination hB_eq⟩
    exact Int.dvd_gcd hdA hdB
  have hgcd_mem : Int.gcd A₁ B₁ = 1 ∨ Int.gcd A₁ B₁ = 3 :=
    eisenstein_cube_gcd_mem r₁ s₁ hgcd₁
  have hBA_abs : (B₁ - A₁).natAbs = 1 ∨ (B₁ - A₁).natAbs = 3 := by
    rcases hgcd_mem with h1 | h3
    · rw [h1] at hdvd_gcd; exact Or.inl (Nat.eq_one_of_dvd_one hdvd_gcd)
    · rw [h3] at hdvd_gcd
      exact Nat.prime_three.eq_one_or_self_of_dvd _ hdvd_gcd
  have hBA_val : B₁ - A₁ = 1 ∨ B₁ - A₁ = 3 ∨ B₁ - A₁ = -1 ∨ B₁ - A₁ = -3 := by
    rcases hBA_abs with h1 | h3
    · rcases Int.natAbs_eq (B₁ - A₁) with hp | hn
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · rcases Int.natAbs_eq (B₁ - A₁) with hp | hn
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  have hBA_form : B₁ - A₁ = -r₁ ^ 3 - s₁ ^ 3 + 3 * r₁ ^ 2 * s₁ := by dsimp only [A₁, B₁]; ring
  rcases hBA_val with h1 | h3 | hm1 | hm3
  · exact ⟨t, r₁, s₁, ht, ht0, ht1, Int.isCoprime_iff_gcd_eq_one.mpr hgcd₁,
      Or.inl (by linarith), by rw [← hBA_form]; exact hA_eq⟩
  · exact ⟨t, r₁, s₁, ht, ht0, ht1, Int.isCoprime_iff_gcd_eq_one.mpr hgcd₁,
      Or.inr (by linarith), by rw [← hBA_form]; exact hA_eq⟩
  · refine ⟨t, -r₁, -s₁, ht, ht0, ht1, (Int.isCoprime_iff_gcd_eq_one.mpr hgcd₁).neg_neg,
      Or.inl (by linear_combination -hBA_form - hm1), ?_⟩
    have : (-r₁) ^ 3 + (-s₁) ^ 3 - 3 * (-r₁) * (-s₁) ^ 2 = -A₁ := by dsimp only [A₁]; ring
    have h2 : -(-r₁) ^ 3 - (-s₁) ^ 3 + 3 * (-r₁) ^ 2 * (-s₁) = -(B₁ - A₁) := by
      dsimp only [A₁, B₁]; ring
    rw [this, h2]; linear_combination -hA_eq
  · refine ⟨t, -r₁, -s₁, ht, ht0, ht1, (Int.isCoprime_iff_gcd_eq_one.mpr hgcd₁).neg_neg,
      Or.inr (by linear_combination -hBA_form - hm3), ?_⟩
    have : (-r₁) ^ 3 + (-s₁) ^ 3 - 3 * (-r₁) * (-s₁) ^ 2 = -A₁ := by dsimp only [A₁]; ring
    have h2 : -(-r₁) ^ 3 - (-s₁) ^ 3 + 3 * (-r₁) ^ 2 * (-s₁) = -(B₁ - A₁) := by
      dsimp only [A₁, B₁]; ring
    rw [this, h2]; linear_combination -hA_eq

/-- Corollary stating the descent directly in terms of Hoshi's `m = 0` simplest-cubic Thue
    equation `X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3 ∈ {1, 3}`. -/
theorem noncube_radical_descent_to_thue_XY (a : ℤ) (hnc : ¬ ∃ c : ℤ, c ^ 3 = a)
    {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
    (w : K) (om : L)
    (hw : w ^ 3 = (a : K))
    (hom : om ^ 2 + om + 1 = 0)
    (hKgen : Algebra.adjoin ℚ ({w} : Set K) = ⊤)
    (hLgen : Algebra.adjoin K ({om} : Set L) = ⊤)
    (hcond : ∃ k : K, k ≠ 0 ∧ ∃ l : L, l ≠ 0 ∧
      1 - algebraMap K L w * om = algebraMap K L k * l ^ 3) :
    ∃ t X Y : ℤ,
      1 - a = t ^ 3 ∧ t ≠ 0 ∧ t ≠ 1 ∧
      IsCoprime X Y ∧
      (X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3 = 1 ∨ X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3 = 3) ∧
      (Y ^ 3 - X ^ 3 - 3 * Y * X ^ 2) = t * (X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3) := by
  obtain ⟨t, r, s, ht, ht0, ht1, hcop, hval, hA⟩ :=
    noncube_radical_descent_to_eisenstein a hnc w om hw hom hKgen hLgen hcond
  refine ⟨t, -s, r, ht, ht0, ht1, hcop.symm.neg_left, ?_, ?_⟩
  · have : (-s) ^ 3 - 3 * (-s) * r ^ 2 - r ^ 3 = -r ^ 3 - s ^ 3 + 3 * r ^ 2 * s := by ring
    rw [this]; exact hval
  · have h1 : r ^ 3 - (-s) ^ 3 - 3 * r * (-s) ^ 2 = r ^ 3 + s ^ 3 - 3 * r * s ^ 2 := by ring
    have h2 : (-s) ^ 3 - 3 * (-s) * r ^ 2 - r ^ 3 = -r ^ 3 - s ^ 3 + 3 * r ^ 2 * s := by ring
    rw [h1, h2]; exact hA

/-- Checks `(r, s) ∈ {(-1,0), (0,-1), (1,1)}` (`B - A = 1, t = -1, a = 2`),
    `(-3,-1), (1,-2), (2,3)` (`B - A = 1, t = -19, a = 6860`), and
    `(-1,-2), (-1,1), (2,1)` (`B - A = 3, t = 1, a = 0`), together with the bijection
    `(X, Y) = (-s, r)` onto the 9 solutions of `X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3 ∈ {1, 3}`. -/
theorem primitive_table_nine_solutions :
    let check (r s d t a : ℤ) : Prop :=
      IsCoprime r s ∧
      (-r ^ 3 - s ^ 3 + 3 * r ^ 2 * s) = d ∧
      (r ^ 3 + s ^ 3 - 3 * r * s ^ 2) = t * d ∧
      1 - t ^ 3 = a ∧
      ((-s) ^ 3 - 3 * (-s) * r ^ 2 - r ^ 3) = d
    check (-1) 0 1 (-1) 2 ∧
    check 0 (-1) 1 (-1) 2 ∧
    check 1 1 1 (-1) 2 ∧
    check (-3) (-1) 1 (-19) 6860 ∧
    check 1 (-2) 1 (-19) 6860 ∧
    check 2 3 1 (-19) 6860 ∧
    check (-1) (-2) 3 1 0 ∧
    check (-1) 1 3 1 0 ∧
    check 2 1 3 1 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨Int.isCoprime_iff_gcd_eq_one.mpr (by decide), by norm_num, by norm_num, by norm_num,
      by norm_num⟩

theorem cubic_radical_classification_of_thue
    (hThue : ∀ X Y : ℤ, IsCoprime X Y →
      (X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3 = 1 ∨ X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3 = 3) →
      (X, Y) ∈ ({(0, -1), (1, 0), (-1, 1), (1, -3), (2, 1), (-3, 2),
                 (2, -1), (-1, -1), (-1, 2)} : Set (ℤ × ℤ)))
    (a : ℤ) (hnc : ¬ ∃ c : ℤ, c ^ 3 = a)
    {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
    (w : K) (om : L)
    (hw : w ^ 3 = (a : K))
    (hom : om ^ 2 + om + 1 = 0)
    (hKgen : Algebra.adjoin ℚ ({w} : Set K) = ⊤)
    (hLgen : Algebra.adjoin K ({om} : Set L) = ⊤) :
    (∃ k : K, k ≠ 0 ∧ ∃ l : L, l ≠ 0 ∧
      1 - algebraMap K L w * om = algebraMap K L k * l ^ 3) ↔
    (a = 2 ∨ a = 6860) := by
  constructor
  · intro hcond
    obtain ⟨t, X, Y, ht, ht0, ht1, hcop, hval, hA⟩ :=
      noncube_radical_descent_to_thue_XY a hnc w om hw hom hKgen hLgen hcond
    have hmem := hThue X Y hcop hval
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num at hA; exact Or.inl (by rw [← hA] at ht; norm_num at ht; omega)
    · norm_num at hA; exact Or.inl (by rw [← hA] at ht; norm_num at ht; omega)
    · norm_num at hA; exact Or.inl (by rw [← hA] at ht; norm_num at ht; omega)
    · norm_num at hA; exact Or.inr (by rw [← hA] at ht; norm_num at ht; omega)
    · norm_num at hA; exact Or.inr (by rw [← hA] at ht; norm_num at ht; omega)
    · norm_num at hA; exact Or.inr (by rw [← hA] at ht; norm_num at ht; omega)
    · norm_num at hA; exact absurd hA ht1
    · norm_num at hA; exact absurd hA ht1
    · norm_num at hA; exact absurd hA ht1
  · rintro (rfl | rfl)
    · have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
      have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
      have hwL : (algebraMap K L w) ^ 3 = 2 := by
        rw [← map_pow, hw, Int.cast_ofNat, map_ofNat]
      have h9L : (9 : L) ≠ 0 := by norm_num
      have h9K : (9 : K) ≠ 0 := by norm_num
      have hom3 : om ^ 3 = 1 := by linear_combination (om - 1) * hom
      let wL : L := algebraMap K L w
      let l : L := (1 + wL) * (wL + om)
      have hid : l ^ 3 = -9 * (1 - wL * om) := by
        dsimp only [l]
        have h1w : (1 + wL) ^ 3 = 3 * (1 + wL + wL ^ 2) := by linear_combination hwL
        have hwz : (wL + om) ^ 3 = 3 * (1 - wL - wL * om + wL ^ 2 * om) := by
          linear_combination hwL + hom3 + 3 * wL * hom
        calc ((1 + wL) * (wL + om)) ^ 3
            = (1 + wL) ^ 3 * (wL + om) ^ 3 := by ring
          _ = 3 * (1 + wL + wL ^ 2) * (3 * (1 - wL - wL * om + wL ^ 2 * om)) := by rw [h1w, hwz]
          _ = 9 * ((1 - wL ^ 3) + wL * om * (wL ^ 3 - 1)) := by ring
          _ = -9 * (1 - wL * om) := by rw [hwL]; ring
      have h1sub_ne : 1 - wL * om ≠ 0 := by
        intro h0
        have hmul : wL * om = 1 := (sub_eq_zero.mp h0).symm
        have h21 : (2 : L) = 1 := by
          calc (2 : L) = wL ^ 3 * om ^ 3 := by rw [hwL, hom3, mul_one]
            _ = (wL * om) ^ 3 := by ring
            _ = 1 := by rw [hmul, one_pow]
        norm_num at h21
      have hl_ne : l ≠ 0 := fun h0 => by
        have : (-9 : L) * (1 - wL * om) = 0 := by rw [← hid, h0, zero_pow (by decide)]
        exact (mul_ne_zero (neg_ne_zero.mpr h9L) h1sub_ne) this
      refine ⟨(-1 / 9 : K), div_ne_zero (neg_ne_zero.mpr one_ne_zero) h9K, l, hl_ne, ?_⟩
      have hmap : algebraMap K L (-1 / 9 : K) = (-1 / 9 : L) := by
        rw [map_div₀, map_neg, map_one, map_ofNat]
      rw [hmap, hid]
      change 1 - wL * om = (-1 / 9 : L) * (-9 * (1 - wL * om))
      field_simp [h9L]
    · have h := (witness_6860).2.2.2.2 K L w om (by simpa using hw) hom
      exact h.2

theorem exists_cubic_tower (a : ℚ) (hnc : ¬ ∃ c : ℚ, c ^ 3 = a) :
    ∃ (K L : Type) (_ : Field K) (_ : Field L)
      (_ : Algebra ℚ K) (_ : Algebra K L) (_ : Algebra ℚ L) (_ : IsScalarTower ℚ K L)
      (w : K) (om : L),
      w ^ 3 = algebraMap ℚ K a ∧
      om ^ 2 + om + 1 = 0 ∧
      Algebra.adjoin ℚ ({w} : Set K) = ⊤ ∧
      Algebra.adjoin K ({om} : Set L) = ⊤ := by
  have : Fact (Irreducible (X ^ 3 - C a : ℚ[X])) := ⟨irreducible_X3_sub_C_of_noncube hnc⟩
  let K : Type := AdjoinRoot (X ^ 3 - C a : ℚ[X])
  let w : K := AdjoinRoot.root (X ^ 3 - C a : ℚ[X])
  have hw : w ^ 3 = algebraMap ℚ K a := by
    have h0 := AdjoinRoot.eval₂_root (X ^ 3 - C a : ℚ[X])
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hKgen : Algebra.adjoin ℚ ({w} : Set K) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top (f := X ^ 3 - C a)
  have hminK : minpoly ℚ w = X ^ 3 - C a := by
    refine (minpoly.eq_of_irreducible_of_monic (irreducible_X3_sub_C_of_noncube hnc) ?_ ?_).symm
    · simp [hw]
    · monicity!
  have hIntK : IsIntegral ℚ w := ⟨X ^ 3 - C a, by monicity!, by simp [hw]⟩
  have hKdim : Module.finrank ℚ K = 3 := by
    let pb := powerBasisOfAdjoinTop hIntK hKgen
    rw [pb.finrank, show pb.dim = (minpoly ℚ pb.gen).natDegree from pb.natDegree_minpoly.symm,
      powerBasisOfAdjoinTop_gen, hminK]
    compute_degree!
  have : Fact (Irreducible (X ^ 2 + X + 1 : K[X])) :=
    ⟨irreducible_cyclotomic3_of_finrank_three hKdim⟩
  let L : Type := AdjoinRoot (X ^ 2 + X + 1 : K[X])
  let om : L := AdjoinRoot.root (X ^ 2 + X + 1 : K[X])
  have hom : om ^ 2 + om + 1 = 0 := by
    have h0 := AdjoinRoot.eval₂_root (X ^ 2 + X + 1 : K[X])
    simpa [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using h0
  have hLgen : Algebra.adjoin K ({om} : Set L) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top (f := X ^ 2 + X + 1)
  refine ⟨K, L, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, w, om, hw, hom, hKgen, hLgen⟩

/-- The rational parameter `t(r, s) = (r³ + s³ - 3rs²) / (-r³ - s³ + 3r²s)`. -/
def tRat (r s : ℚ) : ℚ :=
  (r ^ 3 + s ^ 3 - 3 * r * s ^ 2) / (-r ^ 3 - s ^ 3 + 3 * r ^ 2 * s)

/-- The rational radicand `a(r, s) = 1 - t(r, s)³`. -/
def aRat (r s : ℚ) : ℚ :=
  1 - (tRat r s) ^ 3

/-- via Mathlib's `fermatLastTheoremThree`, if `t : ℚ` satisfies `t ≠ 0` and `t ≠ 1`,
    then `1 - t ^ 3` is not a cube in `ℚ`. -/
private lemma one_sub_cube_not_rat_cube {t : ℚ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    ¬ ∃ c : ℚ, c ^ 3 = 1 - t ^ 3 := by
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hc
    have ht3 : t ^ 3 = 1 := by linarith
    have : (t - 1) * (t ^ 2 + t + 1) = 0 := by linear_combination ht3
    rcases mul_eq_zero.mp this with h1 | h2
    · exact ht1 (sub_eq_zero.mp h1)
    · exact not_isRoot_cyclotomic3_rat t h2
  let d : ℕ := c.den * t.den
  have hd_pos : 0 < d := Nat.mul_pos c.den_pos t.den_pos
  let u : ℤ := c.num * t.den
  let v : ℤ := t.num * c.den
  have hu_eq : (u : ℚ) = c * d := by
    have hd1 : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_pos.ne'
    calc (u : ℚ) = ((c.num : ℚ) / c.den) * ((c.den : ℚ) * t.den) := by
            dsimp only [u]; push_cast; field_simp [hd1]
      _ = c * d := by rw [c.num_div_den]; dsimp only [d]; push_cast; rfl
  have hv_eq : (v : ℚ) = t * d := by
    have hd2 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_pos.ne'
    calc (v : ℚ) = ((t.num : ℚ) / t.den) * ((c.den : ℚ) * t.den) := by
            dsimp only [v]; push_cast; field_simp [hd2]
      _ = t * d := by rw [t.num_div_den]; dsimp only [d]; push_cast; rfl
  have hsumQ : (u : ℚ) ^ 3 + (v : ℚ) ^ 3 = (d : ℚ) ^ 3 := by
    rw [hu_eq, hv_eq, mul_pow, mul_pow, ← add_mul, show c ^ 3 + t ^ 3 = 1 by linarith, one_mul]
  have hsumZ : u ^ 3 + v ^ 3 = (d : ℤ) ^ 3 := by exact_mod_cast hsumQ
  have hu_ne : u ≠ 0 := fun h0 => by
    have : c * d = 0 := by rw [← hu_eq, h0]; simp
    exact (mul_ne_zero hc0 (Nat.cast_ne_zero.mpr hd_pos.ne')) this
  have hv_ne : v ≠ 0 := fun h0 => by
    have : t * d = 0 := by rw [← hv_eq, h0]; simp
    exact (mul_ne_zero ht0 (Nat.cast_ne_zero.mpr hd_pos.ne')) this
  have hd_ne : d ≠ 0 := hd_pos.ne'
  by_cases hu : 0 < u <;> by_cases hv : 0 < v
  · refine fermatLastTheoremThree u.natAbs v.natAbs d (by omega) (by omega) hd_ne ?_
    have h1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu.le
    have h2 : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv.le
    exact_mod_cast (by rw [h1, h2]; exact hsumZ : (u.natAbs : ℤ) ^ 3 + (v.natAbs : ℤ) ^ 3 = (d : ℤ) ^ 3)
  · have hvn : 0 < -v := by omega
    refine fermatLastTheoremThree d (-v).natAbs u.natAbs hd_ne (by omega) (by omega) ?_
    have h1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu.le
    have h2 : ((-v).natAbs : ℤ) = -v := Int.natAbs_of_nonneg hvn.le
    exact_mod_cast (by rw [h1, h2]; linear_combination -hsumZ :
      (d : ℤ) ^ 3 + ((-v).natAbs : ℤ) ^ 3 = (u.natAbs : ℤ) ^ 3)
  · have hun : 0 < -u := by omega
    refine fermatLastTheoremThree d (-u).natAbs v.natAbs hd_ne (by omega) (by omega) ?_
    have h1 : ((-u).natAbs : ℤ) = -u := Int.natAbs_of_nonneg hun.le
    have h2 : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv.le
    exact_mod_cast (by rw [h1, h2]; linear_combination -hsumZ :
      (d : ℤ) ^ 3 + ((-u).natAbs : ℤ) ^ 3 = (v.natAbs : ℤ) ^ 3)
  · have hun : u < 0 := by omega
    have hvn : v < 0 := by omega
    have h1 : u ^ 3 < 0 := by nlinarith [sq_nonneg u]
    have h2 : v ^ 3 < 0 := by nlinarith [sq_nonneg v]
    have h3 : (0 : ℤ) < (d : ℤ) ^ 3 := by positivity
    linarith

/-- 1. For every `r s : ℚ` with `-r ^ 3 - s ^ 3 + 3 * r ^ 2 * s ≠ 0` and `tRat r s ∉ {0, 1}`,
       `aRat r s` is a noncube in `ℚ` (by `fermatLastTheoremThree`), and in every field tower
       `ℚ → K = ℚ(w) → L = K(om)` with `w ^ 3 = aRat r s` and `om ^ 2 + om + 1 = 0`,
       `1 - w * om ∈ Kˣ · Lˣ³` holds unconditionally.
    2. The set of resulting rational radicands `aRat r s` is infinite. -/
theorem infinite_rational_radical_family :
    (∀ (r s : ℚ), -r ^ 3 - s ^ 3 + 3 * r ^ 2 * s ≠ 0 → tRat r s ≠ 0 → tRat r s ≠ 1 →
      (¬ ∃ c : ℚ, c ^ 3 = aRat r s) ∧
      ∀ (K L : Type*) [Field K] [Field L]
        [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
        (w : K) (om : L),
        w ^ 3 = algebraMap ℚ K (aRat r s) →
        om ^ 2 + om + 1 = 0 →
        Algebra.adjoin ℚ ({w} : Set K) = ⊤ →
        Algebra.adjoin K ({om} : Set L) = ⊤ →
        ∃ k : K, k ≠ 0 ∧ ∃ l : L, l ≠ 0 ∧
          1 - algebraMap K L w * om = algebraMap K L k * l ^ 3) ∧
    Set.Infinite { a : ℚ | ∃ r s : ℚ,
      -r ^ 3 - s ^ 3 + 3 * r ^ 2 * s ≠ 0 ∧ tRat r s ≠ 0 ∧ tRat r s ≠ 1 ∧ a = aRat r s } := by
  constructor
  · intro r s hden ht0 ht1
    have hncQ : ¬ ∃ c : ℚ, c ^ 3 = aRat r s := one_sub_cube_not_rat_cube ht0 ht1
    refine ⟨hncQ, ?_⟩
    intro K L _ _ _ _ _ _ w om hw hom hKgen hLgen
    let T := buildCubicTowerData hncQ w om hw hom hKgen hLgen
    have hom3 : om ^ 3 = 1 := by linear_combination (om - 1) * hom
    let wL : L := algebraMap K L w
    let t : ℚ := tRat r s
    let tL : L := algebraMap ℚ L t
    let D : ℚ := -r ^ 3 - s ^ 3 + 3 * r ^ 2 * s
    let A : ℚ := r ^ 3 + s ^ 3 - 3 * r * s ^ 2
    let B : ℚ := 3 * r * s * (r - s)
    have hD_ne : D ≠ 0 := hden
    have hD_eq : B - A = D := by dsimp only [A, B, D]; ring
    have hwL3 : wL ^ 3 = algebraMap ℚ L (aRat r s) := by
      change (algebraMap K L w) ^ 3 = algebraMap ℚ L (aRat r s)
      rw [← map_pow, hw, ← IsScalarTower.algebraMap_apply ℚ K L (aRat r s)]
    have hwt : wL ^ 3 + tL ^ 3 = 1 := by
      rw [hwL3]
      change algebraMap ℚ L (1 - t ^ 3) + (algebraMap ℚ L t) ^ 3 = 1
      rw [← map_pow, ← map_add, sub_add_cancel, map_one]
    have ha_ne_1 : aRat r s ≠ 1 := by
      intro h1
      have : t ^ 3 = 0 := by dsimp only [aRat, t] at h1; linarith
      exact ht0 (eq_zero_of_pow_eq_zero this)
    have h1sub_a_ne : 1 - aRat r s ≠ 0 := sub_ne_zero.mpr ha_ne_1.symm
    have hprod_w : (1 - wL) * (1 - om * wL) * (1 - om ^ 2 * wL) =
        algebraMap ℚ L (1 - aRat r s) := by
      rw [map_sub, map_one, ← hwL3,
        show (1 - wL) * (1 - om * wL) * (1 - om ^ 2 * wL) =
          1 - wL ^ 3 - wL * (om ^ 2 + om + 1) + wL ^ 2 * om * (om ^ 2 + om + 1) -
          wL ^ 3 * (om ^ 3 - 1) by ring,
        hom, hom3]
      ring
    have hprod_w_ne : (1 - wL) * (1 - om * wL) * (1 - om ^ 2 * wL) ≠ 0 := by
      rw [hprod_w]; exact (map_ne_zero (algebraMap ℚ L)).mpr h1sub_a_ne
    have h1w_ne : 1 - wL ≠ 0 := fun h0 => hprod_w_ne (by rw [h0, zero_mul, zero_mul])
    have h1omw_ne : 1 - om * wL ≠ 0 := fun h0 => hprod_w_ne (by rw [h0, mul_zero, zero_mul])
    have h1omt_ne : 1 - om * tL ≠ 0 := by
      intro h0
      have := T.E_lin_indep 1 (-t) (by simpa [tL, sub_eq_add_neg, neg_mul, mul_comm] using h0)
      norm_num at this
    have h1om2t_ne : 1 - om ^ 2 * tL ≠ 0 := by
      intro h0
      have h2 : om ^ 2 = -om - 1 := by linear_combination hom
      rw [h2] at h0
      have hlin : algebraMap ℚ L (1 + t) + algebraMap ℚ L t * om = 0 := by
        simp only [map_add, map_one]; linear_combination h0
      exact ht0 (T.E_lin_indep _ _ hlin).2
    have hw_not_E : ∀ z : T.E, wL ≠ (z : L) := by
      intro z hz
      have hz3 : (z : L) ^ 3 = algebraMap ℚ L (aRat r s) := by rw [← hz, hwL3]
      have ha_ne_0 : aRat r s ≠ 0 := fun h0 => hncQ ⟨0, by simp [h0]⟩
      exact hncQ (T.descend_rat (aRat r s) z ha_ne_0 hz3)
    have hden_ne : 1 - wL - om * tL ≠ 0 := by
      intro h0
      have hmem : (1 - om * tL) ∈ T.E :=
        sub_mem (one_mem T.E) (mul_mem T.hom_mem_E (T.E.algebraMap_mem t))
      exact hw_not_E ⟨1 - om * tL, hmem⟩ (by linear_combination -h0)
    have hnum_ne : 1 - om * wL - om ^ 2 * tL ≠ 0 := by
      intro h0
      have hw_eq : wL = om ^ 2 - om * tL := by
        calc wL = om ^ 3 * wL := by rw [hom3, one_mul]
          _ = om ^ 2 * (om * wL) := by ring
          _ = om ^ 2 * (1 - om ^ 2 * tL) := by
              rw [show om * wL = 1 - om ^ 2 * tL by linear_combination -h0]
          _ = om ^ 2 - om * tL := by linear_combination -om * tL * hom3
      have hmem : (om ^ 2 - om * tL) ∈ T.E :=
        sub_mem (pow_mem T.hom_mem_E 2) (mul_mem T.hom_mem_E (T.E.algebraMap_mem t))
      exact hw_not_E ⟨om ^ 2 - om * tL, hmem⟩ hw_eq
    have hrs_ne : r ≠ 0 ∨ s ≠ 0 := by
      by_contra h; push Not at h
      exact hD_ne (by dsimp only [D]; rw [h.1, h.2]; norm_num)
    have hg1_ne : algebraMap ℚ L r + algebraMap ℚ L s * om ≠ 0 := by
      intro h0
      have ⟨hr0, hs0⟩ := T.E_lin_indep r s h0
      rcases hrs_ne with h | h <;> exact h (by assumption)
    have hg2_ne : algebraMap ℚ L r + algebraMap ℚ L s * om ^ 2 ≠ 0 := by
      intro h0
      have h2 : om ^ 2 = -om - 1 := by linear_combination hom
      rw [h2] at h0
      have hlin : algebraMap ℚ L (r - s) + algebraMap ℚ L (-s) * om = 0 := by
        simp only [map_sub, map_neg]; linear_combination h0
      have ⟨h1, h2⟩ := T.E_lin_indep _ _ hlin
      have hs0 : s = 0 := by linarith
      have hr0 : r = 0 := by linarith
      rcases hrs_ne with h | h <;> exact h (by assumption)
    have hDL_ne : algebraMap ℚ L D ≠ 0 := (map_ne_zero (algebraMap ℚ L)).mpr hD_ne
    have hom_ne : om ≠ 0 := fun h0 => by rw [h0] at hom3; norm_num at hom3
    have hu_expr : om * (1 - om * tL) =
        (1 / algebraMap ℚ L D) * (algebraMap ℚ L r + algebraMap ℚ L s * om) ^ 3 := by
      have ht_eq : t = A / D := rfl
      have h1t_eq : 1 + t = B / D := by
        rw [ht_eq]; field_simp [hD_ne]; linarith [hD_eq]
      calc om * (1 - om * tL)
          = tL + (1 + tL) * om := by linear_combination -tL * hom
        _ = algebraMap ℚ L t + algebraMap ℚ L (1 + t) * om := by
              rw [map_add, map_one]
        _ = algebraMap ℚ L (A / D) + algebraMap ℚ L (B / D) * om := by
              rw [h1t_eq, ht_eq]
        _ = (1 / algebraMap ℚ L D) * (algebraMap ℚ L A + algebraMap ℚ L B * om) := by
            simp only [map_div₀]; field_simp [hDL_ne]
        _ = (1 / algebraMap ℚ L D) * (algebraMap ℚ L r + algebraMap ℚ L s * om) ^ 3 := by
            rw [eisenstein_cube_coords _ _ om hom]
            dsimp only [A, B]
            simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    have hτu_expr : om ^ 2 * (1 - om ^ 2 * tL) =
        (1 / algebraMap ℚ L D) * (algebraMap ℚ L r + algebraMap ℚ L s * om ^ 2) ^ 3 := by
      have h := congrArg T.τ hu_expr
      simp only [map_mul, map_sub, map_one, map_pow, map_div₀, map_add, T.τ_om, T.τ_fixes_q] at h
      have hτtL : T.τ tL = tL := T.τ_fixes_q t
      rw [hτtL] at h
      exact h
    have hstep2 := step2_ratio_cross_identity wL tL om hwt hom
    let l : L := ((1 - om * wL - om ^ 2 * tL) / (1 - wL - om * tL)) *
      ((algebraMap ℚ L r + algebraMap ℚ L s * om) /
       (algebraMap ℚ L r + algebraMap ℚ L s * om ^ 2))
    have hl_ne : l ≠ 0 :=
      mul_ne_zero (div_ne_zero hnum_ne hden_ne) (div_ne_zero hg1_ne hg2_ne)
    have hk_ne : (1 - w : K) ≠ 0 := fun h0 => h1w_ne (by
      have := congrArg (algebraMap K L) h0; simpa [wL] using this)
    refine ⟨1 - w, hk_ne, l, hl_ne, ?_⟩
    have hmapk : algebraMap K L (1 - w) = 1 - wL := by simp [wL]
    rw [hmapk, mul_comm wL om]
    have hgratio : ((algebraMap ℚ L r + algebraMap ℚ L s * om) /
        (algebraMap ℚ L r + algebraMap ℚ L s * om ^ 2)) ^ 3 =
        om ^ 2 * (1 - om * tL) / (1 - om ^ 2 * tL) := by
      rw [div_pow]
      have h1 : (algebraMap ℚ L r + algebraMap ℚ L s * om) ^ 3 =
          algebraMap ℚ L D * (om * (1 - om * tL)) := by
        rw [hu_expr]; field_simp [hDL_ne]
      have h2 : (algebraMap ℚ L r + algebraMap ℚ L s * om ^ 2) ^ 3 =
          algebraMap ℚ L D * (om ^ 2 * (1 - om ^ 2 * tL)) := by
        rw [hτu_expr]; field_simp [hDL_ne]
      rw [h1, h2]
      field_simp [hDL_ne, hom_ne, h1om2t_ne]
      exact hom3.symm
    have h1 : (1 - wL) * l ^ 3 =
        (1 - wL) * (((1 - om * wL - om ^ 2 * tL) ^ 3 / (1 - wL - om * tL) ^ 3) *
          (om ^ 2 * (1 - om * tL) / (1 - om ^ 2 * tL))) := by
      dsimp only [l]; rw [mul_pow, div_pow, hgratio]
    rw [h1]
    field_simp [hden_ne, h1om2t_ne]
    linear_combination -hstep2 * om ^ 2 -
      (1 - wL - om * tL) ^ 3 * (1 - om * wL) * (1 - om ^ 2 * tL) * hom3
  · -- Infinitude: n ↦ aRat (n + 3) 1 is strictly antitone on ℕ, hence injective.
    let f : ℕ → ℚ := fun n => aRat ((n + 3 : ℕ) : ℚ) 1
    have hden_neg : ∀ n : ℕ, -(((n + 3 : ℕ) : ℚ) ^ 3) - 1 ^ 3 + 3 * ((n + 3 : ℕ) : ℚ) ^ 2 * 1 < 0 := by
      intro n
      have hn : (3 : ℚ) ≤ ((n + 3 : ℕ) : ℚ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
      nlinarith [sq_nonneg ((n + 3 : ℕ) : ℚ)]
    have hnum_pos : ∀ n : ℕ, 0 < ((n + 3 : ℕ) : ℚ) ^ 3 + 1 ^ 3 - 3 * ((n + 3 : ℕ) : ℚ) * 1 ^ 2 := by
      intro n
      have hn : (3 : ℚ) ≤ ((n + 3 : ℕ) : ℚ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
      nlinarith [sq_nonneg ((n + 3 : ℕ) : ℚ)]
    have ht_lt : ∀ n : ℕ, tRat ((n + 3 : ℕ) : ℚ) 1 < tRat ((n + 4 : ℕ) : ℚ) 1 := by
      intro n
      let r : ℚ := ((n + 3 : ℕ) : ℚ)
      have hr : (3 : ℚ) ≤ r := by dsimp only [r]; exact_mod_cast (by omega : 3 ≤ n + 3)
      have hr1 : ((n + 4 : ℕ) : ℚ) = r + 1 := by dsimp only [r]; push_cast; ring
      show tRat r 1 < tRat ((n + 4 : ℕ) : ℚ) 1
      rw [hr1]
      dsimp only [tRat]
      have hd1 : 0 < r ^ 3 - 3 * r ^ 2 + 1 := by nlinarith [sq_nonneg r]
      have hd2 : 0 < r ^ 3 - 3 * r - 1 := by nlinarith [sq_nonneg r]
      have hrewrite1 : -r ^ 3 - 1 ^ 3 + 3 * r ^ 2 * 1 = -(r ^ 3 - 3 * r ^ 2 + 1) := by ring
      have hrewrite2 : -(r + 1) ^ 3 - 1 ^ 3 + 3 * (r + 1) ^ 2 * 1 = -(r ^ 3 - 3 * r - 1) := by ring
      have hsub :
          ((r + 1) ^ 3 + 1 ^ 3 - 3 * (r + 1) * 1 ^ 2) / (-(r + 1) ^ 3 - 1 ^ 3 + 3 * (r + 1) ^ 2 * 1) -
          (r ^ 3 + 1 ^ 3 - 3 * r * 1 ^ 2) / (-r ^ 3 - 1 ^ 3 + 3 * r ^ 2 * 1) =
          3 * r * (r ^ 3 + r) / ((r ^ 3 - 3 * r ^ 2 + 1) * (r ^ 3 - 3 * r - 1)) := by
        rw [hrewrite1, hrewrite2, div_neg, div_neg, sub_neg_eq_add, add_comm]
        have hne1 : r ^ 3 - 3 * r ^ 2 + 1 ≠ 0 := hd1.ne'
        have hne2 : r ^ 3 - 3 * r - 1 ≠ 0 := hd2.ne'
        calc (r ^ 3 + 1 ^ 3 - 3 * r * 1 ^ 2) / (r ^ 3 - 3 * r ^ 2 + 1) +
               -(((r + 1) ^ 3 + 1 ^ 3 - 3 * (r + 1) * 1 ^ 2) / (r ^ 3 - 3 * r - 1))
            = (r ^ 3 + 1 ^ 3 - 3 * r * 1 ^ 2) / (r ^ 3 - 3 * r ^ 2 + 1) -
               ((r + 1) ^ 3 + 1 ^ 3 - 3 * (r + 1) * 1 ^ 2) / (r ^ 3 - 3 * r - 1) :=
                (sub_eq_add_neg _ _).symm
          _ = ((r ^ 3 + 1 ^ 3 - 3 * r * 1 ^ 2) * (r ^ 3 - 3 * r - 1) -
               (r ^ 3 - 3 * r ^ 2 + 1) * ((r + 1) ^ 3 + 1 ^ 3 - 3 * (r + 1) * 1 ^ 2)) /
              ((r ^ 3 - 3 * r ^ 2 + 1) * (r ^ 3 - 3 * r - 1)) :=
                div_sub_div _ _ hne1 hne2
          _ = 3 * r * (r ^ 3 + r) / ((r ^ 3 - 3 * r ^ 2 + 1) * (r ^ 3 - 3 * r - 1)) := by
                congr 1; ring
      have hpos : 0 < 3 * r * (r ^ 3 + r) /
          ((r ^ 3 - 3 * r ^ 2 + 1) * (r ^ 3 - 3 * r - 1)) := by
        exact div_pos (by nlinarith [sq_nonneg r]) (mul_pos hd1 hd2)
      linarith
    have ht_strictMono : StrictMono (fun n : ℕ => tRat ((n + 3 : ℕ) : ℚ) 1) :=
      strictMono_nat_of_lt_succ ht_lt
    have hcube_strictMono : StrictMono (fun x : ℚ => x ^ 3) := by
      intro x y hxy
      have hpos : 0 < x ^ 2 + x * y + y ^ 2 := by
        by_cases hy : y = 0
        · subst hy; norm_num; exact sq_pos_of_neg hxy
        · nlinarith [sq_nonneg (x + y / 2), sq_pos_of_ne_zero hy]
      have : y ^ 3 - x ^ 3 = (y - x) * (x ^ 2 + x * y + y ^ 2) := by ring
      nlinarith
    have hf_strictAnti : StrictAnti f := fun i j hij => by
      dsimp only [f, aRat]
      have : (tRat ((i + 3 : ℕ) : ℚ) 1) ^ 3 < (tRat ((j + 3 : ℕ) : ℚ) 1) ^ 3 :=
        hcube_strictMono (ht_strictMono hij)
      linarith
    refine Set.infinite_of_injective_forall_mem hf_strictAnti.injective ?_
    intro n
    refine ⟨((n + 3 : ℕ) : ℚ), 1, (hden_neg n).ne, ?_, ?_, rfl⟩
    · exact div_ne_zero (hnum_pos n).ne' (hden_neg n).ne
    · have hlt0 : tRat ((n + 3 : ℕ) : ℚ) 1 < 0 :=
        div_neg_of_pos_of_neg (hnum_pos n) (hden_neg n)
      linarith

theorem conjugate_cube
    (a : ℤ) (hnc : ¬ ∃ c : ℤ, c ^ 3 = a)
    {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
    (w : K) (om : L)
    (hw : w ^ 3 = (a : K))
    (hom : om ^ 2 + om + 1 = 0)
    (hKgen : Algebra.adjoin ℚ ({w} : Set K) = ⊤)
    (hLgen : Algebra.adjoin K ({om} : Set L) = ⊤)
    (q : ℚ) (hq : q ≠ 0) (x : K) (hx : x ≠ 0)
    (he : 1 - w = algebraMap ℚ K q * x ^ 3) :
    ∃ k : K, k ≠ 0 ∧ ∃ l : L, l ≠ 0 ∧
      1 - algebraMap K L w * om = algebraMap K L k * l ^ 3 := by
  have hwQ : w ^ 3 = algebraMap ℚ K (a : ℚ) := by simpa using hw
  let T := buildCubicTowerData (rat_noncube_of_int_noncube hnc) w om hwQ hom hKgen hLgen
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  refine ⟨algebraMap ℚ K q, by simpa using hq, T.σ (algebraMap K L x), by simpa using hx, ?_⟩
  have e := congrArg (fun y : K => T.σ (algebraMap K L y)) he
  rw [map_sub, map_one, map_mul, map_pow, ← IsScalarTower.algebraMap_apply ℚ K L,
      map_sub, map_one, T.σ_w, map_mul, map_pow, T.σ_fixes_q, mul_comm om] at e
  rw [← IsScalarTower.algebraMap_apply ℚ K L]
  exact e

end CubicDescent
