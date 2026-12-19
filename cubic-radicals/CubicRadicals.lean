import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.FLT.Three
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Util.AssertNoSorry
import CubicDescent

namespace CubicRadicals

open Polynomial

/-! ## Integer intervals and coprime squares -/

private def allRange (lo : ℤ) (len : ℕ) (p : ℤ → Bool) : Bool :=
  match len with
  | 0 => true
  | n + 1 => p lo && allRange (lo + 1) n p

private theorem allRange_sound (lo : ℤ) (len : ℕ) (p : ℤ → Bool)
    (h : allRange lo len p = true) (x : ℤ) (hlo : lo ≤ x) (hhi : x < lo + len) :
    p x = true := by
  induction len generalizing lo with
  | zero => omega
  | succ n ih =>
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hx : x = lo
    · exact hx ▸ h.1
    · exact ih (lo + 1) h.2 (by omega) (by push_cast at hhi ⊢; omega)

private theorem ufd_isSquare_of_mul_eq_sq {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {x y z : R}
    (hprod : x * y = z ^ 2) (hz0 : z ≠ 0)
    (hcop : ∀ p : R, Prime p → ¬ (p ∣ x ∧ p ∣ y)) :
    ∃ (u : Rˣ) (a : R), x = (u : R) * a ^ 2 := by
  have haux : ∀ n : ℕ, ∀ (x y z : R), x * y = z ^ 2 → z ≠ 0 →
      (∀ p : R, Prime p → ¬ (p ∣ x ∧ p ∣ y)) →
      (UniqueFactorizationMonoid.factors x).card ≤ n →
      ∃ (u : Rˣ) (a : R), x = (u : R) * a ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y z hprod hz0 hcop hcard
      have hx0 : x ≠ 0 := fun h => hz0 (by simpa [h] using hprod.symm)
      have hy0 : y ≠ 0 := fun h => hz0 (by simpa [h] using hprod.symm)
      by_cases hux : IsUnit x
      · exact ⟨hux.unit, 1, by simp⟩
      · obtain ⟨p, hpirr, hpx⟩ := WfDvdMonoid.exists_irreducible_factor hux hx0
        have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
        have hpy : ¬ (p ∣ y) := fun h => hcop p hp ⟨hpx, h⟩
        have hpz : p ∣ z := hp.dvd_of_dvd_pow (n := 2) (by rw [← hprod]; exact dvd_mul_of_dvd_left hpx y)
        obtain ⟨z1, hz1⟩ := hpz
        have hz10 : z1 ≠ 0 := fun h => hz0 (by rw [hz1, h, mul_zero])
        obtain ⟨x1, hx1⟩ := hpx
        have h1 : x1 * y = p * z1 ^ 2 := by
          apply mul_left_cancel₀ hp.ne_zero
          calc p * (x1 * y) = x * y := by rw [hx1]; ring
            _ = z ^ 2 := hprod
            _ = p * (p * z1 ^ 2) := by rw [hz1]; ring
        have hpx1 : p ∣ x1 :=
          (hp.dvd_or_dvd ⟨z1 ^ 2, h1⟩).resolve_right hpy
        obtain ⟨x2, hx2⟩ := hpx1
        have h2 : x2 * y = z1 ^ 2 := by
          apply mul_left_cancel₀ hp.ne_zero
          calc p * (x2 * y) = x1 * y := by rw [hx2]; ring
            _ = p * z1 ^ 2 := h1
        have hcop2 : ∀ q : R, Prime q → ¬ (q ∣ x2 ∧ q ∣ y) := fun q hq ⟨h1', h2'⟩ =>
          hcop q hq ⟨dvd_trans h1' ⟨p ^ 2, by rw [hx1, hx2]; ring⟩, h2'⟩
        have hx20 : x2 ≠ 0 := fun h => hz10 (by simpa [h] using h2.symm)
        have hcard_lt : (UniqueFactorizationMonoid.factors x2).card <
            (UniqueFactorizationMonoid.factors x).card := by
          have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.factors (p * (p * x2)))
              (UniqueFactorizationMonoid.factors p + UniqueFactorizationMonoid.factors (p * x2)) :=
            UniqueFactorizationMonoid.factors_mul hp.ne_zero (mul_ne_zero hp.ne_zero hx20)
          have hrel2 : Multiset.Rel Associated (UniqueFactorizationMonoid.factors (p * x2))
              (UniqueFactorizationMonoid.factors p + UniqueFactorizationMonoid.factors x2) :=
            UniqueFactorizationMonoid.factors_mul hp.ne_zero hx20
          have hc1 : (UniqueFactorizationMonoid.factors x).card =
              (UniqueFactorizationMonoid.factors p).card +
              (UniqueFactorizationMonoid.factors (p * x2)).card := by
            rw [hx1, hx2, Multiset.card_eq_card_of_rel hrel, Multiset.card_add]
          have hc2 : (UniqueFactorizationMonoid.factors (p * x2)).card =
              (UniqueFactorizationMonoid.factors p).card +
              (UniqueFactorizationMonoid.factors x2).card := by
            rw [Multiset.card_eq_card_of_rel hrel2, Multiset.card_add]
          have hcp : (UniqueFactorizationMonoid.factors p).card = 1 :=
            UniqueFactorizationMonoid.card_factors_of_irreducible hpirr
          omega
        obtain ⟨u, a, ha⟩ := ih (UniqueFactorizationMonoid.factors x2).card
          (lt_of_lt_of_le hcard_lt hcard) x2 y z1 h2 hz10 hcop2 le_rfl
        exact ⟨u, p * a, by rw [hx1, hx2, ha]; ring⟩
  exact haux (UniqueFactorizationMonoid.factors x).card x y z hprod hz0 hcop le_rfl

private theorem int_eq_pm_sq_of_mul_eq_sq {x y z : ℤ}
    (hprod : x * y = z ^ 2) (hcop : IsCoprime x y) (hz : z ≠ 0) :
    ∃ (s : ℤ) (a b : ℤ), (s = 1 ∨ s = -1) ∧ x = s * a ^ 2 ∧ y = s * b ^ 2 := by
  have hcop' : ∀ p : ℤ, Prime p → ¬ (p ∣ x ∧ p ∣ y) := by
    intro p hp ⟨hpx, hpy⟩
    exact hp.not_isUnit (hcop.isUnit_of_dvd' hpx hpy)
  obtain ⟨u1, a, ha⟩ := ufd_isSquare_of_mul_eq_sq hprod hz hcop'
  obtain ⟨u2, b, hb⟩ := ufd_isSquare_of_mul_eq_sq (by rw [mul_comm]; exact hprod) hz
    (fun p hp ⟨h1, h2⟩ => hcop' p hp ⟨h2, h1⟩)
  have hu1 : (u1 : ℤ) = 1 ∨ (u1 : ℤ) = -1 :=
    (Int.units_eq_one_or u1).imp (congrArg Units.val) (congrArg Units.val)
  have hu2 : (u2 : ℤ) = 1 ∨ (u2 : ℤ) = -1 :=
    (Int.units_eq_one_or u2).imp (congrArg Units.val) (congrArg Units.val)
  have hsign : (u1 : ℤ) = (u2 : ℤ) := by
    have hmul_pos : 0 < x * y := by rw [hprod]; exact sq_pos_of_ne_zero hz
    rw [ha, hb] at hmul_pos
    rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2
    · exact h1.trans h2.symm
    · rw [h1, h2] at hmul_pos; nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg b)]
    · rw [h1, h2] at hmul_pos; nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg b)]
    · exact h1.trans h2.symm
  exact ⟨u1, a, b, hu1, ha, by rw [hsign]; exact hb⟩

/-! ## Fundamental Identity & Right-Hand Side `F = 3` -/

private def thueF (X Y : ℤ) : ℤ := X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3
private def thueH (X Y : ℤ) : ℤ := X ^ 2 + X * Y + Y ^ 2
private def thueG (X Y : ℤ) : ℤ := X ^ 3 + 6 * X ^ 2 * Y + 3 * X * Y ^ 2 - Y ^ 3

private theorem fundamental_identity (X Y : ℤ) :
    thueG X Y ^ 2 + 3 * thueF X Y ^ 2 = 4 * thueH X Y ^ 3 := by
  unfold thueF thueH thueG; ring

private theorem three_X_sq_le_four_H (X Y : ℤ) : 3 * X ^ 2 ≤ 4 * thueH X Y := by
  unfold thueH; nlinarith [sq_nonneg (X + 2 * Y)]

private theorem three_Y_sq_le_four_H (X Y : ℤ) : 3 * Y ^ 2 ≤ 4 * thueH X Y := by
  unfold thueH; nlinarith [sq_nonneg (2 * X + Y)]

private theorem thueH_pos_of_ne_zero {X Y : ℤ} (h : X ≠ 0 ∨ Y ≠ 0) : 0 < thueH X Y := by
  unfold thueH
  rcases h with hX | hY
  · nlinarith [sq_nonneg (X + 2 * Y), sq_pos_of_ne_zero hX]
  · nlinarith [sq_nonneg (2 * X + Y), sq_pos_of_ne_zero hY]

private theorem thue_eq_three_solutions (X Y : ℤ) (hF : thueF X Y = 3) :
    (X, Y) ∈ ({(2, -1), (-1, -1), (-1, 2)} : Set (ℤ × ℤ)) := by
  have hGeq : thueG X Y ^ 2 + 27 = 4 * thueH X Y ^ 3 := by
    have hid := fundamental_identity X Y
    rw [hF] at hid; linarith
  have hflt_eq : (9 + thueG X Y) ^ 3 + (9 - thueG X Y) ^ 3 = (6 * thueH X Y) ^ 3 := by
    linear_combination 54 * hGeq
  have hne : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hc; push Not at hc; rcases hc with ⟨rfl, rfl⟩; norm_num [thueF] at hF
  have hHpos : 0 < thueH X Y := thueH_pos_of_ne_zero hne
  have hzero : 9 + thueG X Y = 0 ∨ 9 - thueG X Y = 0 := by
    by_contra hc; push Not at hc
    set u : ℤ := 9 + thueG X Y
    set v : ℤ := 9 - thueG X Y
    set d : ℤ := 6 * thueH X Y
    have hd_pos : 0 < d := by omega
    by_cases hu : 0 < u <;> by_cases hv : 0 < v
    · refine fermatLastTheoremThree u.natAbs v.natAbs d.natAbs (by omega) (by omega) (by omega) ?_
      have h1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu.le
      have h2 : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv.le
      have h3 : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd_pos.le
      exact_mod_cast (by rw [h1, h2, h3]; exact hflt_eq :
        (u.natAbs : ℤ) ^ 3 + (v.natAbs : ℤ) ^ 3 = (d.natAbs : ℤ) ^ 3)
    · have hvn : 0 < -v := by omega
      refine fermatLastTheoremThree d.natAbs (-v).natAbs u.natAbs (by omega) (by omega) (by omega) ?_
      have h1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu.le
      have h2 : ((-v).natAbs : ℤ) = -v := Int.natAbs_of_nonneg hvn.le
      have h3 : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd_pos.le
      exact_mod_cast (by rw [h1, h2, h3]; linear_combination -hflt_eq :
        (d.natAbs : ℤ) ^ 3 + ((-v).natAbs : ℤ) ^ 3 = (u.natAbs : ℤ) ^ 3)
    · have hun : 0 < -u := by omega
      refine fermatLastTheoremThree d.natAbs (-u).natAbs v.natAbs (by omega) (by omega) (by omega) ?_
      have h1 : ((-u).natAbs : ℤ) = -u := Int.natAbs_of_nonneg hun.le
      have h2 : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg (by omega)
      have h3 : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd_pos.le
      exact_mod_cast (by rw [h1, h2, h3]; linear_combination -hflt_eq :
        (d.natAbs : ℤ) ^ 3 + ((-u).natAbs : ℤ) ^ 3 = (v.natAbs : ℤ) ^ 3)
    · have h1 : u ^ 3 < 0 := by nlinarith [sq_pos_of_ne_zero hc.1]
      have h2 : v ^ 3 < 0 := by nlinarith [sq_pos_of_ne_zero hc.2]
      have h3 : 0 < d ^ 3 := by positivity
      linarith
  have hH3 : thueH X Y = 3 := by
    have hG2 : thueG X Y ^ 2 = 81 := by
      rcases hzero with h1 | h2
      · have : thueG X Y = -9 := by omega
        rw [this]; norm_num
      · have : thueG X Y = 9 := by omega
        rw [this]; norm_num
    nlinarith [sq_nonneg (thueH X Y - 3)]
  have hXle : -2 ≤ X ∧ X ≤ 2 := by
    have h1 := three_X_sq_le_four_H X Y; rw [hH3] at h1; constructor <;> nlinarith
  have hYle : -2 ≤ Y ∧ Y ≤ 2 := by
    have h1 := three_Y_sq_le_four_H X Y; rw [hH3] at h1; constructor <;> nlinarith
  have hX1 := hXle.1; have hX2 := hXle.2
  have hY1 := hYle.1; have hY2 := hYle.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  interval_cases X <;> interval_cases Y <;> simp [thueF] at hF ⊢

/-! ## The Cubic Ring `ℤ[μ]` (`μ³ = 6`) -/

@[ext]
private structure ZMu where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq, Repr

namespace ZMu

private instance : Zero ZMu := ⟨⟨0, 0, 0⟩⟩
private instance : One ZMu := ⟨⟨1, 0, 0⟩⟩
private instance : Add ZMu := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg ZMu := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Sub ZMu := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
private instance : Mul ZMu := ⟨fun x y =>
  ⟨x.a * y.a + 6 * (x.b * y.c + x.c * y.b),
   x.a * y.b + x.b * y.a + 6 * x.c * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a⟩⟩
private instance : NatCast ZMu := ⟨fun n => ⟨n, 0, 0⟩⟩
private instance : IntCast ZMu := ⟨fun n => ⟨n, 0, 0⟩⟩

@[simp] private lemma zero_a : (0 : ZMu).a = 0 := rfl
@[simp] private lemma zero_b : (0 : ZMu).b = 0 := rfl
@[simp] private lemma zero_c : (0 : ZMu).c = 0 := rfl
@[simp] private lemma one_a : (1 : ZMu).a = 1 := rfl
@[simp] private lemma one_b : (1 : ZMu).b = 0 := rfl
@[simp] private lemma one_c : (1 : ZMu).c = 0 := rfl
@[simp] private lemma add_a (x y : ZMu) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma add_b (x y : ZMu) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma add_c (x y : ZMu) : (x + y).c = x.c + y.c := rfl
@[simp] private lemma neg_a (x : ZMu) : (-x).a = -x.a := rfl
@[simp] private lemma neg_b (x : ZMu) : (-x).b = -x.b := rfl
@[simp] private lemma neg_c (x : ZMu) : (-x).c = -x.c := rfl
@[simp] private lemma sub_a (x y : ZMu) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma sub_b (x y : ZMu) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma sub_c (x y : ZMu) : (x - y).c = x.c - y.c := rfl
@[simp] private lemma mul_a (x y : ZMu) :
    (x * y).a = x.a * y.a + 6 * (x.b * y.c + x.c * y.b) := rfl
@[simp] private lemma mul_b (x y : ZMu) :
    (x * y).b = x.a * y.b + x.b * y.a + 6 * x.c * y.c := rfl
@[simp] private lemma mul_c (x y : ZMu) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl
@[simp] private lemma ofNat_a (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ZMu).a = OfNat.ofNat n := rfl
@[simp] private lemma ofNat_b (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ZMu).b = 0 := rfl
@[simp] private lemma ofNat_c (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ZMu).c = 0 := rfl
@[simp] private lemma natCast_a (n : ℕ) : (n : ZMu).a = n := rfl
@[simp] private lemma natCast_b (n : ℕ) : (n : ZMu).b = 0 := rfl
@[simp] private lemma natCast_c (n : ℕ) : (n : ZMu).c = 0 := rfl
@[simp] private lemma intCast_a (n : ℤ) : (n : ZMu).a = n := rfl
@[simp] private lemma intCast_b (n : ℤ) : (n : ZMu).b = 0 := rfl
@[simp] private lemma intCast_c (n : ℤ) : (n : ZMu).c = 0 := rfl

private instance : CommRing ZMu where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp <;> ring
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

private def mu : ZMu := ⟨0, 1, 0⟩
private def E : ZMu := ⟨1, -6, 3⟩
private def Einv : ZMu := ⟨109, 60, 33⟩

private lemma E_mul_Einv : E * Einv = 1 := by ext <;> norm_num [E, Einv]
private lemma Einv_mul_E : Einv * E = 1 := by ext <;> norm_num [E, Einv]

private def EUnit : ZMuˣ := ⟨E, Einv, E_mul_Einv, Einv_mul_E⟩

private def norm (x : ZMu) : ℤ :=
  x.a ^ 3 + 6 * x.b ^ 3 + 36 * x.c ^ 3 - 18 * x.a * x.b * x.c

private def cof (x : ZMu) : ZMu :=
  ⟨x.a ^ 2 - 6 * x.b * x.c, 6 * x.c ^ 2 - x.a * x.b, x.b ^ 2 - x.a * x.c⟩

private lemma mul_cof (x : ZMu) : x * cof x = norm x := by
  have h1 : (norm x : ZMu) = ⟨norm x, 0, 0⟩ := rfl
  rw [h1]
  have ha : (x * cof x).a = norm x := by
    simp only [mul_a, cof, norm]; ring
  have hb : (x * cof x).b = 0 := by
    simp only [mul_b, cof]; ring
  have hc : (x * cof x).c = 0 := by
    simp only [mul_c, cof]; ring
  exact ZMu.ext ha hb hc

private lemma norm_one : norm 1 = 1 := by norm_num [norm]
private lemma norm_mul (x y : ZMu) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_a, mul_b, mul_c]; ring
private lemma norm_intCast (n : ℤ) : norm (n : ZMu) = n ^ 3 := by simp [norm]
private lemma norm_E : norm E = 1 := by norm_num [norm, E]

private theorem norm_eq_zero_iff (x : ZMu) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    suffices ∀ n : ℕ, ∀ y : ZMu, y.a.natAbs + y.b.natAbs + y.c.natAbs ≤ n → norm y = 0 → y = 0 from
      this (x.a.natAbs + x.b.natAbs + x.c.natAbs) x le_rfl h
    intro n
    induction n with
    | zero =>
      intro y hy _
      have ha : y.a = 0 := Int.natAbs_eq_zero.mp (by omega)
      have hb : y.b = 0 := Int.natAbs_eq_zero.mp (by omega)
      have hc : y.c = 0 := Int.natAbs_eq_zero.mp (by omega)
      ext <;> simp [ha, hb, hc]
    | succ k ih =>
      intro y hy hn
      have ha2 : 2 ∣ y.a := by
        have : 2 ∣ y.a ^ 3 := by
          refine ⟨-3 * y.b ^ 3 - 18 * y.c ^ 3 + 9 * y.a * y.b * y.c, ?_⟩
          unfold norm at hn; linarith
        exact Int.prime_two.dvd_of_dvd_pow this
      obtain ⟨a1, ha1⟩ := ha2
      have hb2 : 2 ∣ y.b := by
        have h3b : 2 ∣ 3 * y.b ^ 3 := by
          refine ⟨-2 * a1 ^ 3 - 9 * y.c ^ 3 + 9 * a1 * y.b * y.c, ?_⟩
          unfold norm at hn; rw [ha1] at hn; linarith
        exact Int.prime_two.dvd_of_dvd_pow
          ((Int.prime_two.dvd_or_dvd h3b).resolve_left (by decide))
      obtain ⟨b1, hb1⟩ := hb2
      have hc2 : 2 ∣ y.c := by
        have h9c : 2 ∣ 9 * y.c ^ 3 := by
          refine ⟨-a1 ^ 3 - 6 * b1 ^ 3 + 9 * a1 * b1 * y.c, ?_⟩
          unfold norm at hn; rw [ha1, hb1] at hn; linarith
        exact Int.prime_two.dvd_of_dvd_pow
          ((Int.prime_two.dvd_or_dvd h9c).resolve_left (by decide))
      obtain ⟨c1, hc1⟩ := hc2
      have hy1 : norm ⟨a1, b1, c1⟩ = 0 := by
        unfold norm at hn ⊢; rw [ha1, hb1, hc1] at hn; linarith
      have hsum : a1.natAbs + b1.natAbs + c1.natAbs ≤ k := by
        have h1 : y.a.natAbs = 2 * a1.natAbs := by rw [ha1, Int.natAbs_mul]; norm_num
        have h2 : y.b.natAbs = 2 * b1.natAbs := by rw [hb1, Int.natAbs_mul]; norm_num
        have h3 : y.c.natAbs = 2 * c1.natAbs := by rw [hc1, Int.natAbs_mul]; norm_num
        omega
      have hz := ih ⟨a1, b1, c1⟩ hsum hy1
      have ha0 : a1 = 0 := congrArg ZMu.a hz
      have hb0 : b1 = 0 := congrArg ZMu.b hz
      have hc0 : c1 = 0 := congrArg ZMu.c hz
      ext <;> dsimp <;> simp [ha1, hb1, hc1, ha0, hb0, hc0]
  · rintro rfl; simp [norm]

private instance : IsDomain ZMu := by
  have : Nontrivial ZMu := ⟨⟨0, 1, fun h => by have := congrArg ZMu.a h; norm_num at this⟩⟩
  refine { mul_left_cancel_of_ne_zero := ?_, mul_right_cancel_of_ne_zero := ?_ }
  · intro a ha b c hbc
    dsimp only at hbc
    have hsub : a * (b - c) = 0 := by rw [mul_sub, hbc, sub_self]
    have hn : norm a * norm (b - c) = 0 := by
      rw [← norm_mul, hsub, (norm_eq_zero_iff 0).mpr rfl]
    rcases mul_eq_zero.mp hn with h1 | h2
    · exact absurd ((norm_eq_zero_iff a).mp h1) ha
    · exact sub_eq_zero.mp ((norm_eq_zero_iff (b - c)).mp h2)
  · intro a ha b c hbc
    dsimp only at hbc
    have hsub : (b - c) * a = 0 := by rw [sub_mul, hbc, sub_self]
    have hn : norm (b - c) * norm a = 0 := by
      rw [← norm_mul, hsub, (norm_eq_zero_iff 0).mpr rfl]
    rcases mul_eq_zero.mp hn with h1 | h2
    · exact sub_eq_zero.mp ((norm_eq_zero_iff (b - c)).mp h1)
    · exact absurd ((norm_eq_zero_iff a).mp h2) ha

private lemma norm_unit_eq_pm_one (u : ZMuˣ) : norm (u : ZMu) = 1 ∨ norm (u : ZMu) = -1 := by
  have hn : norm (u : ZMu) * norm (↑u⁻¹ : ZMu) = 1 := by
    rw [← norm_mul, Units.mul_inv, norm_one]
  exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hn).imp And.left And.left

/-! ### Standard `ℤ`-basis and quotient cardinality `|ZMu ⧸ (α)| = |norm α|` -/

private def basisVec : Fin 3 → ZMu
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | 2 => ⟨0, 0, 1⟩

private def equivFin3 : ZMu ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun x := ![x.a, x.b, x.c]
  invFun f := ⟨f 0, f 1, f 2⟩
  left_inv x := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' n x := by ext i; fin_cases i <;> simp

private noncomputable def basis : Module.Basis (Fin 3) ℤ ZMu :=
  Module.Basis.ofEquivFun equivFin3

private lemma basis_apply (i : Fin 3) : basis i = basisVec i := by
  fin_cases i <;> ext <;> simp [basis, equivFin3, basisVec, Module.Basis.ofEquivFun]

private theorem basis_det_mul (α : ZMu) :
    basis.det (fun i => α * basis i) = norm α := by
  rw [Module.Basis.det_apply]
  have hM : basis.toMatrix (fun i => α * basis i) =
      !![α.a, 6 * α.c, 6 * α.b;
         α.b, α.a,     6 * α.c;
         α.c, α.b,     α.a] := by
    ext i j
    rw [Module.Basis.toMatrix_apply, basis_apply]
    fin_cases i <;> fin_cases j <;> simp [basis, equivFin3, basisVec, Module.Basis.ofEquivFun]
  rw [hM, Matrix.det_fin_three]
  simp [norm]; ring

private theorem card_quotient_span {α : ZMu} (hα : α ≠ 0) :
    Nat.card (ZMu ⧸ Ideal.span {α}) = (norm α).natAbs := by
  have : Module.Free ℤ ZMu := Module.Free.of_basis basis
  have : Module.Finite ℤ ZMu := Module.Finite.of_basis basis
  let S : Submodule ℤ ZMu := (Ideal.span {α}).restrictScalars ℤ
  let fLin : ZMu →ₗ[ℤ] ZMu :=
    { toFun := fun x => α * x
      map_add' := mul_add α
      map_smul' := fun n x => by simp only [RingHom.id_apply, zsmul_eq_mul]; ring }
  have hrange : LinearMap.range fLin = S := by
    ext y
    simp only [LinearMap.mem_range, fLin, LinearMap.coe_mk, AddHom.coe_mk, S,
               Submodule.restrictScalars_mem, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]
    exact exists_congr fun _ => eq_comm
  let e : ZMu ≃ₗ[ℤ] S :=
    (LinearEquiv.ofInjective fLin (mul_right_injective₀ hα)).trans (LinearEquiv.ofEq _ _ hrange)
  let bS : Module.Basis (Fin 3) ℤ S := basis.map e
  have hdet := Submodule.natAbs_det_basis_change basis S bS
  have hfun : (fun x : S => (x : ZMu)) ∘ bS = fun i => α * basis i := by
    ext i <;> rfl
  rw [hfun, basis_det_mul] at hdet
  exact hdet.symm

private theorem finite_quotient_of_ne_bot {I : Ideal ZMu} (hI : I ≠ ⊥) :
    Finite (ZMu ⧸ I) := by
  obtain ⟨α, hαI, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hle : Ideal.span {α} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hαI
  have : Finite (ZMu ⧸ Ideal.span {α}) := Nat.finite_of_card_ne_zero (by
    rw [card_quotient_span hα0]
    exact Int.natAbs_ne_zero.mpr (mt (norm_eq_zero_iff α).mp hα0))
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)

/-! ### Real root `μ₀ ∈ (1.81712, 1.81713)` of `X³ - 6` and real evaluation -/

private lemma exists_muReal : ∃ μ₀ : ℝ, 1.81712 < μ₀ ∧ μ₀ < 1.81713 ∧ μ₀ ^ 3 = 6 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 - 6) (Set.Icc (1.81712 : ℝ) 1.81713) := by
    fun_prop
  have hlo : (1.81712 : ℝ) ^ 3 - 6 < 0 := by norm_num
  have hhi : (0 : ℝ) < (1.81713 : ℝ) ^ 3 - 6 := by norm_num
  obtain ⟨μ₀, hμ, hval⟩ := intermediate_value_Icc
    (by norm_num : (1.81712 : ℝ) ≤ 1.81713) hcont ⟨hlo.le, hhi.le⟩
  refine ⟨μ₀, ?_, ?_, by linarith⟩
  · rcases eq_or_lt_of_le hμ.1 with rfl | hlt
    · linarith
    · exact hlt
  · rcases eq_or_lt_of_le hμ.2 with rfl | hlt
    · linarith
    · exact hlt

private noncomputable def muReal : ℝ := Classical.choose exists_muReal
private lemma muReal_lo : (1.81712 : ℝ) < muReal := (Classical.choose_spec exists_muReal).1
private lemma muReal_hi : muReal < (1.81713 : ℝ) := (Classical.choose_spec exists_muReal).2.1
private lemma muReal_cube : muReal ^ 3 = 6 := (Classical.choose_spec exists_muReal).2.2
private lemma muReal_pos : 0 < muReal := by linarith [muReal_lo]

private lemma muReal_irrational {a b : ℤ} (h : (a : ℝ) = (b : ℝ) * muReal) : a = 0 ∧ b = 0 := by
  have hcube : a ^ 3 = 6 * b ^ 3 := by
    have : (a : ℝ) ^ 3 = (6 : ℝ) * (b : ℝ) ^ 3 := by rw [h, mul_pow, muReal_cube]; ring
    exact_mod_cast this
  have hn : norm ⟨a, -b, 0⟩ = 0 := by unfold norm; linarith
  have hz := (norm_eq_zero_iff ⟨a, -b, 0⟩).mp hn
  exact ⟨congrArg ZMu.a hz, neg_eq_zero.mp (congrArg ZMu.b hz)⟩

private noncomputable def evalReal : ZMu →+* ℝ where
  toFun x := x.a + x.b * muReal + x.c * muReal ^ 2
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_a, mul_b, mul_c, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination (x.b * y.c + x.c * y.b + x.c * y.c * muReal) * (-muReal_cube)
  map_zero' := by simp
  map_add' x y := by simp only [add_a, add_b, add_c, Int.cast_add]; ring

/-! ### `ZMu` is a Principal Ideal Domain -/

private theorem norm_bound_box {x y z A : ℝ} (hA : 0 < A)
    (hx : |x| ≤ A) (hy : |y| ≤ A) (hz : |z| ≤ A)
    (hstrict : ¬ (|x| = A ∧ |y| = A ∧ |z| = A)) :
    |x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z| < 4 * A ^ 3 := by
  have same_pos : ∀ u v w : ℝ, 0 ≤ u → u ≤ A → 0 ≤ v → v ≤ A → 0 ≤ w → w ≤ A →
      |u ^ 3 + v ^ 3 + w ^ 3 - 3 * u * v * w| < 4 * A ^ 3 := by
    intro u v w hu0 huA hv0 hvA hw0 hwA
    have hnn : 0 ≤ u ^ 3 + v ^ 3 + w ^ 3 - 3 * u * v * w := by
      have hid : 2 * (u ^ 3 + v ^ 3 + w ^ 3 - 3 * u * v * w) =
          (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by ring
      nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
    rw [abs_of_nonneg hnn]
    have hu3 : u ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hu0 huA 3
    have hv3 : v ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hv0 hvA 3
    have hw3 : w ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hw0 hwA 3
    have huvw : 0 ≤ u * v * w := mul_nonneg (mul_nonneg hu0 hv0) hw0
    linarith [pow_pos hA 3]
  have mixed : ∀ u v w : ℝ, 0 ≤ u → u ≤ A → 0 ≤ v → v ≤ A → 0 ≤ w → w ≤ A →
      ¬ (u = A ∧ v = A ∧ w = A) →
      |u ^ 3 + v ^ 3 - w ^ 3 + 3 * u * v * w| < 4 * A ^ 3 := by
    intro u v w hu0 huA hv0 hvA hw0 hwA hne
    have hlow : -(4 * A ^ 3) < u ^ 3 + v ^ 3 - w ^ 3 + 3 * u * v * w := by
      have hw3 : w ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hw0 hwA 3
      have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
      have hv3 : 0 ≤ v ^ 3 := pow_nonneg hv0 3
      have huvw : 0 ≤ u * v * w := mul_nonneg (mul_nonneg hu0 hv0) hw0
      linarith [pow_pos hA 3]
    have hup : u ^ 3 + v ^ 3 - w ^ 3 + 3 * u * v * w < 4 * A ^ 3 := by
      have h1 : u ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hu0 huA 3
      have h2 : v ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ hv0 hvA 3
      have h3 : u * v ≤ A ^ 2 := by nlinarith
      have h5 : 4 * A ^ 3 - (2 * A ^ 3 - w ^ 3 + 3 * A ^ 2 * w) = (A - w) ^ 2 * (w + 2 * A) := by
        ring
      by_cases hweq : w = A
      · by_cases hueq : u = A
        · have hvlt : v < A := lt_of_le_of_ne hvA fun hveq => hne ⟨hueq, hveq, hweq⟩
          rw [hweq, hueq]; nlinarith [pow_lt_pow_left₀ hvlt hv0 (by norm_num : 3 ≠ 0)]
        · have hult : u < A := lt_of_le_of_ne huA hueq
          rw [hweq]; nlinarith [pow_lt_pow_left₀ hult hu0 (by norm_num : 3 ≠ 0)]
      · have hwlt : w < A := lt_of_le_of_ne hwA hweq
        have : 0 < (A - w) ^ 2 * (w + 2 * A) :=
          mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
        nlinarith
    exact abs_lt.mpr ⟨hlow, hup⟩
  rcases abs_le.mp hx with ⟨hx1, hx2⟩
  rcases abs_le.mp hy with ⟨hy1, hy2⟩
  rcases abs_le.mp hz with ⟨hz1, hz2⟩
  by_cases hxp : 0 ≤ x <;> by_cases hyp : 0 ≤ y <;> by_cases hzp : 0 ≤ z
  · exact same_pos x y z hxp hx2 hyp hy2 hzp hz2
  · convert mixed x y (-z) hxp hx2 hyp hy2 (by linarith) (by linarith) (fun ⟨a, b, c⟩ =>
      hstrict ⟨by rw [a, abs_of_nonneg hA.le], by rw [b, abs_of_nonneg hA.le],
               by rw [show z = -A by linarith, abs_neg, abs_of_nonneg hA.le]⟩) using 2; ring
  · convert mixed x z (-y) hxp hx2 hzp hz2 (by linarith) (by linarith) (fun ⟨a, c, b⟩ =>
      hstrict ⟨by rw [a, abs_of_nonneg hA.le],
               by rw [show y = -A by linarith, abs_neg, abs_of_nonneg hA.le],
               by rw [c, abs_of_nonneg hA.le]⟩) using 2; ring
  · have h := mixed (-y) (-z) x (by linarith) (by linarith) (by linarith) (by linarith) hxp hx2
      fun ⟨b, c, a⟩ =>
        hstrict ⟨by rw [a, abs_of_nonneg hA.le],
                 by rw [show y = -A by linarith, abs_neg, abs_of_nonneg hA.le],
                 by rw [show z = -A by linarith, abs_neg, abs_of_nonneg hA.le]⟩
    rw [show x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      -((-y) ^ 3 + (-z) ^ 3 - x ^ 3 + 3 * (-y) * (-z) * x) by ring, abs_neg]; exact h
  · convert mixed y z (-x) hyp hy2 hzp hz2 (by linarith) (by linarith) (fun ⟨b, c, a⟩ =>
      hstrict ⟨by rw [show x = -A by linarith, abs_neg, abs_of_nonneg hA.le],
               by rw [b, abs_of_nonneg hA.le], by rw [c, abs_of_nonneg hA.le]⟩) using 2; ring
  · have h := mixed (-x) (-z) y (by linarith) (by linarith) (by linarith) (by linarith) hyp hy2
      fun ⟨a, c, b⟩ =>
        hstrict ⟨by rw [show x = -A by linarith, abs_neg, abs_of_nonneg hA.le],
                 by rw [b, abs_of_nonneg hA.le],
                 by rw [show z = -A by linarith, abs_neg, abs_of_nonneg hA.le]⟩
    rw [show x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      -((-x) ^ 3 + (-z) ^ 3 - y ^ 3 + 3 * (-x) * (-z) * y) by ring, abs_neg]; exact h
  · have h := mixed (-x) (-y) z (by linarith) (by linarith) (by linarith) (by linarith) hzp hz2
      fun ⟨a, b, c⟩ =>
        hstrict ⟨by rw [show x = -A by linarith, abs_neg, abs_of_nonneg hA.le],
                 by rw [show y = -A by linarith, abs_neg, abs_of_nonneg hA.le],
                 by rw [c, abs_of_nonneg hA.le]⟩
    rw [show x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      -((-x) ^ 3 + (-y) ^ 3 - z ^ 3 + 3 * (-x) * (-y) * z) by ring, abs_neg]; exact h
  · have h := same_pos (-x) (-y) (-z) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    rw [show x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z =
      -((-x) ^ 3 + (-y) ^ 3 + (-z) ^ 3 - 3 * (-x) * (-y) * (-z)) by ring, abs_neg]; exact h

private theorem exists_small_elem_in_ideal {I : Ideal ZMu} (hI : I ≠ ⊥) :
    ∃ α ∈ I, α ≠ 0 ∧ (norm α).natAbs < 24 * Nat.card (ZMu ⧸ I) := by
  have : Finite (ZMu ⧸ I) := finite_quotient_of_ne_bot hI
  let : Fintype (ZMu ⧸ I) := Fintype.ofFinite (ZMu ⧸ I)
  set m : ℕ := Nat.card (ZMu ⧸ I) with hm_def
  have hm_pos : 0 < m := Nat.card_pos
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  set A : ℝ := ((6 : ℝ) * m) ^ ((1 : ℝ) / 3) with hA_def
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hA_cube : A ^ 3 = 6 * m := by
    rw [hA_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  let na : ℕ := Nat.floor A
  let nb : ℕ := Nat.floor (A / muReal)
  let nc : ℕ := Nat.floor (A / muReal ^ 2)
  have hcard_lt : Fintype.card (ZMu ⧸ I) <
      Fintype.card (Fin (na + 1) × Fin (nb + 1) × Fin (nc + 1)) := by
    have h1 : A < ((na + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one A
    have h2 : A / muReal < ((nb + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    have h3 : A / muReal ^ 2 < ((nc + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    have hprod : (m : ℝ) < ((na + 1 : ℕ) : ℝ) * ((nb + 1 : ℕ) : ℝ) * ((nc + 1 : ℕ) : ℝ) := by
      have hdiv : A * (A / muReal) * (A / muReal ^ 2) = (m : ℝ) := by
        field_simp [muReal_pos.ne']; nlinarith [hA_cube, muReal_cube]
      have h1' : 0 ≤ A := hA_pos.le
      have h2' : 0 ≤ A / muReal := div_nonneg hA_pos.le muReal_pos.le
      have h3' : 0 ≤ A / muReal ^ 2 := div_nonneg hA_pos.le (sq_nonneg _)
      calc (m : ℝ) = A * (A / muReal) * (A / muReal ^ 2) := hdiv.symm
        _ < ((na + 1 : ℕ) : ℝ) * ((nb + 1 : ℕ) : ℝ) * ((nc + 1 : ℕ) : ℝ) := by gcongr
    have hnat : m < (na + 1) * ((nb + 1) * (nc + 1)) := by
      have : (m : ℝ) < (((na + 1) * ((nb + 1) * (nc + 1)) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul]; linarith [hprod]
      exact_mod_cast this
    simpa [hm_def, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] using hnat
  let f : Fin (na + 1) × Fin (nb + 1) × Fin (nc + 1) → ZMu ⧸ I :=
    fun ⟨i, j, k⟩ => Ideal.Quotient.mk I ⟨i.val, j.val, k.val⟩
  obtain ⟨⟨i1, j1, k1⟩, ⟨i2, j2, k2⟩, hne, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  let α : ZMu := ⟨(i1.val : ℤ) - i2.val, (j1.val : ℤ) - j2.val, (k1.val : ℤ) - k2.val⟩
  have hαI : α ∈ I := by
    have hsub : Ideal.Quotient.mk I α = 0 := by
      change Ideal.Quotient.mk I (⟨i1.val, j1.val, k1.val⟩ - ⟨i2.val, j2.val, k2.val⟩) = 0
      rw [map_sub, sub_eq_zero]; exact hfeq
    exact Ideal.Quotient.eq_zero_iff_mem.mp hsub
  have hα0 : α ≠ 0 := by
    intro h0; apply hne
    have ha : i1.val = i2.val := by have := congrArg ZMu.a h0; dsimp [α] at this; omega
    have hb : j1.val = j2.val := by have := congrArg ZMu.b h0; dsimp [α] at this; omega
    have hc : k1.val = k2.val := by have := congrArg ZMu.c h0; dsimp [α] at this; omega
    ext <;> simp [ha, hb, hc]
  have hba : |(α.a : ℝ)| ≤ A := by
    have h1 : (i1.val : ℝ) ≤ A :=
      le_trans (by exact_mod_cast Nat.le_of_lt_succ i1.isLt) (Nat.floor_le hA_pos.le)
    have h2 : (i2.val : ℝ) ≤ A :=
      le_trans (by exact_mod_cast Nat.le_of_lt_succ i2.isLt) (Nat.floor_le hA_pos.le)
    dsimp [α]; push_cast
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i1.val],
                      by linarith [Nat.cast_nonneg (α := ℝ) i2.val]⟩
  have hbb : |(α.b : ℝ) * muReal| ≤ A := by
    have h1 : (j1.val : ℝ) * muReal ≤ A := (le_div_iff₀ muReal_pos).mp
      (le_trans (by exact_mod_cast Nat.le_of_lt_succ j1.isLt)
        (Nat.floor_le (div_nonneg hA_pos.le muReal_pos.le)))
    have h2 : (j2.val : ℝ) * muReal ≤ A := (le_div_iff₀ muReal_pos).mp
      (le_trans (by exact_mod_cast Nat.le_of_lt_succ j2.isLt)
        (Nat.floor_le (div_nonneg hA_pos.le muReal_pos.le)))
    have h10 : (0 : ℝ) ≤ j1.val * muReal := mul_nonneg (by positivity) muReal_pos.le
    have h20 : (0 : ℝ) ≤ j2.val * muReal := mul_nonneg (by positivity) muReal_pos.le
    dsimp [α]; push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbc : |(α.c : ℝ) * muReal ^ 2| ≤ A := by
    have h1 : (k1.val : ℝ) * muReal ^ 2 ≤ A := (le_div_iff₀ (sq_pos_of_pos muReal_pos)).mp
      (le_trans (by exact_mod_cast Nat.le_of_lt_succ k1.isLt)
        (Nat.floor_le (div_nonneg hA_pos.le (sq_nonneg _))))
    have h2 : (k2.val : ℝ) * muReal ^ 2 ≤ A := (le_div_iff₀ (sq_pos_of_pos muReal_pos)).mp
      (le_trans (by exact_mod_cast Nat.le_of_lt_succ k2.isLt)
        (Nat.floor_le (div_nonneg hA_pos.le (sq_nonneg _))))
    have h10 : (0 : ℝ) ≤ k1.val * muReal ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have h20 : (0 : ℝ) ≤ k2.val * muReal ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    dsimp [α]; push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hstrict : ¬ (|(α.a : ℝ)| = A ∧ |(α.b : ℝ) * muReal| = A ∧ |(α.c : ℝ) * muReal ^ 2| = A) := by
    rintro ⟨ha, hb, _⟩
    have hpm : (α.a : ℝ) = (α.b : ℝ) * muReal ∨ (α.a : ℝ) = (-α.b : ℤ) * muReal := by
      rcases abs_eq_abs.mp (ha.trans hb.symm) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by push_cast; linarith)
    have ha0 : α.a = 0 := by
      rcases hpm with h1 | h2
      · exact (muReal_irrational h1).1
      · exact (muReal_irrational h2).1
    rw [ha0, Int.cast_zero, abs_zero] at ha; linarith
  have hnR : |(norm α : ℝ)| < 24 * (m : ℝ) := by
    have h := norm_bound_box hA_pos hba hbb hbc hstrict
    have heq : (α.a : ℝ) ^ 3 + ((α.b : ℝ) * muReal) ^ 3 + ((α.c : ℝ) * muReal ^ 2) ^ 3 -
        3 * (α.a : ℝ) * ((α.b : ℝ) * muReal) * ((α.c : ℝ) * muReal ^ 2) = (norm α : ℝ) := by
      unfold norm; push_cast
      linear_combination ((α.b : ℝ) ^ 3 + 6 * (α.c : ℝ) ^ 3 + (α.c : ℝ) ^ 3 * muReal ^ 3 -
        3 * (α.a : ℝ) * (α.b : ℝ) * (α.c : ℝ)) * muReal_cube
    rw [heq] at h; linarith [hA_cube]
  have hnat_lt : (norm α).natAbs < 24 * m := by
    have : (((norm α).natAbs : ℕ) : ℝ) < ((24 * m : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; exact hnR
    exact_mod_cast this
  exact ⟨α, hαI, hα0, hnat_lt⟩

private lemma irred_of_deg_le_three_no_root {F : Type*} [Field F] (g : F[X])
    (hmon : g.Monic) (hd1 : 2 ≤ g.natDegree) (hd2 : g.natDegree ≤ 3)
    (hroot : ∀ x : F, g.eval x ≠ 0) : Irreducible g := by
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have ha0 : a ≠ 0 := fun h => hmon.ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hmon.ne_zero (by rw [hab, h, mul_zero])
    have hdeg : a.natDegree + b.natDegree = g.natDegree := by
      rw [hab, Polynomial.natDegree_mul ha0 hb0]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha] at hab ⊢
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => ha0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero])))
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb] at hab ⊢
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => hb0 (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero])))
      · exfalso
        have hone : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases hone with h1 | h1
        · obtain ⟨c, hc⟩ := Polynomial.exists_root_of_degree_eq_one (by
            rw [Polynomial.degree_eq_natDegree ha0, h1]; rfl)
          exact hroot c (by rw [hab, Polynomial.eval_mul, hc, zero_mul])
        · obtain ⟨c, hc⟩ := Polynomial.exists_root_of_degree_eq_one (by
            rw [Polynomial.degree_eq_natDegree hb0, h1]; rfl)
          exact hroot c (by rw [hab, Polynomial.eval_mul, hc, mul_zero])

private theorem isMaximal_span_of_surj_field {F : Type*} [Field F] [Fintype F]
    (φ : ZMu →+* F) (hsurj : Function.Surjective φ)
    (p : ZMu) (hp_mem : φ p = 0)
    (hp_norm : (norm p).natAbs = Fintype.card F) :
    (Ideal.span {p}).IsMaximal := by
  have hle : Ideal.span {p} ≤ RingHom.ker φ := (Ideal.span_singleton_le_iff_mem _).mpr hp_mem
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0] at hp_norm; simp [norm] at hp_norm
    exact Fintype.card_ne_zero hp_norm.symm
  have hcard_p : Nat.card (ZMu ⧸ Ideal.span {p}) = Fintype.card F := by
    rw [card_quotient_span hp0, hp_norm]
  have hcard_ker : Nat.card (ZMu ⧸ RingHom.ker φ) = Fintype.card F := by
    rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv,
        Nat.card_eq_fintype_card]
  have : Finite (ZMu ⧸ Ideal.span {p}) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_p]; exact Fintype.card_ne_zero)
  have : Finite (ZMu ⧸ RingHom.ker φ) :=
    Finite.of_equiv F (RingHom.quotientKerEquivOfSurjective hsurj).toEquiv.symm
  let : Fintype (ZMu ⧸ Ideal.span {p}) := Fintype.ofFinite _
  let : Fintype (ZMu ⧸ RingHom.ker φ) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (ZMu ⧸ Ideal.span {p}) = Fintype.card (ZMu ⧸ RingHom.ker φ) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_p, hcard_ker]
  have hinj : Function.Injective (Ideal.Quotient.factor hle) :=
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨Ideal.Quotient.factor_surjective hle, hcard_eq⟩).1
  have heq : Ideal.span {p} = RingHom.ker φ := by
    apply le_antisymm hle; intro x hx
    have h0 : Ideal.Quotient.factor hle (Ideal.Quotient.mk (Ideal.span {p}) x) =
        Ideal.Quotient.factor hle 0 := by
      rw [map_zero, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj h0)
  rw [heq]; exact RingHom.ker_isMaximal_of_surjective φ hsurj

private theorem isMaximal_deg1 (q : ℕ) [hq : Fact q.Prime] (r : ZMod q)
    (hr : r ^ 3 = 6) (p : ZMu) (hp_norm : (norm p).natAbs = q)
    (hp_eval : (p.a : ZMod q) + (p.b : ZMod q) * r + (p.c : ZMod q) * r ^ 2 = 0) :
    (Ideal.span {p}).IsMaximal := by
  let φ : ZMu →+* ZMod q :=
    { toFun := fun x => (x.a : ZMod q) + (x.b : ZMod q) * r + (x.c : ZMod q) * r ^ 2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [mul_a, mul_b, mul_c, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        linear_combination ((x.b : ZMod q) * y.c + (x.c : ZMod q) * y.b +
          (x.c : ZMod q) * y.c * r) * (-hr)
      map_zero' := by simp
      map_add' := fun x y => by simp only [add_a, add_b, add_c, Int.cast_add]; ring }
  exact isMaximal_span_of_surj_field φ
    (fun z => ⟨⟨z.val, 0, 0⟩, by simp [φ]⟩)
    p hp_eval (by rw [hp_norm, ZMod.card])

private theorem isMaximal_deg2 (q : ℕ) [hq : Fact q.Prime] (r : ZMod q)
    (hr : r ^ 3 = 6)
    (hno : ∀ x : ZMod q, x ^ 2 + r * x + r ^ 2 ≠ 0)
    (p : ZMu) (hp_norm : (norm p).natAbs = q ^ 2)
    (h0 : (p.a : ZMod q) - (p.c : ZMod q) * r ^ 2 = 0)
    (h1 : (p.b : ZMod q) - (p.c : ZMod q) * r = 0) :
    (Ideal.span {p}).IsMaximal := by
  let g : (ZMod q)[X] := X ^ 2 + C r * X + C (r ^ 2)
  have hmon : g.Monic := by
    have hg : g = X ^ 2 + (C r * X + C (r ^ 2)) := by dsimp [g]; ring
    rw [hg]
    refine Polynomial.monic_X_pow_add ?_
    have hdeg1 : (C r * X).degree ≤ (1 : WithBot ℕ) :=
      le_trans (Polynomial.degree_mul_le _ _) (by
        calc (C r).degree + X.degree ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
          _ = 1 := by norm_num)
    calc (C r * X + C (r ^ 2)).degree
        ≤ max (C r * X).degree (C (r ^ 2)).degree := Polynomial.degree_add_le _ _
      _ ≤ 1 := max_le hdeg1 (le_trans Polynomial.degree_C_le (by decide))
      _ < (2 : WithBot ℕ) := by decide
  have hdeg : g.natDegree = 2 := by
    have hg : g = X ^ 2 + (C r * X + C (r ^ 2)) := by dsimp [g]; ring
    rw [hg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · calc (C r * X + C (r ^ 2)).natDegree
          ≤ max (C r * X).natDegree (C (r ^ 2)).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ 1 := max_le (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp)
        _ < (X ^ 2 : (ZMod q)[X]).natDegree := by simp
  have hirr : Irreducible g := irred_of_deg_le_three_no_root g hmon (by omega) (by omega)
    (fun x => by simpa [g] using hno x)
  have : Fact (Irreducible g) := ⟨hirr⟩
  let α : AdjoinRoot g := AdjoinRoot.root g
  have hα2 : α ^ 2 + AdjoinRoot.of g r * α + AdjoinRoot.of g r ^ 2 = 0 := by
    have := AdjoinRoot.eval₂_root g
    simpa [g, α, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
           Polynomial.eval₂_X, Polynomial.eval₂_C] using this
  have hα3 : α ^ 3 = 6 := by
    have hof6 : AdjoinRoot.of g r ^ 3 = 6 := by rw [← map_pow, hr, map_ofNat]
    linear_combination (α - AdjoinRoot.of g r) * hα2 + hof6
  let φ : ZMu →+* AdjoinRoot g :=
    { toFun := fun x => (x.a : AdjoinRoot g) + (x.b : AdjoinRoot g) * α +
        (x.c : AdjoinRoot g) * α ^ 2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [mul_a, mul_b, mul_c, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        linear_combination ((x.b : AdjoinRoot g) * y.c + (x.c : AdjoinRoot g) * y.b +
          (x.c : AdjoinRoot g) * y.c * α) * (-hα3)
      map_zero' := by simp
      map_add' := fun x y => by simp only [add_a, add_b, add_c, Int.cast_add]; ring }
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
    induction f using Polynomial.induction_on' with
    | add f1 f2 ih1 ih2 =>
      obtain ⟨x1, hx1⟩ := ih1; obtain ⟨x2, hx2⟩ := ih2
      exact ⟨x1 + x2, by rw [map_add, map_add, hx1, hx2]⟩
    | monomial n s =>
      have hpow : ∀ k : ℕ, ∃ u : ZMu, φ u = α ^ k := fun k => ⟨mu ^ k, by
        rw [map_pow]; simp [φ, mu]⟩
      obtain ⟨u, hu⟩ := hpow n
      exact ⟨⟨s.val, 0, 0⟩ * u, by
        rw [map_mul, hu, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        congr 1
        simp only [φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_natCast,
                   Int.cast_zero, zero_mul, add_zero]
        rw [← map_natCast (AdjoinRoot.of g), ZMod.natCast_zmod_val]⟩
  have hp_mem : φ p = 0 := by
    have h0' : (p.a : AdjoinRoot g) - (p.c : AdjoinRoot g) * AdjoinRoot.of g r ^ 2 = 0 := by
      have : AdjoinRoot.of g ((p.a : ZMod q) - (p.c : ZMod q) * r ^ 2) = 0 := by
        rw [h0, map_zero]
      simpa using this
    have h1' : (p.b : AdjoinRoot g) - (p.c : AdjoinRoot g) * AdjoinRoot.of g r = 0 := by
      have : AdjoinRoot.of g ((p.b : ZMod q) - (p.c : ZMod q) * r) = 0 := by
        rw [h1, map_zero]
      simpa using this
    change (p.a : AdjoinRoot g) + (p.b : AdjoinRoot g) * α + (p.c : AdjoinRoot g) * α ^ 2 = 0
    linear_combination h0' + h1' * α + (p.c : AdjoinRoot g) * hα2
  let pb := AdjoinRoot.powerBasis hmon.ne_zero
  have : Module.Finite (ZMod q) (AdjoinRoot g) := pb.finite
  have hfin : Module.finrank (ZMod q) (AdjoinRoot g) = 2 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have hcardN : Nat.card (AdjoinRoot g) = q ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod q) (V := AdjoinRoot g),
        Nat.card_eq_fintype_card, ZMod.card, hfin]
  have : Finite (AdjoinRoot g) := Nat.finite_of_card_ne_zero (by rw [hcardN]; exact pow_ne_zero 2 hq.out.ne_zero)
  let : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot g) = q ^ 2 := by rw [← Nat.card_eq_fintype_card, hcardN]
  exact isMaximal_span_of_surj_field φ hsurj p hp_mem (by rw [hp_norm, hcard])

private theorem isMaximal_deg3 (q : ℕ) [hq : Fact q.Prime]
    (hno : ∀ x : ZMod q, x ^ 3 - 6 ≠ 0) :
    (Ideal.span {(q : ZMu)}).IsMaximal := by
  let g : (ZMod q)[X] := X ^ 3 - C (6 : ZMod q)
  have hmon : g.Monic := by
    dsimp [g]; rw [sub_eq_add_neg, ← map_neg]
    exact Polynomial.monic_X_pow_add (lt_of_le_of_lt Polynomial.degree_C_le (by decide))
  have hdeg : g.natDegree = 3 := by
    have hg : g = X ^ 3 + C (-(6 : ZMod q)) := by simp [g, sub_eq_add_neg]
    rw [hg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · calc (C (-(6 : ZMod q))).natDegree = 0 := Polynomial.natDegree_C _
        _ < (X ^ 3 : (ZMod q)[X]).natDegree := by simp
  have hirr : Irreducible g := irred_of_deg_le_three_no_root g hmon (by omega) (by omega)
    (fun x => by simpa [g] using hno x)
  have : Fact (Irreducible g) := ⟨hirr⟩
  let α : AdjoinRoot g := AdjoinRoot.root g
  have hα3 : α ^ 3 = 6 := by
    have h0 := AdjoinRoot.eval₂_root g
    have h0' : α ^ 3 - AdjoinRoot.of g 6 = 0 := by
      simpa [g, α, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] using h0
    have h6 : AdjoinRoot.of g (6 : ZMod q) = (6 : AdjoinRoot g) := map_ofNat (AdjoinRoot.of g) 6
    rw [h6] at h0'
    exact sub_eq_zero.mp h0'
  let φ : ZMu →+* AdjoinRoot g :=
    { toFun := fun x => (x.a : AdjoinRoot g) + (x.b : AdjoinRoot g) * α +
        (x.c : AdjoinRoot g) * α ^ 2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [mul_a, mul_b, mul_c, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        linear_combination ((x.b : AdjoinRoot g) * y.c + (x.c : AdjoinRoot g) * y.b +
          (x.c : AdjoinRoot g) * y.c * α) * (-hα3)
      map_zero' := by simp
      map_add' := fun x y => by simp only [add_a, add_b, add_c, Int.cast_add]; ring }
  have hsurj : Function.Surjective φ := by
    intro z
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective z
    induction f using Polynomial.induction_on' with
    | add f1 f2 ih1 ih2 =>
      obtain ⟨x1, hx1⟩ := ih1; obtain ⟨x2, hx2⟩ := ih2
      exact ⟨x1 + x2, by rw [map_add, map_add, hx1, hx2]⟩
    | monomial n s =>
      have hpow : ∀ k : ℕ, ∃ u : ZMu, φ u = α ^ k := fun k => ⟨mu ^ k, by
        rw [map_pow]; simp [φ, mu]⟩
      obtain ⟨u, hu⟩ := hpow n
      exact ⟨⟨s.val, 0, 0⟩ * u, by
        rw [map_mul, hu, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
            AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        congr 1
        simp only [φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_natCast,
                   Int.cast_zero, zero_mul, add_zero]
        rw [← map_natCast (AdjoinRoot.of g), ZMod.natCast_zmod_val]⟩
  have hp_mem : φ (q : ZMu) = 0 := by
    simp only [φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, natCast_a, natCast_b, natCast_c,
               Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
    rw [← map_natCast (AdjoinRoot.of g), ZMod.natCast_self, map_zero]
  let pb := AdjoinRoot.powerBasis hmon.ne_zero
  have : Module.Finite (ZMod q) (AdjoinRoot g) := pb.finite
  have hfin : Module.finrank (ZMod q) (AdjoinRoot g) = 3 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  have hcardN : Nat.card (AdjoinRoot g) = q ^ 3 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod q) (V := AdjoinRoot g),
        Nat.card_eq_fintype_card, ZMod.card, hfin]
  have : Finite (AdjoinRoot g) := Nat.finite_of_card_ne_zero (by rw [hcardN]; exact pow_ne_zero 3 hq.out.ne_zero)
  let : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot g) = q ^ 3 := by rw [← Nat.card_eq_fintype_card, hcardN]
  have hp_norm : (norm (q : ZMu)).natAbs = q ^ 3 := by
    have : norm (q : ZMu) = (q : ℤ) ^ 3 := by simp [norm]
    rw [this]; exact_mod_cast Int.natAbs_natCast (q ^ 3)
  exact isMaximal_span_of_surj_field φ hsurj (q : ZMu) hp_mem (by rw [hp_norm, hcard])

private def pi2 : ZMu := ⟨2, -1, 0⟩

private theorem pi2_isMaximal : (Ideal.span {pi2}).IsMaximal := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact isMaximal_deg1 2 0 (by decide +revert) pi2 (by decide) (by decide +revert)

private theorem pi2_prime : Prime pi2 := by
  have hm : (Ideal.span {pi2}).IsMaximal := pi2_isMaximal
  exact (Ideal.span_singleton_prime (by intro h; have := congrArg ZMu.a h; norm_num [pi2] at this)).mp
    hm.isPrime

private theorem two_eq_pi2_cube_mul_Einv : (2 : ZMu) = pi2 ^ 3 * Einv := by
  decide

private theorem prime_factorization_lt_24 (q : ℕ) (hq : q.Prime) (hlt : q < 24) :
    ∃ (u : ZMu) (ps : List ZMu),
      IsUnit u ∧ (q : ZMu) = u * ps.prod ∧
      ∀ p ∈ ps, (Ideal.span {p}).IsMaximal ∧ 1 < (norm p).natAbs := by
  have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
    have : ∀ n : ℕ, n < 24 → n.Prime →
        n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23 := by decide
    exact this q hlt hq
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Einv, [pi2, pi2, pi2], ⟨EUnit⁻¹, rfl⟩, by decide, ?_⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨pi2_isMaximal, by decide⟩
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let p3 : ZMu := ⟨3, 2, 1⟩
    have hm3 : (Ideal.span {p3}).IsMaximal :=
      isMaximal_deg1 3 0 (by decide +revert) p3 (by decide) (by decide +revert)
    refine ⟨E, [p3, p3, p3], ⟨EUnit, rfl⟩, by decide, ?_⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨hm3, by decide⟩
  · have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let p5 : ZMu := ⟨-1, 1, 0⟩
    let e5 : ZMu := ⟨1, 1, 1⟩
    refine ⟨1, [p5, e5], isUnit_one, by decide, ?_⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨isMaximal_deg1 5 1 (by decide +revert) p5 (by decide) (by decide +revert), by decide⟩
    · exact ⟨isMaximal_deg2 5 1 (by decide +revert) (by decide +revert) e5 (by decide) (by decide +revert) (by decide +revert), by decide⟩
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    let p7a : ZMu := ⟨-5, 1, 1⟩
    let p7b : ZMu := ⟨7, -2, -1⟩
    let p7c : ZMu := ⟨1, 1, 0⟩
    refine ⟨Einv, [p7a, p7b, p7c], ⟨EUnit⁻¹, rfl⟩, by decide, ?_⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨isMaximal_deg1 7 3 (by decide +revert) p7a (by decide) (by decide +revert), by decide⟩
    · exact ⟨isMaximal_deg1 7 5 (by decide +revert) p7b (by decide) (by decide +revert), by decide⟩
    · exact ⟨isMaximal_deg1 7 6 (by decide +revert) p7c (by decide) (by decide +revert), by decide⟩
  · have : Fact (Nat.Prime 11) := ⟨by decide⟩
    let p11 : ZMu := ⟨-1, -1, 1⟩
    let e11 : ZMu := ⟨7, 5, 2⟩
    refine ⟨1, [p11, e11], isUnit_one, by decide, ?_⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨isMaximal_deg1 11 8 (by decide +revert) p11 (by decide) (by decide +revert), by decide⟩
    · exact ⟨isMaximal_deg2 11 8 (by decide +revert) (by decide +revert) e11 (by decide) (by decide +revert) (by decide +revert), by decide⟩
  · have : Fact (Nat.Prime 13) := ⟨by decide⟩
    refine ⟨1, [(13 : ZMu)], isUnit_one, by simp, ?_⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨isMaximal_deg3 13 (by decide +revert), by decide⟩
  · have : Fact (Nat.Prime 17) := ⟨by decide⟩
    let p17 : ZMu := ⟨-1, -3, 2⟩
    let e17 : ZMu := ⟨37, 21, 11⟩
    refine ⟨1, [p17, e17], isUnit_one, by decide, ?_⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨isMaximal_deg1 17 5 (by decide +revert) p17 (by decide) (by decide +revert), by decide⟩
    · exact ⟨isMaximal_deg2 17 5 (by decide +revert) (by decide +revert) e17 (by decide) (by decide +revert) (by decide +revert), by decide⟩
  · have : Fact (Nat.Prime 19) := ⟨by decide⟩
    refine ⟨1, [(19 : ZMu)], isUnit_one, by simp, ?_⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp
    exact ⟨isMaximal_deg3 19 (by decide +revert), by decide⟩
  · have : Fact (Nat.Prime 23) := ⟨by decide⟩
    let p23 : ZMu := ⟨5, 1, -2⟩
    let e23 : ZMu := ⟨37, 19, 11⟩
    refine ⟨1, [p23, e23], isUnit_one, by decide, ?_⟩
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨isMaximal_deg1 23 8 (by decide +revert) p23 (by decide) (by decide +revert), by decide⟩
    · exact ⟨isMaximal_deg2 23 8 (by decide +revert) (by decide +revert) e23 (by decide) (by decide +revert) (by decide +revert), by decide⟩

private theorem isPrincipalIdealRing : IsPrincipalIdealRing ZMu := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]; exact ⟨⟨0, by simp⟩⟩
  · let P : ℕ → Prop := fun n => ∃ α ∈ I, α ≠ 0 ∧ (norm α).natAbs = n
    have hPex : ∃ n, P n := by
      obtain ⟨α, hαI, hα0, _⟩ := exists_small_elem_in_ideal hI
      exact ⟨(norm α).natAbs, ⟨α, hαI, hα0, rfl⟩⟩
    let n₀ := Nat.find hPex
    obtain ⟨α, hαI, hα0, hαn⟩ : P n₀ := Nat.find_spec hPex
    have hmin : ∀ δ ∈ I, δ ≠ 0 → n₀ ≤ (norm δ).natAbs := fun δ hδ hδ0 =>
      Nat.find_min' hPex ⟨δ, hδ, hδ0, rfl⟩
    have hle : Ideal.span {α} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hαI
    suffices hEq : I = Ideal.span {α} by rw [hEq]; exact ⟨⟨α, rfl⟩⟩
    by_contra hne
    have : Finite (ZMu ⧸ I) := finite_quotient_of_ne_bot hI
    have : Finite (ZMu ⧸ Ideal.span {α}) :=
      Nat.finite_of_card_ne_zero (by
        rw [card_quotient_span hα0]
        exact Int.natAbs_ne_zero.mpr (mt (norm_eq_zero_iff α).mp hα0))
    let : Fintype (ZMu ⧸ I) := Fintype.ofFinite _
    let : Fintype (ZMu ⧸ Ideal.span {α}) := Fintype.ofFinite _
    let Sα : AddSubgroup ZMu := (Ideal.span {α}).toAddSubgroup
    let SI : AddSubgroup ZMu := I.toAddSubgroup
    have hS_le : Sα ≤ SI := hle
    have hmul_idx : Sα.relIndex SI * SI.index = Sα.index := AddSubgroup.relIndex_mul_index hS_le
    have hSI_idx : SI.index = Nat.card (ZMu ⧸ I) := rfl
    have hSα_idx : Sα.index = n₀ := by
      change Nat.card (ZMu ⧸ Ideal.span {α}) = n₀
      rw [card_quotient_span hα0, hαn]
    have hidx_lt : Sα.relIndex SI < 24 := by
      obtain ⟨α', hα'I, hα'0, hα'lt⟩ := exists_small_elem_in_ideal hI
      have h1 : n₀ ≤ (norm α').natAbs := hmin α' hα'I hα'0
      have h2 : n₀ < 24 * Nat.card (ZMu ⧸ I) := lt_of_le_of_lt h1 hα'lt
      have hmpos : 0 < SI.index := by rw [hSI_idx]; exact Nat.card_pos
      rw [hSI_idx] at hmul_idx
      rw [hSα_idx] at hmul_idx
      nlinarith
    have hidx_gt : 1 < Sα.relIndex SI := by
      by_contra hle1
      have hidx0 : Sα.relIndex SI ≠ 0 := by
        intro hz; rw [hz, zero_mul, hSα_idx] at hmul_idx
        exact Int.natAbs_ne_zero.mpr (mt (norm_eq_zero_iff α).mp hα0) (by omega)
      have hidx1 : Sα.relIndex SI = 1 := by omega
      have hEqSub : SI ≤ Sα := (AddSubgroup.relIndex_eq_one).mp hidx1
      exact hne (le_antisymm hEqSub hle)
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Sα.relIndex SI ≠ 1)
    have hq_lt : q < 24 := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hq_dvd) hidx_lt
    have : Finite (SI ⧸ Sα.addSubgroupOf SI) :=
      Nat.finite_of_card_ne_zero (by change Sα.relIndex SI ≠ 0; omega)
    let : Fintype (SI ⧸ Sα.addSubgroupOf SI) := Fintype.ofFinite _
    have : Fact q.Prime := ⟨hq_prime⟩
    have hq_dvd_card : q ∣ Fintype.card (SI ⧸ Sα.addSubgroupOf SI) := by
      rwa [← Nat.card_eq_fintype_card]
    obtain ⟨xbar, hxord⟩ := exists_prime_addOrderOf_dvd_card q hq_dvd_card
    obtain ⟨⟨β, hβI⟩, hβeq⟩ := QuotientAddGroup.mk_surjective xbar
    have hβ_notin : β ∉ Ideal.span {α} := by
      intro hmem
      have h0 : xbar = 0 := by
        rw [← hβeq, QuotientAddGroup.eq_zero_iff]; exact hmem
      rw [h0, addOrderOf_zero] at hxord
      exact hq_prime.ne_one hxord.symm
    have hqβ_mem : (q : ZMu) * β ∈ Ideal.span {α} := by
      have h0 : q • xbar = 0 := by rw [← hxord]; exact addOrderOf_nsmul_eq_zero xbar
      rw [← hβeq, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
      have : (q : ZMu) * β = (q • (⟨β, hβI⟩ : SI) : ZMu) := by rw [nsmul_eq_mul]
      rw [this]; exact h0
    obtain ⟨u, ps, hu, hq_eq, hps⟩ := prime_factorization_lt_24 q hq_prime hq_lt
    have hstep : ∀ (l : List ZMu) (β' : ZMu), β' ∈ I → β' ∉ Ideal.span {α} →
        l.prod * β' ∈ Ideal.span {α} →
        (∀ p ∈ l, (Ideal.span {p}).IsMaximal ∧ 1 < (norm p).natAbs) → False := by
      intro l
      induction l with
      | nil =>
        intro β' _ hnot hmem _
        simp only [List.prod_nil, one_mul] at hmem; exact hnot hmem
      | cons p rest ih =>
        intro β' hβ'I hnot hmem hprop
        obtain ⟨hp_max, hp_gt⟩ := hprop p (List.mem_cons_self ..)
        have hrest_prop := fun r hr => hprop r (List.mem_cons_of_mem p hr)
        rw [List.prod_cons, mul_assoc] at hmem
        by_cases hmid : rest.prod * β' ∈ Ideal.span {α}
        · exact ih β' hβ'I hnot hmid hrest_prop
        · obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.mp hmem
          have hnot_dvd : ¬ (p ∣ γ) := by
            intro ⟨γ₁, hγ₁⟩
            have hp0 : p ≠ 0 := by
              intro h0; rw [h0] at hp_gt; simp [norm] at hp_gt
            have : p * (rest.prod * β') = p * (α * γ₁) := by rw [hγ, hγ₁]; ring
            exact hmid (Ideal.mem_span_singleton.mpr ⟨γ₁, mul_left_cancel₀ hp0 this⟩)
          have : (Ideal.span {p}).IsMaximal := hp_max
          have hp_prime : Prime p := (Ideal.span_singleton_prime (by
            intro h0; rw [h0] at hp_gt; simp [norm] at hp_gt)).mp hp_max.isPrime
          have hpdvd_α : p ∣ α := by
            rcases hp_prime.dvd_or_dvd ⟨rest.prod * β', hγ.symm⟩ with h1 | h2
            · exact h1
            · exact absurd h2 hnot_dvd
          obtain ⟨δ, hδ⟩ := hpdvd_α
          have hcop : Ideal.span {p} ⊔ Ideal.span {γ} = ⊤ := by
            by_contra hne_top
            have hle_sup : Ideal.span {p} ≤ Ideal.span {p} ⊔ Ideal.span {γ} := le_sup_left
            have heq_sup : Ideal.span {p} = Ideal.span {p} ⊔ Ideal.span {γ} :=
              hp_max.eq_of_le hne_top hle_sup
            have hγ_mem : γ ∈ Ideal.span {p} := by
              rw [heq_sup]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self γ)
            exact hnot_dvd (Ideal.mem_span_singleton.mp hγ_mem)
          have h1mem : (1 : ZMu) ∈ Ideal.span {p} ⊔ Ideal.span {γ} := by rw [hcop]; trivial
          obtain ⟨sp, hsp, sγ, hsγ, hbez⟩ := Submodule.mem_sup.mp h1mem
          obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hsp
          obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hsγ
          have hp0 : p ≠ 0 := hp_prime.ne_zero
          have hδγ : δ * γ = rest.prod * β' := by
            apply mul_left_cancel₀ hp0
            calc p * (δ * γ) = α * γ := by rw [hδ]; ring
              _ = p * (rest.prod * β') := hγ.symm
          have hδ_eq : δ = v * α + w * (rest.prod * β') := by
            calc δ = δ * 1 := (mul_one δ).symm
              _ = δ * (sp + sγ) := by rw [hbez]
              _ = δ * (p * v + γ * w) := by rw [hv, hw]
              _ = v * (p * δ) + w * (δ * γ) := by ring
              _ = v * α + w * (rest.prod * β') := by rw [← hδ, hδγ]
          have hδI : δ ∈ I := by
            rw [hδ_eq]
            exact I.add_mem (I.mul_mem_left v hαI)
              (I.mul_mem_left w (I.mul_mem_left rest.prod hβ'I))
          have hδ0 : δ ≠ 0 := fun h0 => hα0 (by rw [hδ, h0, mul_zero])
          have hmin_δ : n₀ ≤ (norm δ).natAbs := hmin δ hδI hδ0
          have hnorm_eq : n₀ = (norm p).natAbs * (norm δ).natAbs := by
            rw [← hαn, hδ, norm_mul, Int.natAbs_mul]
          have hδn_pos : 0 < (norm δ).natAbs :=
            Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (mt (norm_eq_zero_iff δ).mp hδ0))
          nlinarith
    have hps_mem : ps.prod * β ∈ Ideal.span {α} := by
      rw [hq_eq, mul_assoc] at hqβ_mem
      obtain ⟨u', hu'⟩ := hu
      have := Ideal.mul_mem_left (Ideal.span {α}) (↑u'⁻¹ : ZMu) hqβ_mem
      rwa [← mul_assoc, ← hu', Units.inv_mul, one_mul] at this
    exact hstep ps β hβI hβ_notin hps_mem hps

private instance : UniqueFactorizationMonoid ZMu :=
  haveI : IsPrincipalIdealRing ZMu := isPrincipalIdealRing
  inferInstance

/-! ### Every positive-norm unit of `ZMu` is a power of `E` -/

private lemma checkCubicC_sound (c : ℤ) (h : allRange (-4) 9 (fun b =>
    allRange (-8) 17 (fun a => norm ⟨a, b, c⟩ != 1 || (a == 1 && b == 0 && c == 0))) = true)
    (a b : ℤ) (ha1 : -8 ≤ a) (ha2 : a ≤ 8) (hb1 : -4 ≤ b) (hb2 : b ≤ 4)
    (hn : norm ⟨a, b, c⟩ = 1) : a = 1 ∧ b = 0 ∧ c = 0 := by
  have h1 := allRange_sound (-4) 9 _ h b hb1 (by omega)
  have h2 := allRange_sound (-8) 17 _ h1 a ha1 (by omega)
  simp only [Bool.or_eq_true, bne_iff_ne, Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with hne | ⟨⟨rfl, rfl⟩, rfl⟩
  · exact absurd hn hne
  · exact ⟨rfl, rfl, rfl⟩

private lemma cubic_box_c_neg2 : allRange (-4) 9 (fun b =>
    allRange (-8) 17 (fun a => norm ⟨a, b, -2⟩ != 1 || (a == 1 && b == 0 && (-2 : ℤ) == 0))) = true := by
  decide
private lemma cubic_box_c_neg1 : allRange (-4) 9 (fun b =>
    allRange (-8) 17 (fun a => norm ⟨a, b, -1⟩ != 1 || (a == 1 && b == 0 && (-1 : ℤ) == 0))) = true := by
  decide
private lemma cubic_box_c_zero : allRange (-4) 9 (fun b =>
    allRange (-8) 17 (fun a => norm ⟨a, b, 0⟩ != 1 || (a == 1 && b == 0 && (0 : ℤ) == 0))) = true := by
  decide
private lemma cubic_box_c_pos1 : allRange (-4) 9 (fun b =>
    allRange (-8) 17 (fun a => norm ⟨a, b, 1⟩ != 1 || (a == 1 && b == 0 && (1 : ℤ) == 0))) = true := by
  decide
private lemma cubic_box_c_pos2 : allRange (-4) 9 (fun b =>
    allRange (-8) 17 (fun a => norm ⟨a, b, 2⟩ != 1 || (a == 1 && b == 0 && (2 : ℤ) == 0))) = true := by
  decide

private theorem pos_norm_unit_eq_pow_E (u : ZMuˣ) (hu : norm (u : ZMu) = 1) :
    ∃ k : ℤ, u = EUnit ^ k := by
  have hE_lo : (0.003 : ℝ) < evalReal E := by
    change (0.003 : ℝ) < 1 + (-6) * muReal + 3 * muReal ^ 2
    nlinarith [muReal_lo, muReal_hi]
  have hE_hi : evalReal E < (0.0032 : ℝ) := by
    change 1 + (-6) * muReal + 3 * muReal ^ 2 < (0.0032 : ℝ)
    nlinarith [muReal_lo, muReal_hi]
  have hE_pos : 0 < evalReal E := by linarith
  have hE_lt1 : evalReal E < 1 := by linarith
  have hlogE_neg : Real.log (evalReal E) < 0 := Real.log_neg hE_pos hE_lt1
  have hnorm_fac : ∀ x : ZMu,
      evalReal x * ((x.a - (x.b * muReal + x.c * muReal ^ 2) / 2) ^ 2 +
        (3 / 4 : ℝ) * (x.b * muReal - x.c * muReal ^ 2) ^ 2) = (norm x : ℝ) := by
    intro x; simp only [evalReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, norm]
    push_cast
    linear_combination ((x.b : ℝ) ^ 3 + 6 * (x.c : ℝ) ^ 3 + (x.c : ℝ) ^ 3 * muReal ^ 3 -
      3 * (x.a : ℝ) * (x.b : ℝ) * (x.c : ℝ)) * muReal_cube
  have hu_pos : 0 < evalReal (u : ZMu) := by
    have hf := hnorm_fac (u : ZMu)
    rw [hu, Int.cast_one] at hf
    have hnn : 0 ≤ ((u : ZMu).a - ((u : ZMu).b * muReal + (u : ZMu).c * muReal ^ 2) / 2) ^ 2 +
        (3 / 4 : ℝ) * ((u : ZMu).b * muReal - (u : ZMu).c * muReal ^ 2) ^ 2 := by positivity
    nlinarith
  let t : ℝ := -Real.log (evalReal (u : ZMu)) / Real.log (evalReal E)
  let k : ℤ := round t
  let v : ZMuˣ := u * EUnit ^ k
  have hv_norm : norm (v : ZMu) = 1 := by
    have hEpow : ∀ n : ℤ, norm ((EUnit ^ n : ZMuˣ) : ZMu) = 1 := by
      intro n; induction n using Int.induction_on with
      | zero => simp [norm_one]
      | succ i ih =>
        rw [zpow_add_one, Units.val_mul, norm_mul, ih, one_mul]; exact norm_E
      | pred i ih =>
        rw [zpow_sub_one, Units.val_mul, norm_mul, ih, one_mul]
        change norm Einv = 1; norm_num [norm, Einv]
    rw [show (v : ZMu) = (u : ZMu) * ((EUnit ^ k : ZMuˣ) : ZMu) from rfl,
        norm_mul, hu, hEpow k, one_mul]
  have heval_Epow : ∀ n : ℤ, evalReal ((EUnit ^ n : ZMuˣ) : ZMu) = (evalReal E) ^ n := by
    intro n; induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [zpow_add_one, Units.val_mul, map_mul, ih,
          show (evalReal E) ^ ((i : ℤ) + 1) = (evalReal E) ^ (i : ℤ) * evalReal E from
            zpow_add_one₀ hE_pos.ne' _]; rfl
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, map_mul, ih,
          show (evalReal E) ^ (-(i : ℤ) - 1) = (evalReal E) ^ (-(i : ℤ)) * (evalReal E)⁻¹ from
            zpow_sub_one₀ hE_pos.ne' _]
      congr 1
      have hmul : evalReal E * evalReal Einv = 1 := by rw [← map_mul, E_mul_Einv, map_one]
      exact eq_inv_of_mul_eq_one_right hmul
  have hv_pos : 0 < evalReal (v : ZMu) := by
    rw [show (v : ZMu) = (u : ZMu) * ((EUnit ^ k : ZMuˣ) : ZMu) from rfl,
        map_mul, heval_Epow]
    exact mul_pos hu_pos (zpow_pos hE_pos k)
  have hlogv_bd : |Real.log (evalReal (v : ZMu))| ≤ -Real.log (evalReal E) / 2 := by
    have hlogv : Real.log (evalReal (v : ZMu)) =
        Real.log (evalReal (u : ZMu)) + (k : ℝ) * Real.log (evalReal E) := by
      rw [show (v : ZMu) = (u : ZMu) * ((EUnit ^ k : ZMuˣ) : ZMu) from rfl,
          map_mul, heval_Epow,
          Real.log_mul hu_pos.ne' (zpow_pos hE_pos k).ne', Real.log_zpow]
    have hkt : |(k : ℝ) - t| ≤ 1 / 2 := by
      have := abs_sub_round t; rwa [abs_sub_comm] at this
    have heq : Real.log (evalReal (u : ZMu)) + (k : ℝ) * Real.log (evalReal E) =
        ((k : ℝ) - t) * Real.log (evalReal E) := by
      dsimp [t]; field_simp [hlogE_neg.ne]; ring
    rw [hlogv, heq, abs_mul, abs_of_neg hlogE_neg]
    nlinarith
  set S : ℝ := evalReal (v : ZMu)
  have hS_sq : S ^ 2 ≤ 1 / evalReal E := by
    have h1 : Real.log (S ^ 2) ≤ Real.log ((evalReal E)⁻¹) := by
      rw [Real.log_pow, Real.log_inv]; push_cast
      have := (abs_le.mp hlogv_bd).2; linarith
    have := (Real.log_le_log_iff (sq_pos_of_pos hv_pos) (inv_pos.mpr hE_pos)).mp h1
    simpa [one_div] using this
  have hS_inv : S⁻¹ ≤ 1 / evalReal E := by
    have h1 : Real.log (S⁻¹) ≤ Real.log ((evalReal E)⁻¹) := by
      rw [Real.log_inv, Real.log_inv]
      have := (abs_le.mp hlogv_bd).1; linarith
    have := (Real.log_le_log_iff (inv_pos.mpr hv_pos) (inv_pos.mpr hE_pos)).mp h1
    simpa [one_div] using this
  have hS_ub : S ≤ 18.3 := by
    have h1 : S ^ 2 ≤ 18.3 ^ 2 := by
      have : 1 / evalReal E < 1 / 0.003 := by
        exact div_lt_div_of_pos_left (by norm_num) (by norm_num) hE_lo
      nlinarith
    nlinarith
  have hS_inv_ub : S⁻¹ ≤ 18.3 := by
    have h1 : Real.log ((S⁻¹) ^ 2) ≤ Real.log ((evalReal E)⁻¹) := by
      rw [Real.log_pow, Real.log_inv, Real.log_inv]; push_cast
      have := (abs_le.mp hlogv_bd).1; linarith
    have h2 := (Real.log_le_log_iff (sq_pos_of_pos (inv_pos.mpr hv_pos)) (inv_pos.mpr hE_pos)).mp h1
    have h3 : (evalReal E)⁻¹ < 1 / 0.003 := by
      simpa [one_div] using div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1)
        (by norm_num : (0 : ℝ) < 0.003) hE_lo
    have h4 : (S⁻¹) ^ 2 ≤ 18.3 ^ 2 := by norm_num at h3; linarith
    nlinarith [inv_pos.mpr hv_pos]
  set x : ZMu := (v : ZMu)
  set R : ℝ := x.a - (x.b * muReal + x.c * muReal ^ 2) / 2
  set J : ℝ := (x.b * muReal - x.c * muReal ^ 2) / 2
  have hRJ : R ^ 2 + 3 * J ^ 2 = S⁻¹ := by
    have hf := hnorm_fac x
    rw [hv_norm, Int.cast_one] at hf
    have hEq : R ^ 2 + 3 * J ^ 2 =
        (x.a - (x.b * muReal + x.c * muReal ^ 2) / 2) ^ 2 +
          (3 / 4 : ℝ) * (x.b * muReal - x.c * muReal ^ 2) ^ 2 := by
      dsimp [R, J]; ring
    rw [hEq]
    exact eq_inv_of_mul_eq_one_right hf
  have hR_abs : |R| ≤ 4.28 := by
    have : R ^ 2 ≤ 4.28 ^ 2 := by linarith [sq_nonneg J, hRJ, hS_inv_ub]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hRJ_ub : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → |-R + σ * (3 * J)| ≤ 2 * 4.28 := by
    intro σ hσ
    have hcs : (-R + σ * (3 * J)) ^ 2 ≤ 4 * (R ^ 2 + 3 * J ^ 2) := by
      rcases hσ with rfl | rfl
      · have : 4 * (R ^ 2 + 3 * J ^ 2) - (-R + 1 * (3 * J)) ^ 2 = 3 * (R + J) ^ 2 := by ring
        linarith [sq_nonneg (R + J)]
      · have : 4 * (R ^ 2 + 3 * J ^ 2) - (-R + (-1) * (3 * J)) ^ 2 = 3 * (R - J) ^ 2 := by ring
        linarith [sq_nonneg (R - J)]
    have : (-R + σ * (3 * J)) ^ 2 ≤ (2 * 4.28) ^ 2 := by linarith [hRJ, hS_inv_ub]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have ha_eq : (3 : ℝ) * x.a = S + 2 * R := by
    dsimp [S, evalReal, R]; ring
  have hb_eq : (3 : ℝ) * (x.b * muReal) = S + (-R + 1 * (3 * J)) := by
    dsimp [S, evalReal, R, J]; ring
  have hc_eq : (3 : ℝ) * (x.c * muReal ^ 2) = S + (-R + (-1) * (3 * J)) := by
    dsimp [S, evalReal, R, J]; ring
  have ha_bd : -8 ≤ x.a ∧ x.a ≤ 8 := by
    have hlt : |(x.a : ℝ)| < 9 := by
      rw [abs_lt]; rcases abs_le.mp hR_abs with ⟨hR1, hR2⟩
      constructor <;> linarith
    have : -9 < x.a ∧ x.a < 9 := by exact_mod_cast abs_lt.mp hlt
    omega
  have hb_bd : -4 ≤ x.b ∧ x.b ≤ 4 := by
    have h1 := hRJ_ub 1 (Or.inl rfl)
    have hlt : |(x.b : ℝ)| < 5 := by
      rw [abs_lt]; rcases abs_le.mp h1 with ⟨hl, hr⟩
      constructor <;> nlinarith [muReal_lo]
    have : -5 < x.b ∧ x.b < 5 := by exact_mod_cast abs_lt.mp hlt
    omega
  have hc_bd : -2 ≤ x.c ∧ x.c ≤ 2 := by
    have h1 := hRJ_ub (-1) (Or.inr rfl)
    have hlt : |(x.c : ℝ)| < 3 := by
      rw [abs_lt]; rcases abs_le.mp h1 with ⟨hl, hr⟩
      constructor <;> nlinarith [muReal_lo]
    have : -3 < x.c ∧ x.c < 3 := by exact_mod_cast abs_lt.mp hlt
    omega
  have hx_one : x.a = 1 ∧ x.b = 0 ∧ x.c = 0 := by
    have hxn : norm ⟨x.a, x.b, x.c⟩ = 1 := hv_norm
    have hcb : x.c = -2 ∨ x.c = -1 ∨ x.c = 0 ∨ x.c = 1 ∨ x.c = 2 := by omega
    rcases hcb with h | h | h | h | h
    · rw [h] at hxn
      exact checkCubicC_sound (-2) cubic_box_c_neg2 x.a x.b ha_bd.1 ha_bd.2 hb_bd.1 hb_bd.2 hxn |>
        fun ⟨ha, hb, hc⟩ => ⟨ha, hb, by omega⟩
    · rw [h] at hxn
      exact checkCubicC_sound (-1) cubic_box_c_neg1 x.a x.b ha_bd.1 ha_bd.2 hb_bd.1 hb_bd.2 hxn |>
        fun ⟨ha, hb, hc⟩ => ⟨ha, hb, by omega⟩
    · rw [h] at hxn
      exact checkCubicC_sound 0 cubic_box_c_zero x.a x.b ha_bd.1 ha_bd.2 hb_bd.1 hb_bd.2 hxn |>
        fun ⟨ha, hb, hc⟩ => ⟨ha, hb, by omega⟩
    · rw [h] at hxn
      exact checkCubicC_sound 1 cubic_box_c_pos1 x.a x.b ha_bd.1 ha_bd.2 hb_bd.1 hb_bd.2 hxn |>
        fun ⟨ha, hb, hc⟩ => ⟨ha, hb, by omega⟩
    · rw [h] at hxn
      exact checkCubicC_sound 2 cubic_box_c_pos2 x.a x.b ha_bd.1 ha_bd.2 hb_bd.1 hb_bd.2 hxn |>
        fun ⟨ha, hb, hc⟩ => ⟨ha, hb, by omega⟩
  have hv_one : v = 1 := Units.ext (ZMu.ext hx_one.1 hx_one.2.1 hx_one.2.2)
  exact ⟨-k, by
    calc u = v * (EUnit ^ k)⁻¹ := by simp [v]
      _ = 1 * EUnit ^ (-k) := by rw [hv_one, zpow_neg]
      _ = EUnit ^ (-k) := one_mul _⟩

/-! ### `D² + 3 = 4H³` reduces to `i = 1` (`H = 7`) or `i = 0` (quartic Thue) -/

private theorem mordell_two_square_classes {D H : ℤ} (hEq : D ^ 2 + 3 = 4 * H ^ 3) :
    ∃ (i : Fin 2) (β : ZMu), ⟨2 * H, -1, 0⟩ = pi2 * E ^ (i : ℕ) * β ^ 2 := by
  have hD_odd : D % 2 = 1 := by
    by_contra hne
    have hD2 : 2 ∣ D := by omega
    obtain ⟨k, hk⟩ := hD2
    rw [hk] at hEq
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  have h3_not_D : ¬ (3 ∣ D) := by
    intro ⟨k, hk⟩
    rw [hk] at hEq
    have h3H3 : 3 ∣ H ^ 3 := ⟨3 * k ^ 2 + 1 - H ^ 3, by linarith⟩
    have h3H : 3 ∣ H := (by decide : Prime (3 : ℤ)).dvd_of_dvd_pow h3H3
    obtain ⟨l, hl⟩ := h3H
    rw [hl] at hEq
    have : 4 * (3 * l) ^ 3 - (3 * k) ^ 2 = 9 * (12 * l ^ 3 - k ^ 2) := by ring
    omega
  have hD_ne : D ≠ 0 := by omega
  let A : ZMu := ⟨2 * H, -1, 0⟩
  let B : ZMu := ⟨4 * H ^ 2, 2 * H, 1⟩
  have hAB : A * B = (2 : ZMu) * (D : ZMu) ^ 2 := by
    rw [show (2 : ZMu) = ⟨2, 0, 0⟩ by decide]
    ext <;> simp [A, B, sq] <;> linarith
  have hnormA : norm A = 2 * D ^ 2 := by
    simp only [norm, A]; linarith
  have hpi2_dvd_A : pi2 ∣ A := by
    refine ⟨⟨4 * H - 3, 2 * H - 2, H - 1⟩, ?_⟩
    ext <;> simp [pi2, A] <;> ring
  obtain ⟨x, hx⟩ := hpi2_dvd_A
  have hnorm_x : norm x = D ^ 2 := by
    have h1 : norm A = norm pi2 * norm x := by rw [hx, norm_mul]
    rw [hnormA, show norm pi2 = 2 by decide] at h1; linarith
  have hx_not_pi2 : ¬ (pi2 ∣ x) := by
    intro ⟨y, hy⟩
    have h1 : D ^ 2 = 2 * norm y := by
      rw [← hnorm_x, hy, norm_mul, show norm pi2 = 2 by decide]
    omega
  have hxB : x * B = pi2 ^ 2 * (Einv * (D : ZMu) ^ 2) := by
    apply mul_left_cancel₀ pi2_prime.ne_zero
    calc pi2 * (x * B) = A * B := by rw [hx]; ring
      _ = (2 : ZMu) * (D : ZMu) ^ 2 := hAB
      _ = pi2 * (pi2 ^ 2 * (Einv * (D : ZMu) ^ 2)) := by rw [two_eq_pi2_cube_mul_Einv]; ring
  have hpi2_dvd_B : pi2 ∣ B := by
    have hdiv : pi2 ∣ x * B := ⟨pi2 * (Einv * (D : ZMu) ^ 2), by rw [hxB]; ring⟩
    rcases pi2_prime.dvd_or_dvd hdiv with h1 | h2
    · exact absurd h1 hx_not_pi2
    · exact h2
  obtain ⟨B1, hB1⟩ := hpi2_dvd_B
  have hxB1 : x * B1 = pi2 * (Einv * (D : ZMu) ^ 2) := by
    apply mul_left_cancel₀ pi2_prime.ne_zero
    calc pi2 * (x * B1) = x * B := by rw [hB1]; ring
      _ = pi2 * (pi2 * (Einv * (D : ZMu) ^ 2)) := by rw [hxB]; ring
  have hpi2_dvd_B1 : pi2 ∣ B1 := by
    have hdiv : pi2 ∣ x * B1 := ⟨Einv * (D : ZMu) ^ 2, hxB1⟩
    rcases pi2_prime.dvd_or_dvd hdiv with h1 | h2
    · exact absurd h1 hx_not_pi2
    · exact h2
  obtain ⟨y, hy⟩ := hpi2_dvd_B1
  have hxy : x * (E * y) = (D : ZMu) ^ 2 := by
    have h1 : x * y = Einv * (D : ZMu) ^ 2 := by
      apply mul_left_cancel₀ pi2_prime.ne_zero
      calc pi2 * (x * y) = x * B1 := by rw [hy]; ring
        _ = pi2 * (Einv * (D : ZMu) ^ 2) := hxB1
    calc x * (E * y) = E * (x * y) := by ring
      _ = (E * Einv) * (D : ZMu) ^ 2 := by rw [h1]; ring
      _ = (D : ZMu) ^ 2 := by rw [E_mul_Einv, one_mul]
  have hcop : ∀ p : ZMu, Prime p → ¬ (p ∣ x ∧ p ∣ E * y) := by
    intro p hp ⟨hpx, hpy⟩
    have hpy' : p ∣ y := by
      rcases hp.dvd_or_dvd hpy with h1 | h2
      · exact absurd (isUnit_of_dvd_unit h1 ⟨EUnit, rfl⟩) hp.not_isUnit
      · exact h2
    have hpA : p ∣ A := by rw [hx]; exact dvd_mul_of_dvd_right hpx pi2
    have hpB : p ∣ B := by rw [hB1, hy]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpy' pi2) pi2
    have h3mu2 : B - ⟨2 * H, 2, 0⟩ * A = (3 : ZMu) * mu ^ 2 := by
      rw [show (3 : ZMu) = ⟨3, 0, 0⟩ by decide]
      ext <;> simp [A, B, mu, sq] <;> ring
    have hp3mu2 : p ∣ (3 : ZMu) * mu ^ 2 := by
      rw [← h3mu2]; exact dvd_sub hpB (dvd_mul_of_dvd_right hpA _)
    have hp_dvd_6 : p ∣ (2 : ZMu) ∨ p ∣ (3 : ZMu) := by
      rcases hp.dvd_or_dvd hp3mu2 with h3 | hmu2
      · exact Or.inr h3
      · have hpmu : p ∣ mu := hp.dvd_of_dvd_pow hmu2
        have hp6 : p ∣ (2 : ZMu) * (3 : ZMu) := by
          have : (2 : ZMu) * (3 : ZMu) = mu ^ 3 := by decide
          rw [this]; exact dvd_pow hpmu (by norm_num)
        exact hp.dvd_or_dvd hp6
    rcases hp_dvd_6 with h2 | h3
    · have hp_pi2 : p ∣ pi2 := by
        rw [two_eq_pi2_cube_mul_Einv] at h2
        rcases hp.dvd_or_dvd h2 with hcube | hu
        · exact hp.dvd_of_dvd_pow hcube
        · exact absurd (isUnit_of_dvd_unit hu ⟨EUnit⁻¹, rfl⟩) hp.not_isUnit
      have hassoc : Associated p pi2 := by
        obtain ⟨c, hc⟩ := hp_pi2
        rcases pi2_prime.irreducible.isUnit_or_isUnit hc with hpu | hcu
        · exact absurd hpu hp.not_isUnit
        · exact ⟨hcu.unit, by rw [hc]; rfl⟩
      exact hx_not_pi2 (hassoc.symm.dvd.trans hpx)
    · have hnp_dvd_27 : norm p ∣ 27 := by
        obtain ⟨c, hc⟩ := h3
        refine ⟨norm c, ?_⟩
        have := congrArg norm hc
        rw [norm_mul, show norm (3 : ZMu) = 27 by decide] at this; exact this
      have hnp_dvd_2D2 : norm p ∣ 2 * D ^ 2 := by
        obtain ⟨c, hc⟩ := hpA
        refine ⟨norm c, ?_⟩
        have := congrArg norm hc; rw [norm_mul, hnormA] at this; exact this
      have h3_dvd_np : 3 ∣ norm p := by
        have hnp_ne1 : (norm p).natAbs ≠ 1 := by
          intro h1
          have hpm : norm p = 1 ∨ norm p = -1 := by omega
          exact hp.not_isUnit (by
            rcases hpm with h | h
            · exact IsUnit.of_mul_eq_one (cof p) (by rw [mul_cof, h]; simp)
            · exact IsUnit.of_mul_eq_one (-cof p) (by rw [mul_neg, mul_cof, h]; ext <;> simp))
        have hnat : (norm p).natAbs ∣ 27 := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hnp_dvd_27
        have hcases : (norm p).natAbs = 1 ∨ (norm p).natAbs = 3 ∨ (norm p).natAbs = 9 ∨
            (norm p).natAbs = 27 := by
          have : ∀ n : ℕ, n ∣ 27 → n = 1 ∨ n = 3 ∨ n = 9 ∨ n = 27 := by
            intro n hn; have hle := Nat.le_of_dvd (by norm_num) hn
            interval_cases n <;> omega
          exact this _ hnat
        rcases hcases with h | h | h | h
        · exact absurd h hnp_ne1
        · omega
        · omega
        · omega
      have h3_dvd_D2 : 3 ∣ D ^ 2 := by
        have h3_2D2 : 3 ∣ 2 * D ^ 2 := dvd_trans h3_dvd_np hnp_dvd_2D2
        omega
      exact h3_not_D ((by decide : Prime (3 : ℤ)).dvd_of_dvd_pow h3_dvd_D2)
  have hD_cast_ne : (D : ZMu) ≠ 0 := fun h => hD_ne (by simpa using congrArg ZMu.a h)
  obtain ⟨u, α, hα⟩ := ufd_isSquare_of_mul_eq_sq hxy hD_cast_ne hcop
  have hu_pos : norm (u : ZMu) = 1 := by
    have hn : norm (u : ZMu) * (norm α) ^ 2 = D ^ 2 := by
      rw [← hnorm_x, hα, norm_mul, show norm (α ^ 2) = (norm α) ^ 2 by rw [sq, norm_mul, ← sq]]
    rcases norm_unit_eq_pm_one u with h1 | h1
    · exact h1
    · rw [h1] at hn; nlinarith [sq_nonneg (norm α), sq_pos_of_ne_zero hD_ne]
  obtain ⟨k, hk⟩ := pos_norm_unit_eq_pow_E u hu_pos
  let q : ℤ := k / 2
  let r : ℤ := k % 2
  have hkr : k = 2 * q + r := by omega
  have hr : r = 0 ∨ r = 1 := by omega
  let β : ZMu := ((EUnit ^ q : ZMuˣ) : ZMu) * α
  rcases hr with hr0 | hr1
  · refine ⟨⟨0, by decide⟩, β, ?_⟩
    change A = pi2 * E ^ 0 * β ^ 2
    rw [hx, hα, hk, hkr, hr0, add_zero, pow_zero, mul_one]
    have hE2q : ((EUnit ^ (2 * q) : ZMuˣ) : ZMu) = ((EUnit ^ q : ZMuˣ) : ZMu) ^ 2 := by
      rw [two_mul, zpow_add, Units.val_mul, sq]
    rw [hE2q]; dsimp [β]; ring
  · refine ⟨⟨1, by decide⟩, β, ?_⟩
    change A = pi2 * E ^ 1 * β ^ 2
    rw [hx, hα, hk, hkr, hr1, pow_one]
    have hE2q1 : ((EUnit ^ (2 * q + 1) : ZMuˣ) : ZMu) = E * ((EUnit ^ q : ZMuˣ) : ZMu) ^ 2 := by
      rw [zpow_add, zpow_one, two_mul, zpow_add, Units.val_mul, Units.val_mul, sq]
      change ((EUnit ^ q : ZMuˣ) : ZMu) * ((EUnit ^ q : ZMuˣ) : ZMu) * E = _
      ring
    rw [hE2q1]; dsimp [β]; ring

/-! ### Case `i = 1`: Forces `H = 7` -/

private theorem case_i1_forces_H_eq_7 {H : ℤ} {β : ZMu}
    (h : (⟨2 * H, -1, 0⟩ : ZMu) = pi2 * E ^ 1 * β ^ 2) : H = 7 := by
  let u := β.a; let v := β.b; let w := β.c
  have h0 : 2 * H = -16 * u ^ 2 - 78 * v ^ 2 + 432 * w ^ 2 + 144 * u * v - 156 * u * w - 192 * v * w := by
    have := congrArg ZMu.a h; simp [pi2, E, sq] at this; dsimp [u, v, w]; linarith
  have h1 : 13 * u ^ 2 - 72 * v ^ 2 + 96 * w ^ 2 + 32 * u * v - 144 * u * w + 156 * v * w = 1 := by
    have := congrArg ZMu.b h; simp [pi2, E, sq] at this; dsimp [u, v, w]; linarith
  have h2 : 6 * u ^ 2 - 8 * v ^ 2 - 39 * w ^ 2 - 13 * u * v - 16 * u * w + 72 * v * w = 0 := by
    have := congrArg ZMu.c h; simp [pi2, E, sq] at this; dsimp [u, v, w]; linarith
  let L : ℤ := -u + 4 * v - 4 * w
  let M : ℤ := -2 * u + 2 * v + 3 * w
  let N : ℤ := -2 * u - 3 * v + 12 * w
  have hLN : L * (-N) = M ^ 2 := by dsimp [L, M, N]; linarith [h2]
  have hinv_u : u = -33 * L + 36 * M - 20 * N := by dsimp [L, M, N]; ring
  have hinv_v : v = -18 * L + 20 * M - 11 * N := by dsimp [L, M, N]; ring
  have hinv_w : w = -10 * L + 11 * M - 6 * N := by dsimp [L, M, N]; ring
  have hcop : IsCoprime L (-N) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp_nat, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp_nat
    have hpL : (p : ℤ) ∣ L := dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) (Int.gcd_dvd_left L (-N))
    have hpN : (p : ℤ) ∣ N :=
      dvd_neg.mp (dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) (Int.gcd_dvd_right L (-N)))
    have hpM : (p : ℤ) ∣ M := hp.dvd_of_dvd_pow (by rw [← hLN]; exact dvd_mul_of_dvd_left hpL _)
    have hpu : (p : ℤ) ∣ u := by rw [hinv_u]; exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hpL _) (dvd_mul_of_dvd_right hpM _)) (dvd_mul_of_dvd_right hpN _)
    have hpv : (p : ℤ) ∣ v := by rw [hinv_v]; exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hpL _) (dvd_mul_of_dvd_right hpM _)) (dvd_mul_of_dvd_right hpN _)
    have hpw : (p : ℤ) ∣ w := by rw [hinv_w]; exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hpL _) (dvd_mul_of_dvd_right hpM _)) (dvd_mul_of_dvd_right hpN _)
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [← h1]
      have huv : (p : ℤ) ∣ u * v := dvd_mul_of_dvd_left hpu v
      have huw : (p : ℤ) ∣ u * w := dvd_mul_of_dvd_left hpu w
      have hvw : (p : ℤ) ∣ v * w := dvd_mul_of_dvd_left hpv w
      have hu2 : (p : ℤ) ∣ u ^ 2 := dvd_pow hpu (by norm_num)
      have hv2 : (p : ℤ) ∣ v ^ 2 := dvd_pow hpv (by norm_num)
      have hw2 : (p : ℤ) ∣ w ^ 2 := dvd_pow hpw (by norm_num)
      have hterm1 : (p : ℤ) ∣ 13 * u ^ 2 := dvd_mul_of_dvd_right hu2 13
      have hterm2 : (p : ℤ) ∣ 72 * v ^ 2 := dvd_mul_of_dvd_right hv2 72
      have hterm3 : (p : ℤ) ∣ 96 * w ^ 2 := dvd_mul_of_dvd_right hw2 96
      have hterm4 : (p : ℤ) ∣ 32 * u * v := by rw [mul_assoc]; exact dvd_mul_of_dvd_right huv 32
      have hterm5 : (p : ℤ) ∣ 144 * u * w := by rw [mul_assoc]; exact dvd_mul_of_dvd_right huw 144
      have hterm6 : (p : ℤ) ∣ 156 * v * w := by rw [mul_assoc]; exact dvd_mul_of_dvd_right hvw 156
      exact dvd_add (dvd_sub (dvd_add (dvd_add (dvd_sub hterm1 hterm2) hterm3) hterm4) hterm5) hterm6
    exact hp.not_isUnit (isUnit_of_dvd_one hp1)
  have hL_N_cases : ∃ m n : ℤ,
      ((L = m ^ 2 ∧ N = -n ^ 2 ∧ M = m * n) ∨ (L = -m ^ 2 ∧ N = n ^ 2 ∧ M = -m * n)) := by
    by_cases hM0 : M = 0
    · rw [hM0] at hLN; simp only [zero_pow (by norm_num : 2 ≠ 0), mul_eq_zero] at hLN
      rcases hLN with hL0 | hN0
      · have hNu : IsUnit (-N) := by
          rw [hL0] at hcop; exact isCoprime_zero_left.mp hcop
        rcases (Int.units_eq_one_or hNu.unit).imp (congrArg Units.val) (congrArg Units.val) with hs | hs
        · have : -N = 1 := hs; exact ⟨0, 1, Or.inl ⟨by linarith, by linarith, by simp [hM0]⟩⟩
        · have : -N = -1 := hs; exact ⟨0, 1, Or.inr ⟨by linarith, by linarith, by simp [hM0]⟩⟩
      · have hLu : IsUnit L := by
          rw [hN0] at hcop; exact isCoprime_zero_right.mp hcop
        rcases (Int.units_eq_one_or hLu.unit).imp (congrArg Units.val) (congrArg Units.val) with hs | hs
        · have : L = 1 := hs; exact ⟨1, 0, Or.inl ⟨by linarith, by linarith, by simp [hM0]⟩⟩
        · have : L = -1 := hs; exact ⟨1, 0, Or.inr ⟨by linarith, by linarith, by simp [hM0]⟩⟩
    · obtain ⟨s, m, n0, hs, hLm, hNn⟩ := int_eq_pm_sq_of_mul_eq_sq hLN hcop hM0
      have hM2 : M ^ 2 = (m * n0) ^ 2 := by
        rw [← hLN, hLm, hNn]
        rcases hs with rfl | rfl <;> ring
      have hMn : M = m * n0 ∨ M = -(m * n0) := sq_eq_sq_iff_eq_or_eq_neg.mp hM2
      rcases hs with rfl | rfl
      · rcases hMn with hMp | hMn'
        · exact ⟨m, n0, Or.inl ⟨by linarith, by linarith, hMp⟩⟩
        · exact ⟨m, -n0, Or.inl ⟨by linarith, by linarith [neg_sq n0], by linarith⟩⟩
      · rcases hMn with hMp | hMn'
        · exact ⟨m, -n0, Or.inr ⟨by linarith, by linarith [neg_sq n0], by linarith⟩⟩
        · exact ⟨m, n0, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩
  obtain ⟨m, n, hcases⟩ := hL_N_cases
  have hsub : -4 * n ^ 3 * m - 3 * m ^ 4 = 1 ∧ 2 * H = -12 * m ^ 3 * n + 2 * n ^ 4 := by
    rcases hcases with ⟨hL, hN, hM⟩ | ⟨hL, hN, hM⟩
    · rw [hL, hN, hM] at hinv_u hinv_v hinv_w
      constructor
      · rw [hinv_u, hinv_v, hinv_w] at h1; linarith
      · rw [hinv_u, hinv_v, hinv_w] at h0; linarith
    · rw [hL, hN, hM] at hinv_u hinv_v hinv_w
      constructor
      · rw [hinv_u, hinv_v, hinv_w] at h1; linarith
      · rw [hinv_u, hinv_v, hinv_w] at h0; linarith
  obtain ⟨hquart, h2H⟩ := hsub
  have hm_dvd : m ∣ 1 := ⟨-4 * n ^ 3 - 3 * m ^ 3, by linarith⟩
  have hm_pm : m = 1 ∨ m = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hm_dvd)
  rcases hm_pm with rfl | rfl
  · have hn3 : n ^ 3 = -1 := by linarith
    have hn : n = -1 := by
      have : (n + 1) * (n ^ 2 - n + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · omega
      · nlinarith [sq_nonneg (2 * n - 1)]
    rw [hn] at h2H; linarith
  · have hn3 : n ^ 3 = 1 := by linarith
    have hn : n = 1 := by
      have : (n - 1) * (n ^ 2 + n + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · omega
      · nlinarith [sq_nonneg (2 * n + 1)]
    rw [hn] at h2H; linarith

/-! ### Case `i = 0`: Reduces to `n⁴ - 6n²m² - 4nm³ - 3m⁴ = 1` -/

private theorem case_i0_to_quartic {H : ℤ} {β : ZMu}
    (h : (⟨2 * H, -1, 0⟩ : ZMu) = pi2 * E ^ 0 * β ^ 2) :
    ∃ m n : ℤ, n ^ 4 - 6 * n ^ 2 * m ^ 2 - 4 * n * m ^ 3 - 3 * m ^ 4 = 1 ∧
      H = -2 * m ^ 4 + 2 * m ^ 3 * n + 6 * m ^ 2 * n ^ 2 + 2 * m * n ^ 3 + n ^ 4 := by
  let u := β.a; let v := β.b; let w := β.c
  have h0 : 2 * H = 2 * u ^ 2 - 12 * u * w - 6 * v ^ 2 + 24 * v * w := by
    have := congrArg ZMu.a h; simp [pi2, sq] at this; dsimp [u, v, w]; linarith
  have h1 : u ^ 2 - 12 * w ^ 2 - 4 * u * v + 12 * v * w = 1 := by
    have := congrArg ZMu.b h; simp [pi2, sq] at this; dsimp [u, v, w]; linarith
  have h2 : v ^ 2 - 3 * w ^ 2 - u * v + 2 * u * w = 0 := by
    have := congrArg ZMu.c h; simp [pi2, sq] at this; dsimp [u, v, w]; linarith
  have hprod : (u - 2 * w) * (u - 6 * w) = (2 * v - u) ^ 2 := by linarith [h2]
  have hu_odd : Odd u := by
    rw [Int.odd_iff]
    by_contra hne
    obtain ⟨k, hk⟩ : 2 ∣ u := by omega
    rw [hk] at h1
    have : (2 * k) ^ 2 - 12 * w ^ 2 - 4 * (2 * k) * v + 12 * v * w =
        2 * (2 * k ^ 2 - 6 * w ^ 2 - 4 * k * v + 6 * v * w) := by ring
    omega
  have hz_ne : 2 * v - u ≠ 0 := by
    intro h0'; rcases hu_odd with ⟨k, hk⟩; omega
  have hcop : IsCoprime (u - 2 * w) (u - 6 * w) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp_nat, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp_nat
    have hpd1 : (p : ℤ) ∣ u - 2 * w :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) (Int.gcd_dvd_left (u - 2 * w) (u - 6 * w))
    have hpd2 : (p : ℤ) ∣ u - 6 * w :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) (Int.gcd_dvd_right (u - 2 * w) (u - 6 * w))
    have hp4w : (p : ℤ) ∣ 4 * w := by
      have : 4 * w = (u - 2 * w) - (u - 6 * w) := by ring
      rw [this]; exact dvd_sub hpd1 hpd2
    have hp_ne2 : (p : ℤ) ≠ 2 := by
      intro h2p; rw [h2p] at hpd1
      rcases hu_odd with ⟨k, hk⟩; omega
    have hpw : (p : ℤ) ∣ w := by
      rcases hp.dvd_or_dvd hp4w with h4 | hw
      · exfalso
        have h2d : (p : ℤ) ∣ 2 := hp.dvd_of_dvd_pow (n := 2) (by
          simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using h4)
        have h2n : p ∣ 2 := by exact_mod_cast h2d
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2n
        have hge : 2 ≤ p := hp_nat.two_le
        have : p = 2 := by omega
        exact hp_ne2 (by exact_mod_cast this)
      · exact hw
    have hpu : (p : ℤ) ∣ u := by
      have : u = (u - 2 * w) + 2 * w := by ring
      rw [this]; exact dvd_add hpd1 (dvd_mul_of_dvd_right hpw 2)
    have hpv : (p : ℤ) ∣ v := hp.dvd_of_dvd_pow (n := 2) (by
      have : v ^ 2 = 3 * w ^ 2 + u * v - 2 * u * w := by linarith [h2]
      rw [this]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (dvd_pow hpw (by norm_num)) 3)
        (dvd_mul_of_dvd_left hpu v)) (by rw [mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpu w) 2))
    have hp1 : (p : ℤ) ∣ 1 := by
      rw [← h1]
      exact dvd_add (dvd_sub (dvd_sub (dvd_pow hpu (by norm_num))
        (dvd_mul_of_dvd_right (dvd_pow hpw (by norm_num)) 12))
        (by rw [mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpu v) 4))
        (by rw [mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpv w) 12)
    exact hp.not_isUnit (isUnit_of_dvd_one hp1)
  obtain ⟨s, x, y0, hs, hux, huy⟩ := int_eq_pm_sq_of_mul_eq_sq hprod hcop hz_ne
  have hsq : (2 * v - u) ^ 2 = (x * y0) ^ 2 := by
    rw [← hprod, hux, huy]; rcases hs with rfl | rfl <;> ring
  have hy_ex : ∃ y : ℤ, u - 6 * w = s * y ^ 2 ∧ s * (2 * v - u) = x * y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · rcases hs with rfl | rfl
      · exact ⟨y0, huy, by linarith⟩
      · exact ⟨-y0, by linarith [neg_sq y0], by linarith⟩
    · rcases hs with rfl | rfl
      · exact ⟨-y0, by linarith [neg_sq y0], by linarith⟩
      · exact ⟨y0, huy, by linarith⟩
  obtain ⟨y, huy', hxy_eq⟩ := hy_ex
  have hx_odd : Odd x := by
    rw [Int.odd_iff]; rcases hu_odd with ⟨k, hk⟩
    have hx2_odd : x ^ 2 % 2 = 1 := by rcases hs with rfl | rfl <;> omega
    by_contra hne
    obtain ⟨j, hj⟩ : 2 ∣ x := by omega
    rw [hj] at hx2_odd
    have : (2 * j) ^ 2 = 4 * j ^ 2 := by ring
    omega
  have hy_odd : Odd y := by
    rw [Int.odd_iff]; rcases hu_odd with ⟨k, hk⟩
    have hy2_odd : y ^ 2 % 2 = 1 := by rcases hs with rfl | rfl <;> omega
    by_contra hne
    obtain ⟨j, hj⟩ : 2 ∣ y := by omega
    rw [hj] at hy2_odd
    have : (2 * j) ^ 2 = 4 * j ^ 2 := by ring
    omega
  obtain ⟨m, hm⟩ : 2 ∣ x + y := by rcases hx_odd with ⟨a, ha⟩; rcases hy_odd with ⟨b, hb⟩; exact ⟨a + b + 1, by omega⟩
  obtain ⟨n, hn⟩ : 2 ∣ x - y := by rcases hx_odd with ⟨a, ha⟩; rcases hy_odd with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
  have hxw : x = m + n := by omega
  have hyw : y = m - n := by omega
  have hw_eq : s * w = m * n := by
    have h4 : 4 * (s * w) = s * (u - 2 * w) - s * (u - 6 * w) := by ring
    have hxy4 : x ^ 2 - y ^ 2 = 4 * (m * n) := by rw [hxw, hyw]; ring
    rw [hux, huy'] at h4
    rcases hs with rfl | rfl <;> (simp only [one_mul, neg_one_mul, neg_neg] at h4 ⊢; linarith)
  have hu_eq : s * u = m ^ 2 + 4 * m * n + n ^ 2 := by
    have hsu : s * u = s * (u - 2 * w) + 2 * (s * w) := by ring
    have hx2 : x ^ 2 = m ^ 2 + 2 * m * n + n ^ 2 := by rw [hxw]; ring
    rw [hux, hw_eq] at hsu
    rcases hs with rfl | rfl <;> (simp only [one_mul, neg_one_mul, neg_neg] at hsu ⊢; linarith)
  have hv_eq : s * v = m ^ 2 + 2 * m * n := by
    have : 2 * (s * v) = s * u + s * (2 * v - u) := by ring
    rw [hu_eq, hxy_eq, hxw, hyw] at this; linarith
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hquart : n ^ 4 - 6 * n ^ 2 * m ^ 2 - 4 * n * m ^ 3 - 3 * m ^ 4 = 1 := by
    have h1s : (s * u) ^ 2 - 12 * (s * w) ^ 2 - 4 * (s * u) * (s * v) +
        12 * (s * v) * (s * w) = 1 := by
      have : (s * u) ^ 2 - 12 * (s * w) ^ 2 - 4 * (s * u) * (s * v) +
          12 * (s * v) * (s * w) =
          s ^ 2 * (u ^ 2 - 12 * w ^ 2 - 4 * u * v + 12 * v * w) := by ring
      rw [this, hs2, h1, one_mul]
    rw [hu_eq, hv_eq, hw_eq] at h1s; linarith
  have hH_eq : 2 * H = 2 * (-2 * m ^ 4 + 2 * m ^ 3 * n + 6 * m ^ 2 * n ^ 2 + 2 * m * n ^ 3 + n ^ 4) := by
    have h0s : 2 * H = 2 * (s * u) ^ 2 - 12 * (s * u) * (s * w) - 6 * (s * v) ^ 2 +
        24 * (s * v) * (s * w) := by
      rw [h0]
      have : s ^ 2 = 1 := hs2
      linear_combination -(2 * u ^ 2 - 12 * u * w - 6 * v ^ 2 + 24 * v * w) * this
    rw [hu_eq, hv_eq, hw_eq] at h0s; linarith
  exact ⟨m, n, hquart, by linarith⟩

end ZMu

/-! ## The Quartic Ring `R₄ = ℤ[T]/(T⁴ - 6T² - 4T - 3)` -/

@[ext]
private structure R4Of (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq, Repr

namespace R4Of

variable {R : Type*} [CommRing R]

private instance : Zero (R4Of R) := ⟨⟨0, 0, 0, 0⟩⟩
private instance : One (R4Of R) := ⟨⟨1, 0, 0, 0⟩⟩
private instance : Add (R4Of R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
private instance : Neg (R4Of R) := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
private instance : Sub (R4Of R) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
private instance : Mul (R4Of R) := ⟨fun x y =>
  let p0 := x.a * y.a
  let p1 := x.a * y.b + x.b * y.a
  let p2 := x.a * y.c + x.b * y.b + x.c * y.a
  let p3 := x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a
  let p4 := x.b * y.d + x.c * y.c + x.d * y.b
  let p5 := x.c * y.d + x.d * y.c
  let p6 := x.d * y.d
  ⟨p0 + 3 * p4 + 18 * p6,
   p1 + 4 * p4 + 3 * p5 + 24 * p6,
   p2 + 6 * p4 + 4 * p5 + 39 * p6,
   p3 + 6 * p5 + 4 * p6⟩⟩
private instance : NatCast (R4Of R) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
private instance : IntCast (R4Of R) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩

@[simp] private lemma zero_a : (0 : R4Of R).a = 0 := rfl
@[simp] private lemma zero_b : (0 : R4Of R).b = 0 := rfl
@[simp] private lemma zero_c : (0 : R4Of R).c = 0 := rfl
@[simp] private lemma zero_d : (0 : R4Of R).d = 0 := rfl
@[simp] private lemma one_a : (1 : R4Of R).a = 1 := rfl
@[simp] private lemma one_b : (1 : R4Of R).b = 0 := rfl
@[simp] private lemma one_c : (1 : R4Of R).c = 0 := rfl
@[simp] private lemma one_d : (1 : R4Of R).d = 0 := rfl
@[simp] private lemma add_a (x y : R4Of R) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma add_b (x y : R4Of R) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma add_c (x y : R4Of R) : (x + y).c = x.c + y.c := rfl
@[simp] private lemma add_d (x y : R4Of R) : (x + y).d = x.d + y.d := rfl
@[simp] private lemma neg_a (x : R4Of R) : (-x).a = -x.a := rfl
@[simp] private lemma neg_b (x : R4Of R) : (-x).b = -x.b := rfl
@[simp] private lemma neg_c (x : R4Of R) : (-x).c = -x.c := rfl
@[simp] private lemma neg_d (x : R4Of R) : (-x).d = -x.d := rfl
@[simp] private lemma sub_a (x y : R4Of R) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma sub_b (x y : R4Of R) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma sub_c (x y : R4Of R) : (x - y).c = x.c - y.c := rfl
@[simp] private lemma sub_d (x y : R4Of R) : (x - y).d = x.d - y.d := rfl
@[simp] private lemma mul_a (x y : R4Of R) : (x * y).a =
    x.a * y.a + 3 * (x.b * y.d + x.c * y.c + x.d * y.b) + 18 * (x.d * y.d) := rfl
@[simp] private lemma mul_b (x y : R4Of R) : (x * y).b =
    (x.a * y.b + x.b * y.a) + 4 * (x.b * y.d + x.c * y.c + x.d * y.b) +
    3 * (x.c * y.d + x.d * y.c) + 24 * (x.d * y.d) := rfl
@[simp] private lemma mul_c (x y : R4Of R) : (x * y).c =
    (x.a * y.c + x.b * y.b + x.c * y.a) + 6 * (x.b * y.d + x.c * y.c + x.d * y.b) +
    4 * (x.c * y.d + x.d * y.c) + 39 * (x.d * y.d) := rfl
@[simp] private lemma mul_d (x y : R4Of R) : (x * y).d =
    (x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a) +
    6 * (x.c * y.d + x.d * y.c) + 4 * (x.d * y.d) := rfl
@[simp] private lemma ofNat_a (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R4Of R).a = OfNat.ofNat n := rfl
@[simp] private lemma ofNat_b (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R4Of R).b = 0 := rfl
@[simp] private lemma ofNat_c (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R4Of R).c = 0 := rfl
@[simp] private lemma ofNat_d (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : R4Of R).d = 0 := rfl
@[simp] private lemma natCast_a (n : ℕ) : (n : R4Of R).a = n := rfl
@[simp] private lemma natCast_b (n : ℕ) : (n : R4Of R).b = 0 := rfl
@[simp] private lemma natCast_c (n : ℕ) : (n : R4Of R).c = 0 := rfl
@[simp] private lemma natCast_d (n : ℕ) : (n : R4Of R).d = 0 := rfl
@[simp] private lemma intCast_a (n : ℤ) : (n : R4Of R).a = n := rfl
@[simp] private lemma intCast_b (n : ℤ) : (n : R4Of R).b = 0 := rfl
@[simp] private lemma intCast_c (n : ℤ) : (n : R4Of R).c = 0 := rfl
@[simp] private lemma intCast_d (n : ℤ) : (n : R4Of R).d = 0 := rfl

private instance : CommRing (R4Of R) where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp <;> ring
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

private def mapHom {S : Type*} [CommRing S] (f : R →+* S) : R4Of R →+* R4Of S where
  toFun x := ⟨f x.a, f x.b, f x.c, f x.d⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [map_add, map_mul, map_ofNat]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private def evalHom {S : Type*} [CommRing S] (f : R →+* S) (r : S)
    (hr : r ^ 4 = 6 * r ^ 2 + 4 * r + 3) : R4Of R →+* S where
  toFun x := f x.a + f x.b * r + f x.c * r ^ 2 + f x.d * r ^ 3
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_a, mul_b, mul_c, mul_d, map_add, map_mul, map_ofNat]
    linear_combination
      (-(f x.b * f y.d + f x.c * f y.c + f x.d * f y.b) -
       (f x.c * f y.d + f x.d * f y.c) * r -
       f x.d * f y.d * (r ^ 2 + 6)) * hr
  map_zero' := by simp
  map_add' x y := by simp only [add_a, add_b, add_c, add_d, map_add]; ring

end R4Of

private abbrev R4 := R4Of ℤ

namespace R4

private def U : R4 := ⟨7, 1, -1, 0⟩
private def Ui : R4 := ⟨7, 6, 11, -5⟩
private def V : R4 := ⟨1, 2, 3, 1⟩
private def Vi : R4 := ⟨-5, -1, 1, 0⟩
private def A : R4 := ⟨13, 12, 22, -10⟩
private def Ai : R4 := ⟨1, 4, 6, 2⟩
private def B : R4 := ⟨7, 6, 11, -5⟩
private def C : R4 := ⟨4, 4, 7, -2⟩
private def Ci : R4 := ⟨-38, -16, 5, 2⟩

private def UUnit : R4ˣ := ⟨U, Ui, by ext <;> decide, by ext <;> decide⟩
private def VUnit : R4ˣ := ⟨V, Vi, by ext <;> decide, by ext <;> decide⟩
private def AUnit : R4ˣ := ⟨A, Ai, by ext <;> decide, by ext <;> decide⟩
private def BUnit : R4ˣ := ⟨B, U, by ext <;> decide, by ext <;> decide⟩
private def CUnit : R4ˣ := ⟨C, Ci, by ext <;> decide, by ext <;> decide⟩

private lemma B_sq_eq_AC : BUnit ^ 2 = AUnit * CUnit := Units.ext (by ext <;> decide)
private lemma U_eq_Binv : UUnit = BUnit⁻¹ := Units.ext (by ext <;> decide)
private lemma V_eq_CBinv : VUnit = CUnit * BUnit⁻¹ := Units.ext (by ext <;> decide)

/-! ### Left-multiplication matrix, determinant norm, and adjugate unit criterion -/

private def col (x : R4) : Fin 4 → ℤ
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d

private def basisVec : Fin 4 → R4
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩

private def mulMat (x : R4) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => col (x * basisVec j) i

private def norm (x : R4) : ℤ := (mulMat x).det

private theorem isUnit_of_norm_eq_one {x : R4} (hx : norm x = 1) : IsUnit x := by
  let M := mulMat x
  let y : R4 := ⟨M.adjugate 0 0, M.adjugate 1 0, M.adjugate 2 0, M.adjugate 3 0⟩
  have hxy : x * y = 1 := by
    have hmat : M * M.adjugate = 1 := by rw [Matrix.mul_adjugate, show M.det = 1 from hx]; simp
    have hcoord : ∀ i : Fin 4, col (x * y) i = (M * M.adjugate) i 0 := by
      intro i
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      fin_cases i <;> simp [M, mulMat, col, basisVec, y] <;> ring
    ext
    · simpa [col, hmat] using hcoord 0
    · simpa [col, hmat] using hcoord 1
    · simpa [col, hmat] using hcoord 2
    · simpa [col, hmat] using hcoord 3
  exact IsUnit.of_mul_eq_one y hxy

private def det3 (m00 m01 m02 m10 m11 m12 m20 m21 m22 : ℤ) : ℤ :=
  m00 * (m11 * m22 - m12 * m21) - m01 * (m10 * m22 - m12 * m20) + m02 * (m10 * m21 - m11 * m20)

private def normFast (a b c d : ℤ) : ℤ :=
  let m00 := a;         let m01 := 3 * d;            let m02 := 3 * c;             let m03 := 3 * b + 18 * d
  let m10 := b;         let m11 := a + 4 * d;        let m12 := 4 * c + 3 * d;     let m13 := 4 * b + 3 * c + 24 * d
  let m20 := c;         let m21 := b + 6 * d;        let m22 := a + 6 * c + 4 * d; let m23 := 6 * b + 4 * c + 39 * d
  let m30 := d;         let m31 := c;                let m32 := b + 6 * d;         let m33 := a + 6 * c + 4 * d
  m00 * det3 m11 m12 m13 m21 m22 m23 m31 m32 m33
  - m01 * det3 m10 m12 m13 m20 m22 m23 m30 m32 m33
  + m02 * det3 m10 m11 m13 m20 m21 m23 m30 m31 m33
  - m03 * det3 m10 m11 m12 m20 m21 m22 m30 m31 m32

private theorem norm_eq_normFast (x : R4) : norm x = normFast x.a x.b x.c x.d := by
  unfold norm normFast det3
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
             pow_zero, pow_succ, one_mul, neg_mul, mul_one,
             Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
             Matrix.det_fin_three, mulMat, col, basisVec,
             R4Of.mul_a, R4Of.mul_b, R4Of.mul_c, R4Of.mul_d]
  dsimp [Fin.succAbove]
  ring

private lemma norm_linear (n m : ℤ) :
    norm ⟨n, -m, 0, 0⟩ = n ^ 4 - 6 * n ^ 2 * m ^ 2 - 4 * n * m ^ 3 - 3 * m ^ 4 := by
  rw [norm_eq_normFast]; unfold normFast det3; ring

/-! ### Real and complex roots of `f(T) = T⁴ - 6T² - 4T - 3` and Vandermonde norm identity -/

private lemma exists_r1 : ∃ r : ℝ, -2.1908 < r ∧ r < -2.1907 ∧ r ^ 4 = 6 * r ^ 2 + 4 * r + 3 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 4 - 6 * x ^ 2 - 4 * x - 3)
      (Set.Icc (-2.1908 : ℝ) (-2.1907)) := by fun_prop
  have hlo : (0 : ℝ) < (-2.1908 : ℝ) ^ 4 - 6 * (-2.1908) ^ 2 - 4 * (-2.1908) - 3 := by norm_num
  have hhi : (-2.1907 : ℝ) ^ 4 - 6 * (-2.1907) ^ 2 - 4 * (-2.1907) - 3 < 0 := by norm_num
  obtain ⟨r, hr, hv⟩ := intermediate_value_Icc' (by norm_num : (-2.1908 : ℝ) ≤ -2.1907)
    hcont ⟨hhi.le, hlo.le⟩
  refine ⟨r, ?_, ?_, by linarith⟩
  · rcases eq_or_lt_of_le hr.1 with rfl | h
    · linarith
    · exact h
  · rcases eq_or_lt_of_le hr.2 with rfl | h
    · linarith
    · exact h

private lemma exists_r2 : ∃ r : ℝ, 2.7954 < r ∧ r < 2.7955 ∧ r ^ 4 = 6 * r ^ 2 + 4 * r + 3 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 4 - 6 * x ^ 2 - 4 * x - 3)
      (Set.Icc (2.7954 : ℝ) 2.7955) := by fun_prop
  have hlo : (2.7954 : ℝ) ^ 4 - 6 * (2.7954) ^ 2 - 4 * (2.7954) - 3 < 0 := by norm_num
  have hhi : (0 : ℝ) < (2.7955 : ℝ) ^ 4 - 6 * (2.7955) ^ 2 - 4 * (2.7955) - 3 := by norm_num
  obtain ⟨r, hr, hv⟩ := intermediate_value_Icc (by norm_num : (2.7954 : ℝ) ≤ 2.7955)
    hcont ⟨hlo.le, hhi.le⟩
  refine ⟨r, ?_, ?_, by linarith⟩
  · rcases eq_or_lt_of_le hr.1 with rfl | h
    · linarith
    · exact h
  · rcases eq_or_lt_of_le hr.2 with rfl | h
    · linarith
    · exact h

private noncomputable def r1 : ℝ := Classical.choose exists_r1
private lemma r1_lo : (-2.1908 : ℝ) < r1 := (Classical.choose_spec exists_r1).1
private lemma r1_hi : r1 < (-2.1907 : ℝ) := (Classical.choose_spec exists_r1).2.1
private lemma r1_root : r1 ^ 4 = 6 * r1 ^ 2 + 4 * r1 + 3 := (Classical.choose_spec exists_r1).2.2

private noncomputable def r2 : ℝ := Classical.choose exists_r2
private lemma r2_lo : (2.7954 : ℝ) < r2 := (Classical.choose_spec exists_r2).1
private lemma r2_hi : r2 < (2.7955 : ℝ) := (Classical.choose_spec exists_r2).2.1
private lemma r2_root : r2 ^ 4 = 6 * r2 ^ 2 + 4 * r2 + 3 := (Classical.choose_spec exists_r2).2.2

private noncomputable def cRe : ℝ := -(r1 + r2) / 2
private lemma cRe_lo : (-0.3024 : ℝ) < cRe := by dsimp [cRe]; linarith [r1_hi, r2_hi]
private lemma cRe_hi : cRe < (-0.3023 : ℝ) := by dsimp [cRe]; linarith [r1_lo, r2_lo]

private lemma q_vieta_prod : r1 * r2 * (r1 ^ 2 + r1 * r2 + r2 ^ 2 - 6) = -3 := by
  have hdiff : (r1 - r2) * (r1 * r2 * (r1 ^ 2 + r1 * r2 + r2 ^ 2 - 6) + 3) = 0 := by
    linear_combination r2 * r1_root - r1 * r2_root
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · linarith [r1_hi, r2_lo]
  · linarith

private lemma q_vieta_sum : r1 ^ 2 + r1 * r2 + r2 ^ 2 - 6 = 3 / (-r1 * r2) := by
  have hne1 : r1 ≠ 0 := by linarith [r1_hi]
  have hne2 : r2 ≠ 0 := by linarith [r2_lo]
  field_simp [hne1, hne2]; linear_combination q_vieta_prod

private lemma cIm_sq_bounds :
    (0.6311 : ℝ) ^ 2 < 3 / (-r1 * r2) - cRe ^ 2 ∧ 3 / (-r1 * r2) - cRe ^ 2 < (0.6313 : ℝ) ^ 2 := by
  have hden_pos : 0 < -r1 * r2 := by nlinarith [r1_hi, r2_lo]
  have hden_lo : (2.1907 * 2.7954 : ℝ) < -r1 * r2 := by nlinarith [r1_hi, r2_lo]
  have hden_hi : -r1 * r2 < (2.1908 * 2.7955 : ℝ) := by
    have h1 : -r1 < 2.1908 := by linarith [r1_lo]
    have h10 : 0 < -r1 := by linarith [r1_hi]
    have h20 : 0 < r2 := by linarith [r2_lo]
    nlinarith [r2_hi]
  have hcRe_sq_hi : cRe ^ 2 < (0.3024 : ℝ) ^ 2 := by nlinarith [cRe_lo, cRe_hi]
  have hcRe_sq_lo : (0.3023 : ℝ) ^ 2 < cRe ^ 2 := by nlinarith [cRe_lo, cRe_hi]
  constructor
  · have : (3 : ℝ) / (2.1908 * 2.7955) < 3 / (-r1 * r2) :=
      div_lt_div_of_pos_left (by norm_num) hden_pos hden_hi
    nlinarith
  · have : 3 / (-r1 * r2) < (3 : ℝ) / (2.1907 * 2.7954) :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hden_lo
    nlinarith

private noncomputable def cIm : ℝ := Real.sqrt (3 / (-r1 * r2) - cRe ^ 2)
private lemma cIm_sq : cIm ^ 2 = 3 / (-r1 * r2) - cRe ^ 2 :=
  Real.sq_sqrt (le_trans (sq_nonneg _) cIm_sq_bounds.1.le)
private lemma cIm_lo : (0.6311 : ℝ) < cIm := by
  have h0 : 0 ≤ cIm := Real.sqrt_nonneg _
  nlinarith [cIm_sq, cIm_sq_bounds.1]
private lemma cIm_hi : cIm < (0.6313 : ℝ) := by
  have h0 : 0 ≤ cIm := Real.sqrt_nonneg _
  nlinarith [cIm_sq, cIm_sq_bounds.2]

private noncomputable def cRoot : ℂ := ⟨cRe, cIm⟩
private noncomputable def cConj : ℂ := ⟨cRe, -cIm⟩

private lemma cRoot_quad : cRoot ^ 2 - (2 * cRe : ℂ) * cRoot + ((cRe ^ 2 + cIm ^ 2 : ℝ) : ℂ) = 0 := by
  apply Complex.ext <;> simp [cRoot, sq] <;> ring

private lemma quartic_factor_C (z : ℂ) :
    z ^ 4 - 6 * z ^ 2 - 4 * z - 3 =
      (z - r1) * (z - r2) * (z - cRoot) * (z - cConj) := by
  have hprod_eq : (z - cRoot) * (z - cConj) =
      z ^ 2 + ((r1 + r2 : ℝ) : ℂ) * z + ((r1 ^ 2 + r1 * r2 + r2 ^ 2 - 6 : ℝ) : ℂ) := by
    have hsum : cRe + cRe = -(r1 + r2) := by dsimp [cRe]; ring
    have hpc : cRe ^ 2 + cIm ^ 2 = r1 ^ 2 + r1 * r2 + r2 ^ 2 - 6 := by
      rw [cIm_sq, ← q_vieta_sum]; ring
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
                 Complex.ofReal_im, cRoot, cConj, sq, Complex.sub_im]
      linear_combination -z.re * hsum + hpc
    · simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
                 Complex.ofReal_im, cRoot, cConj, sq, Complex.sub_re]
      linear_combination -z.im * hsum
  rw [show (z - (r1 : ℂ)) * (z - (r2 : ℂ)) * (z - cRoot) * (z - cConj) =
      (z - (r1 : ℂ)) * (z - (r2 : ℂ)) * ((z - cRoot) * (z - cConj)) by ring, hprod_eq]
  have hS : r1 ^ 3 + r1 ^ 2 * r2 + r1 * r2 ^ 2 + r2 ^ 3 - 6 * (r1 + r2) = 4 := by
    have hdiff : (r1 - r2) * (r1 ^ 3 + r1 ^ 2 * r2 + r1 * r2 ^ 2 + r2 ^ 3 - 6 * (r1 + r2) - 4) = 0 := by
      linear_combination r1_root - r2_root
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · linarith [r1_hi, r2_lo]
    · linarith
  have hP : r1 * r2 * (r1 ^ 2 + r1 * r2 + r2 ^ 2 - 6) = -3 := q_vieta_prod
  have hS_C : ((r1 ^ 3 + r1 ^ 2 * r2 + r1 * r2 ^ 2 + r2 ^ 3 - 6 * (r1 + r2) : ℝ) : ℂ) = 4 := by
    rw [hS]; norm_num
  have hP_C : ((r1 * r2 * (r1 ^ 2 + r1 * r2 + r2 ^ 2 - 6) : ℝ) : ℂ) = -3 := by
    rw [hP]; norm_num
  push_cast at hS_C hP_C ⊢
  linear_combination z * hS_C - hP_C

private lemma cRoot_root : cRoot ^ 4 = 6 * cRoot ^ 2 + 4 * cRoot + 3 := by
  have h := quartic_factor_C cRoot; simp only [sub_self, mul_zero] at h
  linear_combination h

private lemma cConj_root : cConj ^ 4 = 6 * cConj ^ 2 + 4 * cConj + 3 := by
  have h := quartic_factor_C cConj; simp only [sub_self, mul_zero] at h
  linear_combination h

private noncomputable def evalR1 : R4 →+* ℝ := R4Of.evalHom (Int.castRingHom ℝ) r1 r1_root
private noncomputable def evalR2 : R4 →+* ℝ := R4Of.evalHom (Int.castRingHom ℝ) r2 r2_root
private noncomputable def evalC : R4 →+* ℂ := R4Of.evalHom (Int.castRingHom ℂ) cRoot cRoot_root

private noncomputable def rootVec : Fin 4 → ℂ := ![(r1 : ℂ), (r2 : ℂ), cRoot, cConj]

private lemma rootVec_injective : Function.Injective rootVec := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have hre := congrArg Complex.re hij
    have him := congrArg Complex.im hij
    change _ = _ at hre him
    simp [rootVec, cRoot, cConj] at hre him
    linarith [r1_hi, r2_lo, cIm_lo]

private theorem norm_eq_prod_roots (x : R4) :
    (norm x : ℝ) = evalR1 x * evalR2 x * ((evalC x).re ^ 2 + (evalC x).im ^ 2) := by
  have hC : (norm x : ℂ) =
      R4Of.evalHom (Int.castRingHom ℂ) (r1 : ℂ) (by exact_mod_cast r1_root) x *
      R4Of.evalHom (Int.castRingHom ℂ) (r2 : ℂ) (by exact_mod_cast r2_root) x *
      R4Of.evalHom (Int.castRingHom ℂ) cRoot cRoot_root x *
      R4Of.evalHom (Int.castRingHom ℂ) cConj cConj_root x := by
    let Vm : Matrix (Fin 4) (Fin 4) ℂ := (Matrix.vandermonde rootVec).transpose
    let M : Matrix (Fin 4) (Fin 4) ℂ := (mulMat x).map (Int.castRingHom ℂ)
    let ev : Fin 4 → ℂ := fun i =>
      x.a + x.b * rootVec i + x.c * (rootVec i) ^ 2 + x.d * (rootVec i) ^ 3
    have hVMD : (Matrix.vandermonde rootVec) * M = Matrix.diagonal ev * Matrix.vandermonde rootVec := by
      ext i j
      rw [Matrix.mul_apply, Matrix.diagonal_mul, Fin.sum_univ_four]
      have hroot : (rootVec i) ^ 4 = 6 * (rootVec i) ^ 2 + 4 * rootVec i + 3 := by
        fin_cases i
        · have : (r1 : ℂ) ^ 4 = 6 * (r1 : ℂ) ^ 2 + 4 * (r1 : ℂ) + 3 := by exact_mod_cast r1_root
          exact this
        · have : (r2 : ℂ) ^ 4 = 6 * (r2 : ℂ) ^ 2 + 4 * (r2 : ℂ) + 3 := by exact_mod_cast r2_root
          exact this
        · exact cRoot_root
        · exact cConj_root
      fin_cases j <;>
        simp only [Matrix.vandermonde_apply, M, Matrix.map_apply, mulMat, col, basisVec,
                   ev, R4Of.mul_a, R4Of.mul_b, R4Of.mul_c, R4Of.mul_d,
                   Fin.val_zero, Fin.val_one, Fin.val_two,
                   show (3 : Fin 4).val = 3 from rfl,
                   pow_zero, pow_one, mul_zero, mul_one, one_mul,
                   add_zero, zero_add, map_add, map_mul, map_ofNat]
      · simp; ring
      · simp; linear_combination -(x.d : ℂ) * hroot
      · simp; linear_combination (-(x.c : ℂ) - (x.d : ℂ) * rootVec i) * hroot
      · simp; linear_combination (-(x.b : ℂ) - (x.c : ℂ) * rootVec i -
          (x.d : ℂ) * ((rootVec i) ^ 2 + 6)) * hroot
    have hdetV : (Matrix.vandermonde rootVec).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun heq => ?_
      have := rootVec_injective heq
      have hjlt : i < j := (Finset.mem_Ioi.mp hj)
      omega
    have hdet_eq := congrArg Matrix.det hVMD
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet_eq
    have hMdet : M.det = (norm x : ℂ) := by
      change ((Int.castRingHom ℂ).mapMatrix (mulMat x)).det = (Int.castRingHom ℂ) (mulMat x).det
      rw [← RingHom.map_det]
    have hprod : (norm x : ℂ) = ∏ i : Fin 4, ev i := by
      rw [← hMdet]
      apply mul_left_cancel₀ hdetV
      rw [hdet_eq, mul_comm]
    rw [hprod, Fin.prod_univ_four]
    rfl
  have hconj : R4Of.evalHom (Int.castRingHom ℂ) cConj cConj_root x = star (evalC x) := by
    have hstar_r : star cRoot = cConj := by apply Complex.ext <;> simp [cRoot, cConj]
    change (x.a : ℂ) + x.b * cConj + x.c * cConj ^ 2 + x.d * cConj ^ 3 =
      star ((x.a : ℂ) + x.b * cRoot + x.c * cRoot ^ 2 + x.d * cRoot ^ 3)
    rw [← hstar_r]; simp
  have hre := congrArg Complex.re hC
  rw [Complex.intCast_re, hconj] at hre
  have hmul_conj : evalC x * star (evalC x) = (((evalC x).re ^ 2 + (evalC x).im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]; ring
  have hC_eval : (R4Of.evalHom (Int.castRingHom ℂ) cRoot cRoot_root x) = evalC x := rfl
  rw [hC_eval, mul_assoc _ (evalC x), hmul_conj] at hre
  have hr1C : R4Of.evalHom (Int.castRingHom ℂ) (r1 : ℂ) (by exact_mod_cast r1_root) x =
      (evalR1 x : ℂ) := by
    simp [R4Of.evalHom, evalR1]
  have hr2C : R4Of.evalHom (Int.castRingHom ℂ) (r2 : ℂ) (by exact_mod_cast r2_root) x =
      (evalR2 x : ℂ) := by
    simp [R4Of.evalHom, evalR2]
  rw [hr1C, hr2C] at hre
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  exact hre

private lemma norm_mul (x y : R4) : norm (x * y) = norm x * norm y := by
  have hR : (norm (x * y) : ℝ) = (norm x : ℝ) * (norm y : ℝ) := by
    rw [norm_eq_prod_roots, norm_eq_prod_roots, norm_eq_prod_roots, map_mul, map_mul, map_mul]
    have hc : (evalC x * evalC y).re ^ 2 + (evalC x * evalC y).im ^ 2 =
        ((evalC x).re ^ 2 + (evalC x).im ^ 2) * ((evalC y).re ^ 2 + (evalC y).im ^ 2) := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hc]; ring
  exact_mod_cast hR

private lemma norm_one : norm 1 = 1 := by
  have hR : (norm 1 : ℝ) = 1 := by rw [norm_eq_prod_roots]; simp
  exact_mod_cast hR

/-! ### Lagrange interpolation coefficient bounds for reduced units -/

private lemma poly_eq_zero_of_four_roots {a0 a1 a2 a3 : ℂ} {z : Fin 4 → ℂ}
    (hinj : Function.Injective z)
    (heval : ∀ i : Fin 4, a0 + a1 * z i + a2 * (z i) ^ 2 + a3 * (z i) ^ 3 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  let p : ℂ[X] := Polynomial.C a0 + Polynomial.C a1 * X + Polynomial.C a2 * X ^ 2 + Polynomial.C a3 * X ^ 3
  have hroots : ∀ i : Fin 4, p.eval (z i) = 0 := by
    intro i; simpa [p] using heval i
  have hdeg : p.natDegree ≤ 3 := by
    have h1 : (Polynomial.C a0 + Polynomial.C a1 * X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le a1 X) (by simp)
    have h2 : (Polynomial.C a2 * X ^ 2).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_C_mul_le a2 (X ^ 2)) (by simp)
    have h3 : (Polynomial.C a3 * X ^ 3).natDegree ≤ 3 :=
      le_trans (Polynomial.natDegree_C_mul_le a3 (X ^ 3)) (by simp)
    have h12 : (Polynomial.C a0 + Polynomial.C a1 * X + Polynomial.C a2 * X ^ 2).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) h2)
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) h3)
  have hp0 : p = 0 := by
    by_contra hne
    have hcard : 4 ≤ p.roots.toFinset.card := by
      have hsub : Finset.univ.image z ⊆ p.roots.toFinset := by
        intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hroots i))
      calc 4 = (Finset.univ : Finset (Fin 4)).card := by simp
        _ = (Finset.univ.image z).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    have hle : p.roots.toFinset.card ≤ p.natDegree :=
      le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [p] using congrArg (fun q : ℂ[X] => q.coeff 0) hp0
  · simpa [p] using congrArg (fun q : ℂ[X] => q.coeff 1) hp0
  · simpa [p] using congrArg (fun q : ℂ[X] => q.coeff 2) hp0
  · simpa [p] using congrArg (fun q : ℂ[X] => q.coeff 3) hp0

private theorem lagrange_coeffs_quartic (x : R4) :
    let fp (z : ℂ) := 4 * z ^ 3 - 12 * z - 4
    let ev (z : ℂ) := (x.a : ℂ) + x.b * z + x.c * z ^ 2 + x.d * z ^ 3
    (x.a : ℂ) = ∑ i : Fin 4, ev (rootVec i) * (3 / rootVec i) / fp (rootVec i) ∧
    (x.b : ℂ) = ∑ i : Fin 4, ev (rootVec i) * ((rootVec i) ^ 2 - 6) / fp (rootVec i) ∧
    (x.c : ℂ) = ∑ i : Fin 4, ev (rootVec i) * rootVec i / fp (rootVec i) ∧
    (x.d : ℂ) = ∑ i : Fin 4, ev (rootVec i) / fp (rootVec i) := by
  intro fp ev
  have hroot : ∀ i : Fin 4, (rootVec i) ^ 4 = 6 * (rootVec i) ^ 2 + 4 * rootVec i + 3 := by
    intro i; fin_cases i
    · have : (r1 : ℂ) ^ 4 = 6 * (r1 : ℂ) ^ 2 + 4 * (r1 : ℂ) + 3 := by exact_mod_cast r1_root
      exact this
    · have : (r2 : ℂ) ^ 4 = 6 * (r2 : ℂ) ^ 2 + 4 * (r2 : ℂ) + 3 := by exact_mod_cast r2_root
      exact this
    · exact cRoot_root
    · exact cConj_root
  have hne0 : ∀ i : Fin 4, rootVec i ≠ 0 := by
    intro i hi; have h := hroot i; rw [hi] at h; norm_num at h
  have hfp_eq : ∀ i : Fin 4, fp (rootVec i) = ∏ j ∈ Finset.univ.erase i, (rootVec i - rootVec j) := by
    intro i
    have hfac : ∀ z : ℂ, (z - rootVec i) * (z ^ 3 + rootVec i * z ^ 2 +
        ((rootVec i) ^ 2 - 6) * z + 3 / rootVec i) = z ^ 4 - 6 * z ^ 2 - 4 * z - 3 := by
      intro z; field_simp [hne0 i]; linear_combination -z * hroot i
    have hprod_eq : ∀ z : ℂ, z ^ 4 - 6 * z ^ 2 - 4 * z - 3 =
        ∏ j : Fin 4, (z - rootVec j) := by
      intro z; rw [quartic_factor_C z, Fin.prod_univ_four]
      simp [rootVec]
    have hq_eq : ∀ z : ℂ, z ^ 3 + rootVec i * z ^ 2 + ((rootVec i) ^ 2 - 6) * z + 3 / rootVec i =
        ∏ j ∈ Finset.univ.erase i, (z - rootVec j) := by
      intro z
      by_cases hzi : z = rootVec i
      ·
        have hpeq : (X ^ 3 + Polynomial.C (rootVec i) * X ^ 2 + Polynomial.C ((rootVec i) ^ 2 - 6) * X +
            Polynomial.C (3 / rootVec i) : ℂ[X]) = ∏ j ∈ Finset.univ.erase i, (X - Polynomial.C (rootVec j)) := by
          apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (rootVec i))
          apply Polynomial.funext; intro w
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
                     Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X_pow,
                     Polynomial.eval_prod]
          rw [hfac w, hprod_eq w, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simpa [Polynomial.eval_prod] using congrArg (Polynomial.eval z) hpeq
      · apply mul_left_cancel₀ (sub_ne_zero.mpr hzi)
        rw [hfac z, hprod_eq z, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hev := hq_eq (rootVec i)
    have hlhs : (rootVec i) ^ 3 + rootVec i * (rootVec i) ^ 2 +
        ((rootVec i) ^ 2 - 6) * rootVec i + 3 / rootVec i = fp (rootVec i) := by
      dsimp [fp]; field_simp [hne0 i]; linear_combination -hroot i
    rwa [hlhs] at hev
  have hfp_ne : ∀ i : Fin 4, fp (rootVec i) ≠ 0 := by
    intro i; rw [hfp_eq i]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun heq => ?_
    exact (Finset.mem_erase.mp hj).1 (rootVec_injective heq).symm
  let c0 : ℂ := ∑ i : Fin 4, ev (rootVec i) * (3 / rootVec i) / fp (rootVec i)
  let c1 : ℂ := ∑ i : Fin 4, ev (rootVec i) * ((rootVec i) ^ 2 - 6) / fp (rootVec i)
  let c2 : ℂ := ∑ i : Fin 4, ev (rootVec i) * rootVec i / fp (rootVec i)
  let c3 : ℂ := ∑ i : Fin 4, ev (rootVec i) / fp (rootVec i)
  have hzero := poly_eq_zero_of_four_roots (a0 := (x.a : ℂ) - c0) (a1 := (x.b : ℂ) - c1)
    (a2 := (x.c : ℂ) - c2) (a3 := (x.d : ℂ) - c3) rootVec_injective fun k => by
    have hsum : c0 + c1 * rootVec k + c2 * (rootVec k) ^ 2 + c3 * (rootVec k) ^ 3 =
        ∑ i : Fin 4, ev (rootVec i) *
          ((rootVec k) ^ 3 + rootVec i * (rootVec k) ^ 2 +
           ((rootVec i) ^ 2 - 6) * rootVec k + 3 / rootVec i) / fp (rootVec i) := by
      dsimp [c0, c1, c2, c3]
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hdelta : ∀ i : Fin 4,
        ((rootVec k) ^ 3 + rootVec i * (rootVec k) ^ 2 +
          ((rootVec i) ^ 2 - 6) * rootVec k + 3 / rootVec i) / fp (rootVec i) =
        if i = k then 1 else 0 := by
      intro i
      by_cases hik : i = k
      · subst hik
        have : (rootVec i) ^ 3 + rootVec i * (rootVec i) ^ 2 +
            ((rootVec i) ^ 2 - 6) * rootVec i + 3 / rootVec i = fp (rootVec i) := by
          dsimp [fp]; field_simp [hne0 i]; linear_combination -hroot i
        rw [ite_eq_left rfl, this, div_self (hfp_ne i)]
      · rw [ite_eq_right hik]
        have hfac : (rootVec k - rootVec i) *
            ((rootVec k) ^ 3 + rootVec i * (rootVec k) ^ 2 +
              ((rootVec i) ^ 2 - 6) * rootVec k + 3 / rootVec i) = 0 := by
          field_simp [hne0 i]; linear_combination rootVec i * hroot k - rootVec k * hroot i
        have hnum : (rootVec k) ^ 3 + rootVec i * (rootVec k) ^ 2 +
            ((rootVec i) ^ 2 - 6) * rootVec k + 3 / rootVec i = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (fun h => hik (rootVec_injective h).symm))
        rw [hnum, zero_div]
    have hsum' : c0 + c1 * rootVec k + c2 * (rootVec k) ^ 2 + c3 * (rootVec k) ^ 3 = ev (rootVec k) := by
      rw [hsum]
      calc ∑ i : Fin 4, ev (rootVec i) *
            ((rootVec k) ^ 3 + rootVec i * (rootVec k) ^ 2 +
              ((rootVec i) ^ 2 - 6) * rootVec k + 3 / rootVec i) / fp (rootVec i)
          = ∑ i : Fin 4, ev (rootVec i) * (if i = k then 1 else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_div_assoc, hdelta i]
        _ = ev (rootVec k) := by simp
    change ((x.a : ℂ) - c0) + ((x.b : ℂ) - c1) * rootVec k + ((x.c : ℂ) - c2) * (rootVec k) ^ 2 +
      ((x.d : ℂ) - c3) * (rootVec k) ^ 3 = 0
    have hevk : (x.a : ℂ) + (x.b : ℂ) * rootVec k + (x.c : ℂ) * (rootVec k) ^ 2 +
        (x.d : ℂ) * (rootVec k) ^ 3 = ev (rootVec k) := rfl
    linear_combination hevk - hsum'
  exact ⟨sub_eq_zero.mp hzero.1, sub_eq_zero.mp hzero.2.1,
         sub_eq_zero.mp hzero.2.2.1, sub_eq_zero.mp hzero.2.2.2⟩

private lemma fp_bounds :
    (19 : ℝ) < ‖4 * (r1 : ℂ) ^ 3 - 12 * (r1 : ℂ) - 4‖ ∧
    (49 : ℝ) < ‖4 * (r2 : ℂ) ^ 3 - 12 * (r2 : ℂ) - 4‖ ∧
    (7.8 : ℝ) < ‖4 * cRoot ^ 3 - 12 * cRoot - 4‖ := by
  refine ⟨?_, ?_, ?_⟩
  · have h : (4 * (r1 : ℂ) ^ 3 - 12 * (r1 : ℂ) - 4) = ((4 * r1 ^ 3 - 12 * r1 - 4 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs]
    have hbd : 4 * r1 ^ 3 - 12 * r1 - 4 < -19 := by
      have hsq1 : r1 ^ 2 > 2.1907 ^ 2 := by nlinarith [r1_hi, r1_lo]
      have : r1 * r1 ^ 2 < -2.1907 * 2.1907 ^ 2 := by nlinarith [r1_hi, r1_lo]
      nlinarith [r1_lo, r1_hi]
    rw [abs_of_neg (by linarith)]; linarith
  · have h : (4 * (r2 : ℂ) ^ 3 - 12 * (r2 : ℂ) - 4) = ((4 * r2 ^ 3 - 12 * r2 - 4 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs]
    have hbd : 49 < 4 * r2 ^ 3 - 12 * r2 - 4 := by
      have hsq2 : 2.7954 ^ 2 < r2 ^ 2 := by nlinarith [r2_lo, r2_hi]
      have : 2.7954 ^ 3 < r2 ^ 3 := by nlinarith [r2_lo]
      nlinarith [r2_lo, r2_hi]
    rw [abs_of_pos (by linarith)]; linarith
  · have hfac : 4 * cRoot ^ 3 - 12 * cRoot - 4 =
        (cRoot - r1) * (cRoot - r2) * (cRoot - cConj) := by
      have hp : (X ^ 4 - Polynomial.C 6 * X ^ 2 - Polynomial.C 4 * X - Polynomial.C 3 : ℂ[X]) =
          (X - Polynomial.C (r1 : ℂ)) * (X - Polynomial.C (r2 : ℂ)) * (X - Polynomial.C cRoot) * (X - Polynomial.C cConj) := by
        apply Polynomial.funext; intro z; simpa using quartic_factor_C z
      have hd := congrArg Polynomial.derivative hp
      have hev := congrArg (Polynomial.eval cRoot) hd
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_pow,
                 Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_sub,
                 Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                 Polynomial.eval_X, Polynomial.eval_C, mul_zero, zero_mul, add_zero, zero_add,
                 sub_self, sub_zero, mul_one, one_mul] at hev
      linear_combination hev
    rw [hfac, _root_.norm_mul, _root_.norm_mul]
    have h1 : (1.99 : ℝ) < ‖cRoot - (r1 : ℂ)‖ := by
      have : (1.99 : ℝ) ^ 2 < ‖cRoot - (r1 : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
                   cRoot, sub_zero]
        nlinarith only [cRe_lo, r1_hi, cIm_lo]
      nlinarith only [this, norm_nonneg (cRoot - (r1 : ℂ))]
    have h2 : (3.16 : ℝ) < ‖cRoot - (r2 : ℂ)‖ := by
      have : (3.16 : ℝ) ^ 2 < ‖cRoot - (r2 : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
                   cRoot, sub_zero]
        nlinarith only [cRe_hi, r2_lo, cIm_lo]
      nlinarith only [this, norm_nonneg (cRoot - (r2 : ℂ))]
    have h3 : (1.26 : ℝ) < ‖cRoot - cConj‖ := by
      have : (1.26 : ℝ) < 2 * cIm := by linarith [cIm_lo]
      calc (1.26 : ℝ) < 2 * cIm := this
        _ = |(cRoot - cConj).im| := by
            simp [cRoot, cConj]; rw [abs_of_pos (by linarith [cIm_lo])]; ring
        _ ≤ ‖cRoot - cConj‖ := Complex.abs_im_le_norm _
    have h12 : 1.99 * 3.16 < ‖cRoot - (r1 : ℂ)‖ * ‖cRoot - (r2 : ℂ)‖ := by nlinarith only [h1, h2]
    nlinarith only [h12, h3]

private theorem quartic_coeff_bounds {x : R4}
    (h1 : |evalR1 x| ≤ 14.5) (h2 : |evalR2 x| ≤ 10.5) (hc : ‖evalC x‖ ≤ 6.2) :
    -8 ≤ x.a ∧ x.a ≤ 8 ∧ -11 ≤ x.b ∧ x.b ≤ 11 ∧ -3 ≤ x.c ∧ x.c ≤ 3 ∧ -2 ≤ x.d ∧ x.d ≤ 2 := by
  let fp (z : ℂ) := 4 * z ^ 3 - 12 * z - 4
  let ev (z : ℂ) := (x.a : ℂ) + x.b * z + x.c * z ^ 2 + x.d * z ^ 3
  obtain ⟨hca, hcb, hcc, hcd⟩ := lagrange_coeffs_quartic x
  have hfp := fp_bounds
  have hev0 : ‖ev (rootVec 0)‖ ≤ 14.5 := by
    change ‖(x.a : ℂ) + x.b * (r1 : ℂ) + x.c * (r1 : ℂ) ^ 2 + x.d * (r1 : ℂ) ^ 3‖ ≤ 14.5
    have : (x.a : ℂ) + x.b * (r1 : ℂ) + x.c * (r1 : ℂ) ^ 2 + x.d * (r1 : ℂ) ^ 3 = (evalR1 x : ℂ) := by
      simp [evalR1, R4Of.evalHom]
    rw [this, Complex.norm_real, Real.norm_eq_abs]; exact h1
  have hev1 : ‖ev (rootVec 1)‖ ≤ 10.5 := by
    have : ev (rootVec 1) = (evalR2 x : ℂ) := by simp [ev, rootVec, evalR2, R4Of.evalHom]
    rw [this, Complex.norm_real, Real.norm_eq_abs]; exact h2
  have hev2 : ‖ev (rootVec 2)‖ ≤ 6.2 := hc
  have hev3 : ‖ev (rootVec 3)‖ ≤ 6.2 := by
    have hconj : ev (rootVec 3) = star (evalC x) := by
      have : star cRoot = cConj := by apply Complex.ext <;> simp [cRoot, cConj]
      dsimp [ev, rootVec, evalC, R4Of.evalHom]
      rw [← this]; simp [map_add, map_mul, map_pow]
    rw [hconj, norm_star]; exact hc
  have hfp3 : 7.8 < ‖fp (rootVec 3)‖ := by
    have hconj : fp (rootVec 3) = star (fp cRoot) := by
      have : star cRoot = cConj := by apply Complex.ext <;> simp [cRoot, cConj]
      dsimp [fp, rootVec]; rw [← this]; simp [map_sub, map_mul, map_pow, map_ofNat]
    rw [hconj, norm_star]; exact hfp.2.2
  have hnorm_sum : ∀ g : ℂ → ℂ, (k : ℝ) →
      ‖ev (rootVec 0) * g (rootVec 0) / fp (rootVec 0)‖ +
      ‖ev (rootVec 1) * g (rootVec 1) / fp (rootVec 1)‖ +
      ‖ev (rootVec 2) * g (rootVec 2) / fp (rootVec 2)‖ +
      ‖ev (rootVec 3) * g (rootVec 3) / fp (rootVec 3)‖ < k →
      ‖∑ i : Fin 4, ev (rootVec i) * g (rootVec i) / fp (rootVec i)‖ < k := by
    intro g k hlt
    calc ‖∑ i : Fin 4, ev (rootVec i) * g (rootVec i) / fp (rootVec i)‖
        ≤ ∑ i : Fin 4, ‖ev (rootVec i) * g (rootVec i) / fp (rootVec i)‖ := norm_sum_le _ _
      _ = _ := by rw [Fin.sum_univ_four]
      _ < k := hlt
  have hc_norm_lo : (0.699 : ℝ) < ‖cRoot‖ := by
    have : (0.699 : ℝ) ^ 2 < ‖cRoot‖ ^ 2 := by
      rw [Complex.sq_norm]; simp [Complex.normSq_apply, cRoot]
      nlinarith [cIm_lo, cRe_lo, cRe_hi]
    nlinarith [norm_nonneg cRoot]
  have hc_norm_hi : ‖cRoot‖ < (0.71 : ℝ) := by
    have : ‖cRoot‖ ^ 2 < (0.71 : ℝ) ^ 2 := by
      rw [Complex.sq_norm]; simp [Complex.normSq_apply, cRoot]
      nlinarith [cIm_lo, cIm_hi, cRe_lo, cRe_hi]
    nlinarith [norm_nonneg cRoot]
  have hcc_norm : ‖cConj‖ = ‖cRoot‖ := by
    have : star cRoot = cConj := by apply Complex.ext <;> simp [cRoot, cConj]
    rw [← this, norm_star]
  have h_bd_int : ∀ (n : ℤ) (k : ℕ), ‖(n : ℂ)‖ < (k : ℝ) → -(k : ℤ) + 1 ≤ n ∧ n ≤ (k : ℤ) - 1 := by
    intro n k hlt
    have : |(n : ℝ)| < (k : ℝ) := by simpa [Complex.norm_intCast] using hlt
    have : -(k : ℤ) < n ∧ n < (k : ℤ) := by exact_mod_cast abs_lt.mp this
    omega
  have hfp0 : (19 : ℝ) ≤ ‖fp (rootVec 0)‖ := hfp.1.le
  have hfp1 : (49 : ℝ) ≤ ‖fp (rootVec 1)‖ := hfp.2.1.le
  have hfp2 : (7.8 : ℝ) ≤ ‖fp (rootVec 2)‖ := hfp.2.2.le
  have hfp3le : (7.8 : ℝ) ≤ ‖fp (rootVec 3)‖ := hfp3.le
  have hterm : ∀ (i : Fin 4) (g : ℂ → ℂ) (a b d : ℝ), 0 < d → 0 ≤ a →
      ‖ev (rootVec i)‖ ≤ a → ‖g (rootVec i)‖ ≤ b → d ≤ ‖fp (rootVec i)‖ →
      ‖ev (rootVec i) * g (rootVec i) / fp (rootVec i)‖ ≤ a * b / d := by
    intro i g a b d hd ha he hg hf
    rw [norm_div, _root_.norm_mul]
    exact div_le_div₀ (mul_nonneg ha (le_trans (norm_nonneg _) hg))
      (mul_le_mul he hg (norm_nonneg _) ha) hd hf
  have h3_norm : ‖(3 : ℂ)‖ = 3 := by norm_num
  have ha_bd : -8 ≤ x.a ∧ x.a ≤ 8 := h_bd_int x.a 9 (by
    rw [hca]; refine hnorm_sum (fun z => 3 / z) 9 ?_
    have t0 := hterm 0 (fun z => 3 / z) 14.5 (3 / 2.1907) 19 (by norm_num) (by norm_num) hev0 (by
      rw [norm_div, h3_norm]
      have hr : (2.1907 : ℝ) ≤ ‖rootVec 0‖ := by
        have : ‖rootVec 0‖ = |r1| := by simp [rootVec, Complex.norm_real]
        rw [this, abs_of_neg (by linarith [r1_hi])]; linarith [r1_hi]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr) hfp0
    have t1 := hterm 1 (fun z => 3 / z) 10.5 (3 / 2.7954) 49 (by norm_num) (by norm_num) hev1 (by
      rw [norm_div, h3_norm]
      have hr : (2.7954 : ℝ) ≤ ‖rootVec 1‖ := by
        have : ‖rootVec 1‖ = |r2| := by simp [rootVec, Complex.norm_real]
        rw [this, abs_of_pos (by linarith [r2_lo])]; linarith [r2_lo]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr) hfp1
    have t2 := hterm 2 (fun z => 3 / z) 6.2 (3 / 0.699) 7.8 (by norm_num) (by norm_num) hev2 (by
      rw [norm_div, h3_norm]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc_norm_lo.le) hfp2
    have t3 := hterm 3 (fun z => 3 / z) 6.2 (3 / 0.699) 7.8 (by norm_num) (by norm_num) hev3 (by
      rw [norm_div, h3_norm]
      have hr : (0.699 : ℝ) ≤ ‖rootVec 3‖ := by dsimp [rootVec]; rw [hcc_norm]; exact hc_norm_lo.le
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr) hfp3le
    have hnum : (14.5 * (3 / 2.1907) / 19 + 10.5 * (3 / 2.7954) / 49 +
        6.2 * (3 / 0.699) / 7.8 + 6.2 * (3 / 0.699) / 7.8 : ℝ) < 9 := by norm_num
    linarith only [t0, t1, t2, t3, hnum])
  have hb_bd : -11 ≤ x.b ∧ x.b ≤ 11 := h_bd_int x.b 12 (by
    rw [hcb]; refine hnorm_sum (fun z => z ^ 2 - 6) 12 ?_
    have t0 := hterm 0 (fun z => z ^ 2 - 6) 14.5 1.21 19 (by norm_num) (by norm_num) hev0 (by
      have h : (rootVec 0) ^ 2 - 6 = ((r1 ^ 2 - 6 : ℝ) : ℂ) := by simp [rootVec]
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith only [r1_lo, r1_hi]) hfp0
    have t1 := hterm 1 (fun z => z ^ 2 - 6) 10.5 1.82 49 (by norm_num) (by norm_num) hev1 (by
      have h : (rootVec 1) ^ 2 - 6 = ((r2 ^ 2 - 6 : ℝ) : ℂ) := by simp [rootVec]
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith only [r2_lo, r2_hi]) hfp1
    have t2 := hterm 2 (fun z => z ^ 2 - 6) 6.2 6.51 7.8 (by norm_num) (by norm_num) hev2 (by
      calc ‖cRoot ^ 2 - 6‖ ≤ ‖cRoot ^ 2‖ + ‖(6 : ℂ)‖ := norm_sub_le _ _
        _ = ‖cRoot‖ ^ 2 + 6 := by simp [norm_pow]
        _ ≤ 6.51 := by nlinarith only [hc_norm_hi, norm_nonneg cRoot]) hfp2
    have t3 := hterm 3 (fun z => z ^ 2 - 6) 6.2 6.51 7.8 (by norm_num) (by norm_num) hev3 (by
      calc ‖cConj ^ 2 - 6‖ ≤ ‖cConj ^ 2‖ + ‖(6 : ℂ)‖ := norm_sub_le _ _
        _ = ‖cRoot‖ ^ 2 + 6 := by simp [norm_pow, hcc_norm]
        _ ≤ 6.51 := by nlinarith only [hc_norm_hi, norm_nonneg cRoot]) hfp3le
    have hnum : (14.5 * 1.21 / 19 + 10.5 * 1.82 / 49 + 6.2 * 6.51 / 7.8 + 6.2 * 6.51 / 7.8 : ℝ) < 12 := by
      norm_num
    linarith only [t0, t1, t2, t3, hnum])
  have hc_bd : -3 ≤ x.c ∧ x.c ≤ 3 := h_bd_int x.c 4 (by
    rw [hcc]; refine hnorm_sum (fun z => z) 4 ?_
    have t0 := hterm 0 (fun z => z) 14.5 2.2 19 (by norm_num) (by norm_num) hev0 (by
      have : ‖rootVec 0‖ = |r1| := by simp [rootVec, Complex.norm_real]
      rw [this, abs_of_neg (by linarith [r1_hi])]; linarith [r1_lo]) hfp0
    have t1 := hterm 1 (fun z => z) 10.5 2.8 49 (by norm_num) (by norm_num) hev1 (by
      have : ‖rootVec 1‖ = |r2| := by simp [rootVec, Complex.norm_real]
      rw [this, abs_of_pos (by linarith [r2_lo])]; linarith [r2_hi]) hfp1
    have t2 := hterm 2 (fun z => z) 6.2 0.71 7.8 (by norm_num) (by norm_num) hev2 hc_norm_hi.le hfp2
    have t3 := hterm 3 (fun z => z) 6.2 0.71 7.8 (by norm_num) (by norm_num) hev3
      (by dsimp [rootVec]; rw [hcc_norm]; exact hc_norm_hi.le) hfp3le
    have hnum : (14.5 * 2.2 / 19 + 10.5 * 2.8 / 49 + 6.2 * 0.71 / 7.8 + 6.2 * 0.71 / 7.8 : ℝ) < 4 := by
      norm_num
    linarith only [t0, t1, t2, t3, hnum])
  have hd_bd : -2 ≤ x.d ∧ x.d ≤ 2 := h_bd_int x.d 3 (by
    rw [hcd, show (∑ i : Fin 4, ev (rootVec i) / fp (rootVec i)) =
        ∑ i : Fin 4, ev (rootVec i) * 1 / fp (rootVec i) by simp only [mul_one]]
    refine hnorm_sum (fun _ => 1) 3 ?_
    have t0 := hterm 0 (fun _ => 1) 14.5 1 19 (by norm_num) (by norm_num) hev0 (by norm_num) hfp0
    have t1 := hterm 1 (fun _ => 1) 10.5 1 49 (by norm_num) (by norm_num) hev1 (by norm_num) hfp1
    have t2 := hterm 2 (fun _ => 1) 6.2 1 7.8 (by norm_num) (by norm_num) hev2 (by norm_num) hfp2
    have t3 := hterm 3 (fun _ => 1) 6.2 1 7.8 (by norm_num) (by norm_num) hev3 (by norm_num) hfp3le
    have hnum : (14.5 * 1 / 19 + 10.5 * 1 / 49 + 6.2 * 1 / 7.8 + 6.2 * 1 / 7.8 : ℝ) < 3 := by
      norm_num
    linarith only [t0, t1, t2, t3, hnum])
  exact ⟨ha_bd.1, ha_bd.2, hb_bd.1, hb_bd.2, hc_bd.1, hc_bd.2, hd_bd.1, hd_bd.2⟩

/-! ### Quartic unit enumeration by interval bounds -/

private def ivAdd (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)
private def ivScale (k : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if 0 ≤ k then (k * p.1, k * p.2) else (k * p.2, k * p.1)

private theorem ivAdd_sound {x y : ℝ} {p q : ℤ × ℤ} {S : ℝ}
    (hx : (p.1 : ℝ) ≤ x * S ∧ x * S ≤ (p.2 : ℝ))
    (hy : (q.1 : ℝ) ≤ y * S ∧ y * S ≤ (q.2 : ℝ)) :
    ((ivAdd p q).1 : ℝ) ≤ (x + y) * S ∧ (x + y) * S ≤ ((ivAdd p q).2 : ℝ) := by
  dsimp [ivAdd]; push_cast; constructor <;> linarith

private theorem ivScale_sound {x : ℝ} {p : ℤ × ℤ} {S : ℝ} (k : ℤ)
    (hx : (p.1 : ℝ) ≤ x * S ∧ x * S ≤ (p.2 : ℝ)) :
    ((ivScale k p).1 : ℝ) ≤ (k : ℝ) * x * S ∧ (k : ℝ) * x * S ≤ ((ivScale k p).2 : ℝ) := by
  by_cases hk : 0 ≤ k
  · simp only [ivScale, hk, ↓reduceIte]; push_cast
    have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    constructor <;> nlinarith
  · simp only [ivScale, hk, ↓reduceIte]; push_cast
    have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    constructor <;> nlinarith

private def ivR1_1 : ℤ × ℤ := (-21908, -21907)
private def ivR1_2 : ℤ × ℤ := (47991, 47997)
private def ivR1_3 : ℤ × ℤ := (-105152, -105133)
private def ivR2_1 : ℤ × ℤ := (27954, 27955)
private def ivR2_2 : ℤ × ℤ := (78142, 78149)
private def ivR2_3 : ℤ × ℤ := (218438, 218466)
private def ivCR_1 : ℤ × ℤ := (-3024, -3023)
private def ivCI_1 : ℤ × ℤ := (6311, 6313)
private def ivCR_2 : ℤ × ℤ := (-3072, -3068)
private def ivCI_2 : ℤ × ℤ := (-3819, -3815)
private def ivCR_3 : ℤ × ℤ := (3335, 3340)
private def ivCI_3 : ℤ × ℤ := (-787, -781)

private def sqLo (p : ℤ × ℤ) : ℤ :=
  if p.1 ≤ 0 && 0 ≤ p.2 then 0 else min (p.1 * p.1) (p.2 * p.2)

private theorem sqLo_sound {x : ℝ} {p : ℤ × ℤ} (h1 : (p.1 : ℝ) ≤ x) (h2 : x ≤ (p.2 : ℝ)) :
    (sqLo p : ℝ) ≤ x ^ 2 := by
  by_cases h0 : p.1 ≤ 0 && 0 ≤ p.2
  · simp only [sqLo, h0]; exact sq_nonneg x
  · simp only [sqLo, h0]
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_le] at h0
    rcases h0 with hpos | hneg
    · have hp1 : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hpos
      have : (p.1 * p.1 : ℝ) ≤ x ^ 2 := by nlinarith
      calc ((min (p.1 * p.1) (p.2 * p.2) : ℤ) : ℝ)
          ≤ ((p.1 * p.1 : ℤ) : ℝ) := by exact_mod_cast min_le_left _ _
        _ ≤ x ^ 2 := by push_cast; exact this
    · have hp2 : (p.2 : ℝ) < 0 := by exact_mod_cast hneg
      have : (p.2 * p.2 : ℝ) ≤ x ^ 2 := by nlinarith
      calc ((min (p.1 * p.1) (p.2 * p.2) : ℤ) : ℝ)
          ≤ ((p.2 * p.2 : ℤ) : ℝ) := by exact_mod_cast min_le_right _ _
        _ ≤ x ^ 2 := by push_cast; exact this

private def checkQuarticD (d : ℤ) : Bool :=
  allRange (-3) 7 fun c =>
    let imOff := ivAdd (ivScale c ivCI_2) (ivScale d ivCI_3)
    allRange (-11) 23 fun b =>
      let im := ivAdd (ivScale b ivCI_1) imOff
      if 62000 < im.1 || im.2 < -62000 then true
      else
        let off1 := ivAdd (ivAdd (ivScale b ivR1_1) (ivScale c ivR1_2)) (ivScale d ivR1_3)
        let off2 := ivAdd (ivAdd (ivScale b ivR2_1) (ivScale c ivR2_2)) (ivScale d ivR2_3)
        let offR := ivAdd (ivAdd (ivScale b ivCR_1) (ivScale c ivCR_2)) (ivScale d ivCR_3)
        allRange (-8) 17 fun a =>
          let v1 := ivAdd (a * 10000, a * 10000) off1
          if v1.2 < 689 || 145000 < v1.1 then true
          else
            let v2 := ivAdd (a * 10000, a * 10000) off2
            if v2.2 < 952 || 105000 < v2.1 then true
            else
              let re := ivAdd (a * 10000, a * 10000) offR
              if 3844000000 < sqLo re + sqLo im then true
              else normFast a b c d != 1 || (a == 1 && b == 0 && c == 0 && d == 0)

private lemma quartic_d_neg2 : checkQuarticD (-2) = true := by decide
private lemma quartic_d_neg1 : checkQuarticD (-1) = true := by decide
private lemma quartic_d_zero : checkQuarticD 0 = true := by decide
private lemma quartic_d_pos1 : checkQuarticD 1 = true := by decide
private lemma quartic_d_pos2 : checkQuarticD 2 = true := by decide

private theorem quartic_box_sound (x : R4)
    (h1lo : (1 / 14.5 : ℝ) ≤ evalR1 x) (h1hi : evalR1 x ≤ 14.5)
    (h2lo : (1 / 10.5 : ℝ) ≤ evalR2 x) (h2hi : evalR2 x ≤ 10.5)
    (hchi : ‖evalC x‖ ≤ 6.2) (hnorm : norm x = 1) : x = 1 := by
  obtain ⟨ha1, ha2, hb1, hb2, hc1, hc2, hd1, hd2⟩ := quartic_coeff_bounds
    (abs_le.mpr ⟨by linarith, h1hi⟩) (abs_le.mpr ⟨by linarith, h2hi⟩) hchi
  have hd_ok : checkQuarticD x.d = true := by
    have : x.d = -2 ∨ x.d = -1 ∨ x.d = 0 ∨ x.d = 1 ∨ x.d = 2 := by omega
    rcases this with h | h | h | h | h <;> rw [h]
    · exact quartic_d_neg2
    · exact quartic_d_neg1
    · exact quartic_d_zero
    · exact quartic_d_pos1
    · exact quartic_d_pos2
  have hr1_1 : (ivR1_1.1 : ℝ) ≤ r1 * 10000 ∧ r1 * 10000 ≤ (ivR1_1.2 : ℝ) := by
    dsimp [ivR1_1]; push_cast; constructor <;> linarith [r1_lo, r1_hi]
  have hr1_2 : (ivR1_2.1 : ℝ) ≤ r1 ^ 2 * 10000 ∧ r1 ^ 2 * 10000 ≤ (ivR1_2.2 : ℝ) := by
    dsimp [ivR1_2]; push_cast; constructor <;> nlinarith [r1_lo, r1_hi]
  have hr1_3 : (ivR1_3.1 : ℝ) ≤ r1 ^ 3 * 10000 ∧ r1 ^ 3 * 10000 ≤ (ivR1_3.2 : ℝ) := by
    dsimp [ivR1_3]; push_cast
    have h2l : (47991 : ℝ) ≤ r1 ^ 2 * 10000 := hr1_2.1
    have h2h : r1 ^ 2 * 10000 ≤ 47997 := hr1_2.2
    constructor <;> nlinarith [r1_lo, r1_hi]
  have hr2_1 : (ivR2_1.1 : ℝ) ≤ r2 * 10000 ∧ r2 * 10000 ≤ (ivR2_1.2 : ℝ) := by
    dsimp [ivR2_1]; push_cast; constructor <;> linarith [r2_lo, r2_hi]
  have hr2_2 : (ivR2_2.1 : ℝ) ≤ r2 ^ 2 * 10000 ∧ r2 ^ 2 * 10000 ≤ (ivR2_2.2 : ℝ) := by
    dsimp [ivR2_2]; push_cast; constructor <;> nlinarith [r2_lo, r2_hi]
  have hr2_3 : (ivR2_3.1 : ℝ) ≤ r2 ^ 3 * 10000 ∧ r2 ^ 3 * 10000 ≤ (ivR2_3.2 : ℝ) := by
    dsimp [ivR2_3]; push_cast
    have h2l : (78142 : ℝ) ≤ r2 ^ 2 * 10000 := hr2_2.1
    have h2h : r2 ^ 2 * 10000 ≤ 78149 := hr2_2.2
    constructor <;> nlinarith [r2_lo, r2_hi]
  have hcr_1 : (ivCR_1.1 : ℝ) ≤ cRoot.re * 10000 ∧ cRoot.re * 10000 ≤ (ivCR_1.2 : ℝ) := by
    dsimp [ivCR_1, cRoot]; push_cast; constructor <;> linarith [cRe_lo, cRe_hi]
  have hci_1 : (ivCI_1.1 : ℝ) ≤ cRoot.im * 10000 ∧ cRoot.im * 10000 ≤ (ivCI_1.2 : ℝ) := by
    dsimp [ivCI_1, cRoot]; push_cast; constructor <;> linarith [cIm_lo, cIm_hi]
  have hcr2_tight : (-0.30716 : ℝ) ≤ (cRoot ^ 2).re ∧ (cRoot ^ 2).re ≤ (-0.30684 : ℝ) := by
    have : (cRoot ^ 2).re = cRe ^ 2 - cIm ^ 2 := by simp [cRoot, sq]
    rw [this]; constructor <;> nlinarith only [cRe_lo, cRe_hi, cIm_lo, cIm_hi]
  have hci2_tight : (-0.38182 : ℝ) ≤ (cRoot ^ 2).im ∧ (cRoot ^ 2).im ≤ (-0.38156 : ℝ) := by
    have : (cRoot ^ 2).im = 2 * cRe * cIm := by simp [cRoot, sq]; ring
    rw [this]; constructor <;> nlinarith only [cRe_lo, cRe_hi, cIm_lo, cIm_hi]
  have hcr_2 : (ivCR_2.1 : ℝ) ≤ (cRoot ^ 2).re * 10000 ∧ (cRoot ^ 2).re * 10000 ≤ (ivCR_2.2 : ℝ) := by
    dsimp [ivCR_2]; push_cast; constructor <;> linarith only [hcr2_tight.1, hcr2_tight.2]
  have hci_2 : (ivCI_2.1 : ℝ) ≤ (cRoot ^ 2).im * 10000 ∧ (cRoot ^ 2).im * 10000 ≤ (ivCI_2.2 : ℝ) := by
    dsimp [ivCI_2]; push_cast; constructor <;> linarith only [hci2_tight.1, hci2_tight.2]
  have hcr_3 : (ivCR_3.1 : ℝ) ≤ (cRoot ^ 3).re * 10000 ∧ (cRoot ^ 3).re * 10000 ≤ (ivCR_3.2 : ℝ) := by
    have : (cRoot ^ 3).re = cRe * (cRoot ^ 2).re - cIm * (cRoot ^ 2).im := by
      rw [pow_succ]; simp [Complex.mul_re, cRoot]; ring
    rw [this]; dsimp [ivCR_3]; push_cast
    constructor <;> nlinarith only [cRe_lo, cRe_hi, cIm_lo, cIm_hi, hcr2_tight.1, hcr2_tight.2,
                                     hci2_tight.1, hci2_tight.2]
  have hci_3 : (ivCI_3.1 : ℝ) ≤ (cRoot ^ 3).im * 10000 ∧ (cRoot ^ 3).im * 10000 ≤ (ivCI_3.2 : ℝ) := by
    have : (cRoot ^ 3).im = cRe * (cRoot ^ 2).im + cIm * (cRoot ^ 2).re := by
      rw [pow_succ]; simp [Complex.mul_im, cRoot]; ring
    rw [this]; dsimp [ivCI_3]; push_cast
    constructor <;> nlinarith only [cRe_lo, cRe_hi, cIm_lo, cIm_hi, hcr2_tight.1, hcr2_tight.2,
                                     hci2_tight.1, hci2_tight.2]
  have him_bd : (ivAdd (ivScale x.b ivCI_1) (ivAdd (ivScale x.c ivCI_2) (ivScale x.d ivCI_3))).1 ≤
        (evalC x).im * 10000 ∧
      (evalC x).im * 10000 ≤ (ivAdd (ivScale x.b ivCI_1) (ivAdd (ivScale x.c ivCI_2) (ivScale x.d ivCI_3))).2 := by
    have h := ivAdd_sound (ivScale_sound x.b hci_1)
      (ivAdd_sound (ivScale_sound x.c hci_2) (ivScale_sound x.d hci_3))
    have heq : (evalC x).im = x.b * cRoot.im + (x.c * (cRoot ^ 2).im + x.d * (cRoot ^ 3).im) := by
      simp [evalC, R4Of.evalHom]; ring
    rw [heq]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hre_bd : (ivAdd (x.a * 10000, x.a * 10000)
        (ivAdd (ivAdd (ivScale x.b ivCR_1) (ivScale x.c ivCR_2)) (ivScale x.d ivCR_3))).1 ≤
        (evalC x).re * 10000 ∧
      (evalC x).re * 10000 ≤ (ivAdd (x.a * 10000, x.a * 10000)
        (ivAdd (ivAdd (ivScale x.b ivCR_1) (ivScale x.c ivCR_2)) (ivScale x.d ivCR_3))).2 := by
    have ha_iv : ((x.a * 10000, x.a * 10000).1 : ℝ) ≤ (x.a : ℝ) * 10000 ∧
        (x.a : ℝ) * 10000 ≤ ((x.a * 10000, x.a * 10000).2 : ℝ) := by push_cast; exact ⟨le_rfl, le_rfl⟩
    have h := ivAdd_sound ha_iv
      (ivAdd_sound (ivAdd_sound (ivScale_sound x.b hcr_1) (ivScale_sound x.c hcr_2)) (ivScale_sound x.d hcr_3))
    have heq : (evalC x).re = x.a + (x.b * cRoot.re + x.c * (cRoot ^ 2).re + x.d * (cRoot ^ 3).re) := by
      simp [evalC, R4Of.evalHom]; ring
    rw [heq]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hv1_bd : (ivAdd (x.a * 10000, x.a * 10000)
        (ivAdd (ivAdd (ivScale x.b ivR1_1) (ivScale x.c ivR1_2)) (ivScale x.d ivR1_3))).1 ≤
        evalR1 x * 10000 ∧
      evalR1 x * 10000 ≤ (ivAdd (x.a * 10000, x.a * 10000)
        (ivAdd (ivAdd (ivScale x.b ivR1_1) (ivScale x.c ivR1_2)) (ivScale x.d ivR1_3))).2 := by
    have ha_iv : ((x.a * 10000, x.a * 10000).1 : ℝ) ≤ (x.a : ℝ) * 10000 ∧
        (x.a : ℝ) * 10000 ≤ ((x.a * 10000, x.a * 10000).2 : ℝ) := by push_cast; exact ⟨le_rfl, le_rfl⟩
    have h := ivAdd_sound ha_iv
      (ivAdd_sound (ivAdd_sound (ivScale_sound x.b hr1_1) (ivScale_sound x.c hr1_2)) (ivScale_sound x.d hr1_3))
    have heq : evalR1 x = x.a + (x.b * r1 + x.c * r1 ^ 2 + x.d * r1 ^ 3) := by
      simp [evalR1, R4Of.evalHom]; ring
    rw [heq]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hv2_bd : (ivAdd (x.a * 10000, x.a * 10000)
        (ivAdd (ivAdd (ivScale x.b ivR2_1) (ivScale x.c ivR2_2)) (ivScale x.d ivR2_3))).1 ≤
        evalR2 x * 10000 ∧
      evalR2 x * 10000 ≤ (ivAdd (x.a * 10000, x.a * 10000)
        (ivAdd (ivAdd (ivScale x.b ivR2_1) (ivScale x.c ivR2_2)) (ivScale x.d ivR2_3))).2 := by
    have ha_iv : ((x.a * 10000, x.a * 10000).1 : ℝ) ≤ (x.a : ℝ) * 10000 ∧
        (x.a : ℝ) * 10000 ≤ ((x.a * 10000, x.a * 10000).2 : ℝ) := by push_cast; exact ⟨le_rfl, le_rfl⟩
    have h := ivAdd_sound ha_iv
      (ivAdd_sound (ivAdd_sound (ivScale_sound x.b hr2_1) (ivScale_sound x.c hr2_2)) (ivScale_sound x.d hr2_3))
    have heq : evalR2 x = x.a + (x.b * r2 + x.c * r2 ^ 2 + x.d * r2 ^ 3) := by
      simp [evalR2, R4Of.evalHom]; ring
    rw [heq]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hstep1 := allRange_sound (-3) 7 _ hd_ok x.c hc1 (by omega)
  have hstep2 := allRange_sound (-11) 23 _ hstep1 x.b hb1 (by omega)
  have hno_im : (62000 < (ivAdd (ivScale x.b ivCI_1) (ivAdd (ivScale x.c ivCI_2) (ivScale x.d ivCI_3))).1 ||
      (ivAdd (ivScale x.b ivCI_1) (ivAdd (ivScale x.c ivCI_2) (ivScale x.d ivCI_3))).2 < -62000) = false := by
    have him_abs : |(evalC x).im| ≤ 6.2 := le_trans (Complex.abs_im_le_norm _) hchi
    have hlo : (-62000 : ℝ) ≤ (evalC x).im * 10000 := by linarith [(abs_le.mp him_abs).1]
    have hhi : (evalC x).im * 10000 ≤ 62000 := by linarith [(abs_le.mp him_abs).2]
    have h1 : (ivAdd (ivScale x.b ivCI_1) (ivAdd (ivScale x.c ivCI_2) (ivScale x.d ivCI_3))).1 ≤ 62000 := by
      have : ((ivAdd (ivScale x.b ivCI_1) (ivAdd (ivScale x.c ivCI_2) (ivScale x.d ivCI_3))).1 : ℝ) ≤ 62000 :=
        le_trans him_bd.1 hhi
      exact_mod_cast this
    have h2 : -62000 ≤ (ivAdd (ivScale x.b ivCI_1) (ivAdd (ivScale x.c ivCI_2) (ivScale x.d ivCI_3))).2 := by
      have : (-62000 : ℝ) ≤ ((ivAdd (ivScale x.b ivCI_1) (ivAdd (ivScale x.c ivCI_2) (ivScale x.d ivCI_3))).2 : ℝ) :=
        le_trans hlo him_bd.2
      exact_mod_cast this
    simp [Bool.or_eq_false_iff]; exact ⟨by omega, by omega⟩
  dsimp only at hstep2
  rw [hno_im] at hstep2; simp only [Bool.false_eq_true, ↓reduceIte] at hstep2
  have hstep3 := allRange_sound (-8) 17 _ hstep2 x.a ha1 (by omega)
  have hno_v1 : ((ivAdd (x.a * 10000, x.a * 10000) (ivAdd (ivAdd (ivScale x.b ivR1_1) (ivScale x.c ivR1_2)) (ivScale x.d ivR1_3))).2 < 689 ||
      145000 < (ivAdd (x.a * 10000, x.a * 10000) (ivAdd (ivAdd (ivScale x.b ivR1_1) (ivScale x.c ivR1_2)) (ivScale x.d ivR1_3))).1) = false := by
    have h1 : (689 : ℝ) ≤ ((ivAdd (x.a * 10000, x.a * 10000) (ivAdd (ivAdd (ivScale x.b ivR1_1) (ivScale x.c ivR1_2)) (ivScale x.d ivR1_3))).2 : ℝ) := by
      linarith only [h1lo, hv1_bd.2]
    have h2 : ((ivAdd (x.a * 10000, x.a * 10000) (ivAdd (ivAdd (ivScale x.b ivR1_1) (ivScale x.c ivR1_2)) (ivScale x.d ivR1_3))).1 : ℝ) ≤ 145000 := by
      linarith only [h1hi, hv1_bd.1]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hno_v2 : ((ivAdd (x.a * 10000, x.a * 10000) (ivAdd (ivAdd (ivScale x.b ivR2_1) (ivScale x.c ivR2_2)) (ivScale x.d ivR2_3))).2 < 952 ||
      105000 < (ivAdd (x.a * 10000, x.a * 10000) (ivAdd (ivAdd (ivScale x.b ivR2_1) (ivScale x.c ivR2_2)) (ivScale x.d ivR2_3))).1) = false := by
    have h1 : (952 : ℝ) ≤ ((ivAdd (x.a * 10000, x.a * 10000) (ivAdd (ivAdd (ivScale x.b ivR2_1) (ivScale x.c ivR2_2)) (ivScale x.d ivR2_3))).2 : ℝ) := by
      linarith only [h2lo, hv2_bd.2]
    have h2 : ((ivAdd (x.a * 10000, x.a * 10000) (ivAdd (ivAdd (ivScale x.b ivR2_1) (ivScale x.c ivR2_2)) (ivScale x.d ivR2_3))).1 : ℝ) ≤ 105000 := by
      linarith only [h2hi, hv2_bd.1]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hno_c : ¬ (3844000000 <
      sqLo (ivAdd (x.a * 10000, x.a * 10000) (ivAdd (ivAdd (ivScale x.b ivCR_1) (ivScale x.c ivCR_2)) (ivScale x.d ivCR_3))) +
      sqLo (ivAdd (ivScale x.b ivCI_1) (ivAdd (ivScale x.c ivCI_2) (ivScale x.d ivCI_3)))) := by
    have hr := sqLo_sound hre_bd.1 hre_bd.2
    have hi := sqLo_sound him_bd.1 him_bd.2
    have hns : (evalC x).re ^ 2 + (evalC x).im ^ 2 ≤ 6.2 ^ 2 := by
      have hsq := Complex.sq_norm (evalC x); rw [Complex.normSq_apply, ← sq, ← sq] at hsq
      nlinarith only [hsq, hchi, norm_nonneg (evalC x)]
    have hleR : ((sqLo (ivAdd (x.a * 10000, x.a * 10000) (ivAdd (ivAdd (ivScale x.b ivCR_1) (ivScale x.c ivCR_2)) (ivScale x.d ivCR_3))) +
        sqLo (ivAdd (ivScale x.b ivCI_1) (ivAdd (ivScale x.c ivCI_2) (ivScale x.d ivCI_3))) : ℤ) : ℝ) ≤ 3844000000 := by
      push_cast; nlinarith only [hr, hi, hns]
    rw [not_lt]
    exact_mod_cast hleR
  simp only [hno_v1, hno_v2, hno_c, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, bne_iff_ne,
             Bool.and_eq_true, beq_iff_eq] at hstep3
  have hnf : normFast x.a x.b x.c x.d = 1 := by rw [← norm_eq_normFast, hnorm]
  rcases hstep3 with hne | ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  · exact absurd hnf hne
  · ext <;> simp [ha, hb, hc, hd]

/-! ### Every norm-one unit of `R4` is `± Uʳ Vˢ` -/

private theorem norm_one_unit_eq_pm_pow_U_V (u : R4ˣ) (hu : norm (u : R4) = 1) :
    ∃ (ε : R4ˣ) (r s : ℤ), (ε = 1 ∨ ε = -1) ∧ u = ε * UUnit ^ r * VUnit ^ s := by
  have hUr1 : (0.00959 : ℝ) < evalR1 U ∧ evalR1 U < (0.01014 : ℝ) := by
    have heq : evalR1 U = 7 + r1 - r1 ^ 2 := by simp [evalR1, R4Of.evalHom, U]; ring
    rw [heq]; constructor <;> nlinarith [r1_lo, r1_hi]
  have hVr1 : (0.5022 : ℝ) < evalR1 V ∧ evalR1 V < (0.5026 : ℝ) := by
    have heq : evalR1 V = 1 + 2 * r1 + 3 * r1 ^ 2 + r1 ^ 3 := by simp [evalR1, R4Of.evalHom, V]
    have hsq : r1 ^ 2 > 2.1907 ^ 2 ∧ r1 ^ 2 < 2.1908 ^ 2 := by
      constructor <;> nlinarith [r1_lo, r1_hi]
    rw [heq]; constructor <;> nlinarith [r1_lo, r1_hi, hsq.1, hsq.2]
  have hUr2 : (1.9806 : ℝ) < evalR2 U ∧ evalR2 U < (1.9812 : ℝ) := by
    have heq : evalR2 U = 7 + r2 - r2 ^ 2 := by simp [evalR2, R4Of.evalHom, U]; ring
    rw [heq]; constructor <;> nlinarith [r2_lo, r2_hi]
  have hVr2 : (51.87 : ℝ) < evalR2 V ∧ evalR2 V < (51.89 : ℝ) := by
    have heq : evalR2 V = 1 + 2 * r2 + 3 * r2 ^ 2 + r2 ^ 3 := by simp [evalR2, R4Of.evalHom, V]
    have hsq : r2 ^ 2 > 2.7954 ^ 2 ∧ r2 ^ 2 < 2.7955 ^ 2 := by
      constructor <;> nlinarith [r2_lo, r2_hi]
    rw [heq]; constructor <;> nlinarith [r2_lo, r2_hi, hsq.1, hsq.2]
  have hU1_pos : 0 < evalR1 U := by linarith [hUr1.1]
  have hV1_pos : 0 < evalR1 V := by linarith [hVr1.1]
  have hU2_pos : 0 < evalR2 U := by linarith [hUr2.1]
  have hV2_pos : 0 < evalR2 V := by linarith [hVr2.1]
  have hnormU : norm U = 1 := by
    have : (norm U : ℝ) = 1 := by
      have : norm U = 1 := by rw [norm_eq_normFast]; decide
      exact_mod_cast this
    exact_mod_cast this
  have hnormV : norm V = 1 := by rw [norm_eq_normFast]; decide
  have hprod_u : evalR1 (u : R4) * evalR2 (u : R4) * ((evalC (u : R4)).re ^ 2 + (evalC (u : R4)).im ^ 2) = 1 := by
    have := norm_eq_prod_roots (u : R4); rw [hu, Int.cast_one] at this; exact this.symm
  have hr1_ne : evalR1 (u : R4) ≠ 0 := fun h => by rw [h] at hprod_u; norm_num at hprod_u
  obtain ⟨ε, hε, hv1_pos, hv2_pos⟩ : ∃ ε : R4ˣ, (ε = 1 ∨ ε = -1) ∧
      0 < evalR1 ((ε * u : R4ˣ) : R4) ∧ 0 < evalR2 ((ε * u : R4ˣ) : R4) := by
    have h12 : 0 < evalR1 (u : R4) * evalR2 (u : R4) := by
      have hnn : 0 ≤ (evalC (u : R4)).re ^ 2 + (evalC (u : R4)).im ^ 2 := by positivity
      nlinarith only [hprod_u, hnn]
    rcases lt_or_gt_of_ne hr1_ne with hneg | hpos
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · simp only [Units.val_mul, Units.val_neg, Units.val_one, map_mul, map_neg, map_one]
        linarith
      · simp only [Units.val_mul, Units.val_neg, Units.val_one, map_mul, map_neg, map_one]
        nlinarith only [h12, hneg]
    · refine ⟨1, Or.inl rfl, by simpa, ?_⟩
      simp only [one_mul]
      nlinarith only [h12, hpos]
  let v : R4ˣ := ε * u
  have hv_norm : norm (v : R4) = 1 := by
    change norm ((ε : R4) * (u : R4)) = 1
    rw [norm_mul, hu, mul_one]
    rcases hε with rfl | rfl <;> rw [norm_eq_normFast] <;> decide
  set lU1 := Real.log (evalR1 U)
  set lV1 := Real.log (evalR1 V)
  set lU2 := Real.log (evalR2 U)
  set lV2 := Real.log (evalR2 V)
  have hlU1_neg : lU1 < 0 := Real.log_neg hU1_pos (by linarith [hUr1.2])
  have hlV1_neg : lV1 < 0 := Real.log_neg hV1_pos (by linarith [hVr1.2])
  have hlU2_pos : 0 < lU2 := Real.log_pos (by linarith [hUr2.1])
  have hlV2_pos : 0 < lV2 := Real.log_pos (by linarith [hVr2.1])
  have hdet_neg : lU1 * lV2 - lU2 * lV1 < 0 := by
    have he_gt2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    have he_le4 : Real.exp 1 ≤ 4 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        have := Real.add_one_le_exp (-1 / 2 : ℝ); linarith
      have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have hsq : Real.exp (-1 / 2) * Real.exp (-1 / 2) = Real.exp (-1) := by
          rw [← Real.exp_add]; norm_num
        nlinarith
      rw [Real.exp_neg] at h2
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have : (1 : ℝ) ≤ 4 * (Real.exp 1)⁻¹ := by linarith
      have := mul_le_mul_of_nonneg_right this hpos.le
      rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at this
      exact this
    have hU1_lt : lU1 < -3 := by
      have hexp : Real.exp (-3) = (Real.exp 1)⁻¹ ^ 3 := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
      have h1 : (1 / 64 : ℝ) ≤ Real.exp (-3) := by
        rw [hexp]
        have hi : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
          rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 4) (Real.exp_pos 1)]
          norm_num; exact he_le4
        calc (1 / 64 : ℝ) = (1 / 4) ^ 3 := by norm_num
          _ ≤ (Real.exp 1)⁻¹ ^ 3 := pow_le_pow_left₀ (by norm_num) hi 3
      have : evalR1 U < Real.exp (-3) := by linarith [hUr1.2]
      simpa [Real.log_exp] using Real.log_lt_log hU1_pos this
    have hV2_gt : 2 < lV2 := by
      have h1 : Real.exp 2 ≤ 16 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_pos 1]
      have : Real.exp 2 < evalR2 V := by linarith [hVr2.1]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) this
    have hV1_gt : -1 < lV1 := by
      have h1 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg]
        simpa [one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) he_gt2
      have : Real.exp (-1) < evalR1 V := by linarith [hVr1.1]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (-1)) this
    have hU2_lt : lU2 < 1 := by
      have : evalR2 U < Real.exp 1 := by linarith [hUr2.2]
      simpa [Real.log_exp] using Real.log_lt_log hU2_pos this
    nlinarith
  set det : ℝ := lU1 * lV2 - lU2 * lV1
  have hdet_ne : det ≠ 0 := hdet_neg.ne
  set b1 : ℝ := -Real.log (evalR1 (v : R4))
  set b2 : ℝ := -Real.log (evalR2 (v : R4))
  let p0 : ℝ := (b1 * lV2 - b2 * lV1) / det
  let q0 : ℝ := (lU1 * b2 - lU2 * b1) / det
  let p : ℤ := round p0
  let q : ℤ := round q0
  have hp_bd : |(p : ℝ) - p0| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round p0
  have hq_bd : |(q : ℝ) - q0| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round q0
  let x : R4ˣ := v * UUnit ^ p * VUnit ^ q
  have heval_pow : ∀ (φ : R4 →+* ℝ) (W : R4ˣ), 0 < φ (W : R4) →
      ∀ n : ℤ, φ ((W ^ n : R4ˣ) : R4) = (φ (W : R4)) ^ n := by
    intro φ W hW n; induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [zpow_add_one, Units.val_mul, map_mul, ih,
          show (φ (W : R4)) ^ ((i : ℤ) + 1) = (φ (W : R4)) ^ (i : ℤ) * φ (W : R4) from
            zpow_add_one₀ hW.ne' _]
    | pred i ih =>
      rw [zpow_sub_one, Units.val_mul, map_mul, ih,
          show (φ (W : R4)) ^ (-(i : ℤ) - 1) = (φ (W : R4)) ^ (-(i : ℤ)) * (φ (W : R4))⁻¹ from
            zpow_sub_one₀ hW.ne' _]
      congr 1
      have hmul : φ (W : R4) * φ (↑W⁻¹ : R4) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
      exact eq_inv_of_mul_eq_one_right hmul
  have hx1_pos : 0 < evalR1 (x : R4) := by
    change 0 < evalR1 ((v : R4) * ((UUnit ^ p : R4ˣ) : R4) * ((VUnit ^ q : R4ˣ) : R4))
    rw [map_mul, map_mul, heval_pow evalR1 UUnit hU1_pos, heval_pow evalR1 VUnit hV1_pos]
    exact mul_pos (mul_pos hv1_pos (zpow_pos hU1_pos p)) (zpow_pos hV1_pos q)
  have hx2_pos : 0 < evalR2 (x : R4) := by
    change 0 < evalR2 ((v : R4) * ((UUnit ^ p : R4ˣ) : R4) * ((VUnit ^ q : R4ˣ) : R4))
    rw [map_mul, map_mul, heval_pow evalR2 UUnit hU2_pos, heval_pow evalR2 VUnit hV2_pos]
    exact mul_pos (mul_pos hv2_pos (zpow_pos hU2_pos p)) (zpow_pos hV2_pos q)
  have hx_norm : norm (x : R4) = 1 := by
    have hpow_norm : ∀ (W : R4ˣ), norm (W : R4) = 1 → ∀ n : ℤ, norm ((W ^ n : R4ˣ) : R4) = 1 := by
      intro W hW n; induction n using Int.induction_on with
      | zero => simp [norm_one]
      | succ i ih => rw [zpow_add_one, Units.val_mul, norm_mul, ih, hW, one_mul]
      | pred i ih =>
        rw [zpow_sub_one, Units.val_mul, norm_mul, ih, one_mul]
        have hm : norm (W : R4) * norm (↑W⁻¹ : R4) = 1 := by rw [← norm_mul, Units.mul_inv, norm_one]
        rw [hW, one_mul] at hm; exact hm
    change norm ((v : R4) * ((UUnit ^ p : R4ˣ) : R4) * ((VUnit ^ q : R4ˣ) : R4)) = 1
    rw [norm_mul, norm_mul, hv_norm, hpow_norm UUnit hnormU p, hpow_norm VUnit hnormV q]; norm_num
  set dp : ℝ := (p : ℝ) - p0
  set dq : ℝ := (q : ℝ) - q0
  have hv1_pos' : 0 < evalR1 (v : R4) := hv1_pos
  have hv2_pos' : 0 < evalR2 (v : R4) := hv2_pos
  have hlogx1 : Real.log (evalR1 (x : R4)) = dp * lU1 + dq * lV1 := by
    change Real.log (evalR1 ((v : R4) * ((UUnit ^ p : R4ˣ) : R4) * ((VUnit ^ q : R4ˣ) : R4))) = _
    rw [map_mul, map_mul, heval_pow evalR1 UUnit hU1_pos, heval_pow evalR1 VUnit hV1_pos,
        show (UUnit : R4) = U from rfl, show (VUnit : R4) = V from rfl,
        Real.log_mul (mul_pos hv1_pos' (zpow_pos hU1_pos p)).ne' (zpow_pos hV1_pos q).ne',
        Real.log_mul hv1_pos'.ne' (zpow_pos hU1_pos p).ne', Real.log_zpow, Real.log_zpow]
    have hlin : p0 * lU1 + q0 * lV1 = b1 := by
      dsimp only [p0, q0]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet_ne]
      dsimp only [det]; ring
    have h1 : Real.log (evalR1 (v : R4)) = -b1 := by dsimp [b1]; ring
    change Real.log (evalR1 (v : R4)) + (p : ℝ) * lU1 + (q : ℝ) * lV1 = dp * lU1 + dq * lV1
    rw [h1]; dsimp [dp, dq]; linear_combination hlin
  have hlogx2 : Real.log (evalR2 (x : R4)) = dp * lU2 + dq * lV2 := by
    change Real.log (evalR2 ((v : R4) * ((UUnit ^ p : R4ˣ) : R4) * ((VUnit ^ q : R4ˣ) : R4))) = _
    rw [map_mul, map_mul, heval_pow evalR2 UUnit hU2_pos, heval_pow evalR2 VUnit hV2_pos,
        show (UUnit : R4) = U from rfl, show (VUnit : R4) = V from rfl,
        Real.log_mul (mul_pos hv2_pos' (zpow_pos hU2_pos p)).ne' (zpow_pos hV2_pos q).ne',
        Real.log_mul hv2_pos'.ne' (zpow_pos hU2_pos p).ne', Real.log_zpow, Real.log_zpow]
    have hlin : p0 * lU2 + q0 * lV2 = b2 := by
      dsimp only [p0, q0]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet_ne]
      dsimp only [det]; ring
    have h2 : Real.log (evalR2 (v : R4)) = -b2 := by dsimp [b2]; ring
    change Real.log (evalR2 (v : R4)) + (p : ℝ) * lU2 + (q : ℝ) * lV2 = dp * lU2 + dq * lV2
    rw [h2]; dsimp [dp, dq]; linear_combination hlin
  have h1_bd_abs : |Real.log (evalR1 (x : R4))| ≤ (-lU1 - lV1) / 2 := by
    rw [hlogx1]
    have htri : |dp * lU1 + dq * lV1| ≤ |dp| * |lU1| + |dq| * |lV1| := by
      simpa [abs_mul] using abs_add_le (dp * lU1) (dq * lV1)
    rw [abs_of_neg hlU1_neg, abs_of_neg hlV1_neg] at htri
    nlinarith only [htri, hp_bd, hq_bd, hlU1_neg, hlV1_neg]
  have h2_bd_abs : |Real.log (evalR2 (x : R4))| ≤ (lU2 + lV2) / 2 := by
    rw [hlogx2]
    have htri : |dp * lU2 + dq * lV2| ≤ |dp| * |lU2| + |dq| * |lV2| := by
      simpa [abs_mul] using abs_add_le (dp * lU2) (dq * lV2)
    rw [abs_of_pos hlU2_pos, abs_of_pos hlV2_pos] at htri
    nlinarith only [htri, hp_bd, hq_bd, hlU2_pos, hlV2_pos]
  have hlog_inv_U1V1 : Real.log ((evalR1 U * evalR1 V)⁻¹) = -lU1 - lV1 := by
    rw [Real.log_inv, Real.log_mul hU1_pos.ne' hV1_pos.ne']; ring
  have hlog_U2V2 : Real.log (evalR2 U * evalR2 V) = lU2 + lV2 :=
    Real.log_mul hU2_pos.ne' hV2_pos.ne'
  have hU1V1_inv_le : (evalR1 U * evalR1 V)⁻¹ ≤ 14.5 ^ 2 := by
    have hprod_lo : (0.00959 * 0.5022 : ℝ) < evalR1 U * evalR1 V :=
      mul_lt_mul'' hUr1.1 hVr1.1 (by norm_num) (by norm_num)
    have hinv_lt : (evalR1 U * evalR1 V)⁻¹ < (0.00959 * 0.5022 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hprod_lo
    have hnum : (0.00959 * 0.5022 : ℝ)⁻¹ ≤ 14.5 ^ 2 := by norm_num
    linarith only [hinv_lt, hnum]
  have hx1_hi : evalR1 (x : R4) ≤ 14.5 := by
    have h1 : Real.log (evalR1 (x : R4) ^ 2) ≤ Real.log ((evalR1 U * evalR1 V)⁻¹) := by
      rw [Real.log_pow, hlog_inv_U1V1]; push_cast; linarith only [(abs_le.mp h1_bd_abs).2]
    have h2 := (Real.log_le_log_iff (sq_pos_of_pos hx1_pos) (inv_pos.mpr (mul_pos hU1_pos hV1_pos))).mp h1
    nlinarith only [h2, hU1V1_inv_le, hx1_pos]
  have hx1_lo : (1 / 14.5 : ℝ) ≤ evalR1 (x : R4) := by
    have h1 : Real.log ((evalR1 (x : R4))⁻¹ ^ 2) ≤ Real.log ((evalR1 U * evalR1 V)⁻¹) := by
      rw [Real.log_pow, Real.log_inv, hlog_inv_U1V1]; push_cast; linarith only [(abs_le.mp h1_bd_abs).1]
    have h2 := (Real.log_le_log_iff (sq_pos_of_pos (inv_pos.mpr hx1_pos)) (inv_pos.mpr (mul_pos hU1_pos hV1_pos))).mp h1
    have hinv_le : (evalR1 (x : R4))⁻¹ ≤ 14.5 := by nlinarith only [h2, inv_pos.mpr hx1_pos, hU1V1_inv_le]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 14.5)).mpr (by
      have := mul_le_mul_of_nonneg_left hinv_le hx1_pos.le
      rw [mul_inv_cancel₀ hx1_pos.ne'] at this; linarith only [this])
  have hx2_hi : evalR2 (x : R4) ≤ 10.5 := by
    have h1 : Real.log (evalR2 (x : R4) ^ 2) ≤ Real.log (evalR2 U * evalR2 V) := by
      rw [Real.log_pow, hlog_U2V2]; push_cast; linarith only [(abs_le.mp h2_bd_abs).2]
    have h2 := (Real.log_le_log_iff (sq_pos_of_pos hx2_pos) (mul_pos hU2_pos hV2_pos)).mp h1
    have h3 : evalR2 U * evalR2 V ≤ 10.5 ^ 2 := by nlinarith only [hUr2.2, hVr2.2, hU2_pos, hV2_pos]
    nlinarith only [h2, h3, hx2_pos]
  have hx2_lo : (1 / 10.5 : ℝ) ≤ evalR2 (x : R4) := by
    have h1 : Real.log ((evalR2 (x : R4))⁻¹ ^ 2) ≤ Real.log (evalR2 U * evalR2 V) := by
      rw [Real.log_pow, Real.log_inv, hlog_U2V2]; push_cast; linarith only [(abs_le.mp h2_bd_abs).1]
    have h2 := (Real.log_le_log_iff (sq_pos_of_pos (inv_pos.mpr hx2_pos)) (mul_pos hU2_pos hV2_pos)).mp h1
    have h3 : evalR2 U * evalR2 V ≤ 10.5 ^ 2 := by nlinarith only [hUr2.2, hVr2.2, hU2_pos, hV2_pos]
    have hinv_le : (evalR2 (x : R4))⁻¹ ≤ 10.5 := by nlinarith only [h2, h3, inv_pos.mpr hx2_pos]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 10.5)).mpr (by
      have := mul_le_mul_of_nonneg_left hinv_le hx2_pos.le
      rw [mul_inv_cancel₀ hx2_pos.ne'] at this; linarith)
  have hxc_hi : ‖evalC (x : R4)‖ ≤ 6.2 := by
    have hprod_x : evalR1 (x : R4) * evalR2 (x : R4) * ‖evalC (x : R4)‖ ^ 2 = 1 := by
      have h := norm_eq_prod_roots (x : R4)
      have hns : (evalC (x : R4)).re ^ 2 + (evalC (x : R4)).im ^ 2 = ‖evalC (x : R4)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hx_norm, Int.cast_one, hns] at h
      exact h.symm
    have hns_pos : 0 < ‖evalC (x : R4)‖ ^ 2 := by
      by_contra hle; have h0 : ‖evalC (x : R4)‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
      rw [h0] at hprod_x; norm_num at hprod_x
    have hlogc : 2 * Real.log ‖evalC (x : R4)‖ =
        -(dp * (lU1 + lU2) + dq * (lV1 + lV2)) := by
      have h1 : Real.log (evalR1 (x : R4) * evalR2 (x : R4) * ‖evalC (x : R4)‖ ^ 2) = 0 := by
        rw [hprod_x, Real.log_one]
      rw [Real.log_mul (mul_pos hx1_pos hx2_pos).ne' hns_pos.ne',
          Real.log_mul hx1_pos.ne' hx2_pos.ne', hlogx1, hlogx2, Real.log_pow] at h1
      push_cast at h1; linarith only [h1]
    have hsum_bd : 4 * Real.log (‖evalC (x : R4)‖) ≤ |lU1 + lU2| + |lV1 + lV2| := by
      have htri : |dp * (lU1 + lU2) + dq * (lV1 + lV2)| ≤ |dp| * |lU1 + lU2| + |dq| * |lV1 + lV2| := by
        simpa [abs_mul] using abs_add_le (dp * (lU1 + lU2)) (dq * (lV1 + lV2))
      have hneg : -(dp * (lU1 + lU2) + dq * (lV1 + lV2)) ≤ |dp * (lU1 + lU2) + dq * (lV1 + lV2)| :=
        neg_le_abs _
      nlinarith only [hlogc, htri, hneg, hp_bd, hq_bd, abs_nonneg (lU1 + lU2), abs_nonneg (lV1 + lV2)]
    have hlU12_neg : lU1 + lU2 < 0 := by
      rw [show lU1 + lU2 = Real.log (evalR1 U * evalR2 U) from (Real.log_mul hU1_pos.ne' hU2_pos.ne').symm]
      exact Real.log_neg (mul_pos hU1_pos hU2_pos) (by nlinarith only [hUr1.2, hUr2.2, hU1_pos, hU2_pos])
    have hlV12_pos : 0 < lV1 + lV2 := by
      rw [show lV1 + lV2 = Real.log (evalR1 V * evalR2 V) from (Real.log_mul hV1_pos.ne' hV2_pos.ne').symm]
      exact Real.log_pos (by nlinarith only [hVr1.1, hVr2.1, hV1_pos, hV2_pos])
    have hrhs_eq : |lU1 + lU2| + |lV1 + lV2| =
        Real.log (evalR1 V * evalR2 V / (evalR1 U * evalR2 U)) := by
      rw [abs_of_neg hlU12_neg, abs_of_pos hlV12_pos,
          Real.log_div (mul_pos hV1_pos hV2_pos).ne' (mul_pos hU1_pos hU2_pos).ne',
          Real.log_mul hV1_pos.ne' hV2_pos.ne', Real.log_mul hU1_pos.ne' hU2_pos.ne']
      ring
    rw [hrhs_eq] at hsum_bd
    have hpow4 : ‖evalC (x : R4)‖ ^ 4 ≤ evalR1 V * evalR2 V / (evalR1 U * evalR2 U) := by
      have hc_pos : 0 < ‖evalC (x : R4)‖ := by nlinarith only [hns_pos, norm_nonneg (evalC (x : R4))]
      have h1 : Real.log (‖evalC (x : R4)‖ ^ 4) ≤ Real.log (evalR1 V * evalR2 V / (evalR1 U * evalR2 U)) := by
        rw [Real.log_pow]; push_cast; exact hsum_bd
      exact (Real.log_le_log_iff (pow_pos hc_pos 4)
        (div_pos (mul_pos hV1_pos hV2_pos) (mul_pos hU1_pos hU2_pos))).mp h1
    have hfrac_le : evalR1 V * evalR2 V / (evalR1 U * evalR2 U) ≤ 6.2 ^ 4 := by
      rw [div_le_iff₀ (mul_pos hU1_pos hU2_pos)]
      nlinarith only [hUr1.1, hUr2.1, hVr1.2, hVr2.2, hU1_pos, hU2_pos, hV1_pos, hV2_pos]
    have h4 : ‖evalC (x : R4)‖ ^ 4 ≤ 6.2 ^ 4 := le_trans hpow4 hfrac_le
    have hsq : ‖evalC (x : R4)‖ ^ 2 ≤ 6.2 ^ 2 := by nlinarith only [h4, sq_nonneg ‖evalC (x : R4)‖]
    nlinarith only [hsq, norm_nonneg (evalC (x : R4))]
  have hx_one : x = 1 := Units.ext (quartic_box_sound (x : R4) hx1_lo hx1_hi hx2_lo hx2_hi hxc_hi hx_norm)
  have hε_inv : ε⁻¹ = ε := by rcases hε with rfl | rfl <;> exact Units.ext (by ext <;> decide)
  refine ⟨ε, -p, -q, hε, ?_⟩
  calc u = ε * v := by simp [v, ← mul_assoc, show ε * ε = 1 from by rcases hε with rfl | rfl <;> ext <;> decide]
    _ = ε * (x * (VUnit ^ q)⁻¹ * (UUnit ^ p)⁻¹) := by simp [x, mul_assoc]
    _ = ε * UUnit ^ (-p) * VUnit ^ (-q) := by
      rw [hx_one, one_mul, zpow_neg, zpow_neg, mul_comm ((VUnit ^ q)⁻¹), ← mul_assoc]

/-! ### Final congruence descent: `n⁴ - 6n²m² - 4nm³ - 3m⁴ = 1 → m = 0 ∧ (n = 1 ∨ n = -1)` -/

private lemma mod4_table_check :
    (∀ (i : Fin 2) (j : Fin 4) (e : Bool),
      let p : R4Of (ZMod 4) :=
        R4Of.mapHom (Int.castRingHom (ZMod 4)) (A ^ i.val * C ^ j.val * (if e then B else 1))
      (p.c == 0 && p.d == 0) = false ∨ (i.val == 0 && j.val == 0 && e == false)) := by
  decide

private lemma intCast_zmod_eq_zero_R4 (n : ℕ) :
    ((n : ℤ) : R4Of (ZMod n)) = 0 := by
  ext
  · change ((n : ℤ) : ZMod n) = 0; simp
  · rfl
  · rfl
  · rfl

private lemma one_add_two_pow_zpow_mod (s : ℕ) (U : R4ˣ) (Z : R4)
    (hU : (U : R4) = 1 + (4 : R4) * Z) (q : ℤ) :
    R4Of.mapHom (Int.castRingHom (ZMod (2 ^ (s + 3)))) ((U ^ (2 ^ s * q) : R4ˣ) : R4) =
      1 + ((2 ^ (s + 2) * q : ℤ) : R4Of (ZMod (2 ^ (s + 3)))) *
        R4Of.mapHom (Int.castRingHom (ZMod (2 ^ (s + 3)))) Z := by
  let M : ℕ := 2 ^ (s + 3)
  let φ : R4 →+* R4Of (ZMod M) := R4Of.mapHom (Int.castRingHom (ZMod M))
  have hchar : ((M : ℤ) : R4Of (ZMod M)) = 0 := intCast_zmod_eq_zero_R4 M
  have h2pow_sq : ((2 ^ (s + 2) : ℤ) : R4Of (ZMod M)) * ((2 ^ (s + 2) : ℤ) : R4Of (ZMod M)) = 0 := by
    have hdvd : (M : ℤ) ∣ (2 : ℤ) ^ (s + 2) * 2 ^ (s + 2) := by
      dsimp [M]; rw [← pow_add]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨t, ht⟩ := hdvd
    rw [← Int.cast_mul, ht, Int.cast_mul, hchar, zero_mul]
  have hbase : ∀ k : ℕ,
      R4Of.mapHom (Int.castRingHom (ZMod (2 ^ (k + 3)))) ((U : R4) ^ (2 ^ k)) =
        1 + ((2 ^ (k + 2) : ℤ) : R4Of (ZMod (2 ^ (k + 3)))) *
          R4Of.mapHom (Int.castRingHom (ZMod (2 ^ (k + 3)))) Z := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, pow_one, hU, map_add, map_one, map_mul, map_ofNat]
      norm_num
    | succ j ih =>
      have hdiv : ∀ a b : R4,
          R4Of.mapHom (Int.castRingHom (ZMod (2 ^ (j + 3)))) a =
          R4Of.mapHom (Int.castRingHom (ZMod (2 ^ (j + 3)))) b →
          ∃ W : R4, a = b + ((2 ^ (j + 3) : ℤ) : R4) * W := by
        intro a b hab
        have hcoord : ∀ x : ℤ, ((x : ℤ) : ZMod (2 ^ (j + 3))) = 0 →
            ∃ t : ℤ, x = (2 ^ (j + 3) : ℤ) * t := by
          intro x hx
          have : ((2 ^ (j + 3) : ℕ) : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x _).mp hx
          exact ⟨this.choose, by simpa using this.choose_spec⟩
        obtain ⟨wa, hwa⟩ := hcoord (a.a - b.a) (by
          have := congrArg R4Of.a hab; simp [R4Of.mapHom] at this
          rw [Int.cast_sub]; exact sub_eq_zero.mpr this)
        obtain ⟨wb, hwb⟩ := hcoord (a.b - b.b) (by
          have := congrArg R4Of.b hab; simp [R4Of.mapHom] at this
          rw [Int.cast_sub]; exact sub_eq_zero.mpr this)
        obtain ⟨wc, hwc⟩ := hcoord (a.c - b.c) (by
          have := congrArg R4Of.c hab; simp [R4Of.mapHom] at this
          rw [Int.cast_sub]; exact sub_eq_zero.mpr this)
        obtain ⟨wd, hwd⟩ := hcoord (a.d - b.d) (by
          have := congrArg R4Of.d hab; simp [R4Of.mapHom] at this
          rw [Int.cast_sub]; exact sub_eq_zero.mpr this)
        refine ⟨⟨wa, wb, wc, wd⟩, ?_⟩
        ext <;> simp only [R4Of.add_a, R4Of.add_b, R4Of.add_c, R4Of.add_d,
                           R4Of.mul_a, R4Of.mul_b, R4Of.mul_c, R4Of.mul_d,
                           R4Of.intCast_a, R4Of.intCast_b, R4Of.intCast_c, R4Of.intCast_d,
                           mul_zero, zero_mul, add_zero] <;> push_cast <;> linarith
      obtain ⟨W, hW⟩ := hdiv ((U : R4) ^ (2 ^ j)) (1 + ((2 ^ (j + 2) : ℤ) : R4) * Z) (by
        rw [map_add, map_one, map_mul, map_intCast]; exact ih)
      rw [show (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 from pow_succ 2 j, pow_mul, hW,
          show j + 1 + 2 = j + 3 by omega, show j + 1 + 3 = j + 4 by omega]
      let ψ := R4Of.mapHom (Int.castRingHom (ZMod (2 ^ (j + 4))))
      have h0 : ((2 ^ (j + 4) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) = 0 := by
        rw [show (2 ^ (j + 4) : ℤ) = ((2 ^ (j + 4) : ℕ) : ℤ) by push_cast; rfl]
        exact intCast_zmod_eq_zero_R4 (2 ^ (j + 4))
      have htwo_mul_j3 : (2 : R4Of (ZMod (2 ^ (j + 4)))) * ((2 ^ (j + 3) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) = 0 := by
        rw [show (2 : R4Of (ZMod (2 ^ (j + 4)))) = ((2 : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) by push_cast; rfl,
            ← Int.cast_mul, show (2 : ℤ) * 2 ^ (j + 3) = 2 ^ (j + 4) by rw [← pow_succ'], h0]
      have htwo_mul_j2 : (2 : R4Of (ZMod (2 ^ (j + 4)))) * ((2 ^ (j + 2) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) =
          ((2 ^ (j + 3) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) := by
        rw [show (2 : R4Of (ZMod (2 ^ (j + 4)))) = ((2 : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) by push_cast; rfl,
            ← Int.cast_mul, show (2 : ℤ) * 2 ^ (j + 2) = 2 ^ (j + 3) by rw [← pow_succ']]
      have hsq_j2 : ((2 ^ (j + 2) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) * ((2 ^ (j + 2) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) = 0 := by
        rw [← Int.cast_mul, ← pow_add]
        obtain ⟨t, ht⟩ : (2 : ℤ) ^ (j + 4) ∣ 2 ^ (j + 2 + (j + 2)) := pow_dvd_pow 2 (by omega)
        rw [ht, Int.cast_mul, h0, zero_mul]
      have hmul_j23 : ((2 ^ (j + 2) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) * ((2 ^ (j + 3) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) = 0 := by
        rw [← Int.cast_mul, ← pow_add]
        obtain ⟨t, ht⟩ : (2 : ℤ) ^ (j + 4) ∣ 2 ^ (j + 2 + (j + 3)) := pow_dvd_pow 2 (by omega)
        rw [ht, Int.cast_mul, h0, zero_mul]
      have hsq_j3 : ((2 ^ (j + 3) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) * ((2 ^ (j + 3) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) = 0 := by
        rw [← Int.cast_mul, ← pow_add]
        obtain ⟨t, ht⟩ : (2 : ℤ) ^ (j + 4) ∣ 2 ^ (j + 3 + (j + 3)) := pow_dvd_pow 2 (by omega)
        rw [ht, Int.cast_mul, h0, zero_mul]
      change ψ ((1 + ((2 ^ (j + 2) : ℤ) : R4) * Z + ((2 ^ (j + 3) : ℤ) : R4) * W) ^ 2) =
        1 + ((2 ^ (j + 3) : ℤ) : R4Of (ZMod (2 ^ (j + 4)))) * ψ Z
      rw [sq, map_mul, map_add, map_add, map_one, map_mul, map_mul, map_intCast, map_intCast]
      linear_combination ψ Z * htwo_mul_j2 + ψ W * htwo_mul_j3 +
        (ψ Z) ^ 2 * hsq_j2 + 2 * ψ Z * ψ W * hmul_j23 + (ψ W) ^ 2 * hsq_j3
  set u0 : R4Of (ZMod M) := φ ((U ^ (2 ^ s) : R4ˣ) : R4)
  have hu0 : u0 = 1 + ((2 ^ (s + 2) : ℤ) : R4Of (ZMod M)) * φ Z := by
    have := hbase s
    simpa [u0, φ, M, map_add, map_one, map_mul, map_intCast, Units.val_pow_eq_pow_val] using this
  have hu0_nat : ∀ n : ℕ, u0 ^ n = 1 + ((2 ^ (s + 2) * (n : ℤ) : ℤ) : R4Of (ZMod M)) * φ Z := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, hu0]
      have hsq := h2pow_sq
      push_cast at hsq ⊢
      linear_combination (m : R4Of (ZMod M)) * (φ Z) ^ 2 * hsq
  have hcast_eq : φ ((U ^ (2 ^ s * q) : R4ˣ) : R4) =
      1 + ((2 ^ (s + 2) * q : ℤ) : R4Of (ZMod M)) * φ Z := by
    rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
    · have hpow : ((U ^ (2 ^ s * (n : ℤ)) : R4ˣ) : R4) = ((U ^ (2 ^ s) : R4ˣ) : R4) ^ n := by
        rw [zpow_mul, zpow_natCast]; exact Units.val_pow_eq_pow_val _ _
      rw [hpow, map_pow]; exact hu0_nat n
    · have hmul : ((U ^ (2 ^ s * -(n : ℤ)) : R4ˣ) : R4) * ((U ^ (2 ^ s) : R4ˣ) : R4) ^ n = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast U (2 ^ s), ← zpow_mul,
            ← Units.val_mul, ← zpow_add,
            show ((2 : ℤ) ^ s * -(n : ℤ)) + (((2 ^ s : ℕ) : ℤ) * (n : ℤ)) = 0 by push_cast; ring,
            zpow_zero, Units.val_one]
      have hmul' : φ ((U ^ (2 ^ s * -(n : ℤ)) : R4ˣ) : R4) * u0 ^ n = 1 := by
        have := congrArg φ hmul; simpa [map_mul, map_one, map_pow, u0] using this
      have hinv : (1 + ((2 ^ (s + 2) * -(n : ℤ) : ℤ) : R4Of (ZMod M)) * φ Z) * u0 ^ n = 1 := by
        rw [hu0_nat n]
        have hsq := h2pow_sq
        push_cast at hsq ⊢
        linear_combination -(n : R4Of (ZMod M)) ^ 2 * (φ Z) ^ 2 * hsq
      calc φ ((U ^ (2 ^ s * -(n : ℤ)) : R4ˣ) : R4)
          = φ ((U ^ (2 ^ s * -(n : ℤ)) : R4ˣ) : R4) * 1 := (mul_one _).symm
        _ = φ ((U ^ (2 ^ s * -(n : ℤ)) : R4ˣ) : R4) * (u0 ^ n *
              (1 + ((2 ^ (s + 2) * -(n : ℤ) : ℤ) : R4Of (ZMod M)) * φ Z)) := by
            rw [mul_comm (u0 ^ n), hinv]
        _ = (φ ((U ^ (2 ^ s * -(n : ℤ)) : R4ˣ) : R4) * u0 ^ n) *
              (1 + ((2 ^ (s + 2) * -(n : ℤ) : ℤ) : R4Of (ZMod M)) * φ Z) := by ring
        _ = 1 + ((2 ^ (s + 2) * -(n : ℤ) : ℤ) : R4Of (ZMod M)) * φ Z := by rw [hmul', one_mul]
  exact hcast_eq

private lemma extract_two (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ (s : ℕ) (a0 b0 : ℤ), a = 2 ^ s * a0 ∧ b = 2 ^ s * b0 ∧ (Odd a0 ∨ Odd b0) := by
  suffices ∀ k : ℕ, ∀ x y : ℤ, x.natAbs + y.natAbs ≤ k → (x ≠ 0 ∨ y ≠ 0) →
      ∃ (s : ℕ) (x0 y0 : ℤ), x = 2 ^ s * x0 ∧ y = 2 ^ s * y0 ∧ (Odd x0 ∨ Odd y0) from
    this (a.natAbs + b.natAbs) a b le_rfl h
  intro k; induction k with
  | zero => intro x y hxy hne; rcases hne with h | h <;> omega
  | succ m ih =>
    intro x y hxy hne
    by_cases hx : Odd x
    · exact ⟨0, x, y, by simp, by simp, Or.inl hx⟩
    · by_cases hy : Odd y
      · exact ⟨0, x, y, by simp, by simp, Or.inr hy⟩
      · have hx2 : Even x := Int.not_odd_iff_even.mp hx
        have hy2 : Even y := Int.not_odd_iff_even.mp hy
        obtain ⟨x1, hx1⟩ := hx2; obtain ⟨y1, hy1⟩ := hy2
        have hsum : x1.natAbs + y1.natAbs ≤ m := by
          have : x.natAbs = 2 * x1.natAbs := by rw [show x = 2 * x1 by omega, Int.natAbs_mul]; norm_num
          have : y.natAbs = 2 * y1.natAbs := by rw [show y = 2 * y1 by omega, Int.natAbs_mul]; norm_num
          rcases hne with h | h <;> omega
        have hne1 : x1 ≠ 0 ∨ y1 ≠ 0 := by rcases hne with h | h <;> omega
        obtain ⟨s, x0, y0, hxx, hyy, hodd⟩ := ih x1 y1 hsum hne1
        exact ⟨s + 1, x0, y0, by rw [pow_succ', mul_assoc, ← hxx]; omega,
               by rw [pow_succ', mul_assoc, ← hyy]; omega, hodd⟩

private theorem quartic_thue_1 {n m : ℤ}
    (h : n ^ 4 - 6 * n ^ 2 * m ^ 2 - 4 * n * m ^ 3 - 3 * m ^ 4 = 1) :
    m = 0 ∧ (n = 1 ∨ n = -1) := by
  let x : R4 := ⟨n, -m, 0, 0⟩
  have hx_norm : norm x = 1 := by rw [norm_linear]; exact h
  have hx_unit : IsUnit x := isUnit_of_norm_eq_one hx_norm
  let u : R4ˣ := hx_unit.unit
  have hu_val : (u : R4) = x := rfl
  obtain ⟨ε, r, s, hε, hu_eq⟩ := norm_one_unit_eq_pm_pow_U_V u (by rwa [hu_val])
  let k : ℤ := -(r + s)
  let i : ℤ := k / 2
  let e : ℤ := k % 2
  let j : ℤ := i + s
  have he_cases : e = 0 ∨ e = 1 := by omega
  have hAB : UUnit ^ r * VUnit ^ s = AUnit ^ i * CUnit ^ j * BUnit ^ e := by
    rw [U_eq_Binv, V_eq_CBinv]
    have h1 : BUnit⁻¹ ^ r * (CUnit * BUnit⁻¹) ^ s = CUnit ^ s * BUnit ^ k := by
      rw [mul_zpow, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg]
      calc BUnit ^ (-r) * (CUnit ^ s * BUnit ^ (-s))
          = CUnit ^ s * (BUnit ^ (-r) * BUnit ^ (-s)) := by ac_rfl
        _ = CUnit ^ s * BUnit ^ k := by rw [← zpow_add]; congr 2; dsimp [k]; ring
    have h2 : BUnit ^ k = (AUnit * CUnit) ^ i * BUnit ^ e := by
      rw [show k = 2 * i + e by omega, zpow_add, zpow_mul, zpow_two, ← sq, B_sq_eq_AC]
    rw [h1, h2, mul_zpow]
    have hC_add : CUnit ^ s * CUnit ^ i = CUnit ^ j := by rw [← zpow_add]; congr 1; dsimp [j]; ring
    calc CUnit ^ s * (AUnit ^ i * CUnit ^ i * BUnit ^ e)
        = AUnit ^ i * (CUnit ^ s * CUnit ^ i) * BUnit ^ e := by ac_rfl
      _ = AUnit ^ i * CUnit ^ j * BUnit ^ e := by rw [hC_add]
  have hmod4 : ∃ (a b : ℤ), i = 2 * a ∧ j = 4 * b ∧ e = 0 := by
    let φ4 : R4 →+* R4Of (ZMod 4) := R4Of.mapHom (Int.castRingHom (ZMod 4))
    have hA2_1 : φ4 ((AUnit ^ 2 : R4ˣ) : R4) = 1 := by
      change φ4 (A * A) = 1; ext <;> decide
    have hC4_1 : φ4 ((CUnit ^ 4 : R4ˣ) : R4) = 1 := by
      change φ4 (C * C * C * C) = 1; ext <;> decide
    have hA_pow : ∀ t : ℤ, φ4 ((AUnit ^ t : R4ˣ) : R4) = φ4 (A ^ (t % 2).toNat) := by
      intro t
      have ht : t = 2 * (t / 2) + t % 2 := by omega
      have hrem : φ4 ((AUnit ^ (2 * (t / 2)) : R4ˣ) : R4) = 1 := by
        rw [zpow_mul]
        induction (t / 2) using Int.induction_on with
        | zero => simp
        | succ q ih => rw [zpow_add_one, Units.val_mul, map_mul, ih, one_mul]; exact hA2_1
        | pred q ih =>
          rw [zpow_sub_one, Units.val_mul, map_mul, ih, one_mul]
          have hm : φ4 ((AUnit ^ 2 : R4ˣ) : R4) * φ4 (↑(AUnit ^ 2)⁻¹ : R4) = 1 := by
            rw [← map_mul, Units.mul_inv, map_one]
          rwa [hA2_1, one_mul] at hm
      rw [ht, zpow_add, Units.val_mul, map_mul, hrem, one_mul]
      have : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> simp; rfl
    have hC_pow : ∀ t : ℤ, φ4 ((CUnit ^ t : R4ˣ) : R4) = φ4 (C ^ (t % 4).toNat) := by
      intro t
      have ht : t = 4 * (t / 4) + t % 4 := by omega
      have hrem : φ4 ((CUnit ^ (4 * (t / 4)) : R4ˣ) : R4) = 1 := by
        rw [zpow_mul]
        induction (t / 4) using Int.induction_on with
        | zero => simp
        | succ q ih => rw [zpow_add_one, Units.val_mul, map_mul, ih, one_mul]; exact hC4_1
        | pred q ih =>
          rw [zpow_sub_one, Units.val_mul, map_mul, ih, one_mul]
          have hm : φ4 ((CUnit ^ 4 : R4ˣ) : R4) * φ4 (↑(CUnit ^ 4)⁻¹ : R4) = 1 := by
            rw [← map_mul, Units.mul_inv, map_one]
          rwa [hC4_1, one_mul] at hm
      rw [ht, zpow_add, Units.val_mul, map_mul, hrem, one_mul]
      have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] <;> simp [pow_succ, mul_assoc] <;> rfl
    have hx_mod4 : φ4 ((AUnit ^ i * CUnit ^ j * BUnit ^ e : R4ˣ) : R4) =
        φ4 ((ε : R4) * x) := by
      have h1 : (AUnit ^ i * CUnit ^ j * BUnit ^ e : R4ˣ) = ε * u := by
        rw [← hAB, hu_eq]
        have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> exact Units.ext (by ext <;> decide)
        calc UUnit ^ r * VUnit ^ s = (ε * ε) * (UUnit ^ r * VUnit ^ s) := by rw [hε2, one_mul]
          _ = ε * (ε * UUnit ^ r * VUnit ^ s) := by ac_rfl
      rw [h1, Units.val_mul, hu_val]
    have hcd0 : (φ4 ((AUnit ^ i * CUnit ^ j * BUnit ^ e : R4ˣ) : R4)).c = 0 ∧
        (φ4 ((AUnit ^ i * CUnit ^ j * BUnit ^ e : R4ˣ) : R4)).d = 0 := by
      rw [hx_mod4]
      rcases hε with rfl | rfl <;> simp [φ4, R4Of.mapHom, x]
    have hprod_eq : φ4 ((AUnit ^ i * CUnit ^ j * BUnit ^ e : R4ˣ) : R4) =
        φ4 (A ^ (i % 2).toNat * C ^ (j % 4).toNat * (if e = 1 then B else 1)) := by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, hA_pow i, hC_pow j,
          map_mul, map_mul]
      congr 1
      rcases he_cases with h | h <;> rw [h] <;> simp [BUnit]
    rw [hprod_eq] at hcd0
    have htbl := mod4_table_check ⟨(i % 2).toNat, by omega⟩ ⟨(j % 4).toNat, by omega⟩ (decide (e = 1))
    dsimp only at htbl
    have he_ite : (if decide (e = 1) = true then B else 1) = (if e = 1 then B else 1) := by
      rcases he_cases with h | h <;> simp [h]
    rw [he_ite] at htbl
    rcases htbl with hbad | hgood
    · exfalso; rw [hcd0.1, hcd0.2] at hbad; norm_num at hbad
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_false_iff_not] at hgood
      refine ⟨i / 2, j / 4, by omega, by omega, ?_⟩
      rcases he_cases with h | h
      · exact h
      · exact absurd h hgood.2
  obtain ⟨a, b, hi_eq, hj_eq, he_eq⟩ := hmod4
  have hunit_eq : (ε : R4) * x = ((AUnit ^ 2) ^ a * (CUnit ^ 4) ^ b : R4ˣ) := by
    have h1 : ε * u = AUnit ^ i * CUnit ^ j * BUnit ^ e := by
      rw [← hAB, hu_eq]
      have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> exact Units.ext (by ext <;> decide)
      calc ε * (ε * UUnit ^ r * VUnit ^ s) = (ε * ε) * (UUnit ^ r * VUnit ^ s) := by ac_rfl
        _ = UUnit ^ r * VUnit ^ s := by rw [hε2, one_mul]
    rw [hi_eq, hj_eq, he_eq, zpow_zero, mul_one, zpow_mul, zpow_mul,
        zpow_two, ← sq, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast] at h1
    simpa [hu_val] using congrArg Units.val h1
  have hab0 : a = 0 ∧ b = 0 := by
    by_contra hne
    have hne_or : a ≠ 0 ∨ b ≠ 0 := by tauto
    obtain ⟨s0, a0, b0, ha_eq, hb_eq, hodd⟩ := extract_two a b hne_or
    let ZA : R4 := ⟨675, 592, 1080, -493⟩
    let ZC : R4 := ⟨109569, 98140, 177829, -75800⟩
    have hA2_Z : ((AUnit ^ 2 : R4ˣ) : R4) = 1 + (4 : R4) * ZA := by
      change A * A = 1 + (4 : R4) * ZA; ext <;> decide
    have hC4_Z : ((CUnit ^ 4 : R4ˣ) : R4) = 1 + (4 : R4) * ZC := by
      change C * C * C * C = 1 + (4 : R4) * ZC; ext <;> decide
    let M : ℕ := 2 ^ (s0 + 3)
    let φM : R4 →+* R4Of (ZMod M) := R4Of.mapHom (Int.castRingHom (ZMod M))
    have hA_mod := one_add_two_pow_zpow_mod s0 (AUnit ^ 2) ZA hA2_Z a0
    have hC_mod := one_add_two_pow_zpow_mod s0 (CUnit ^ 4) ZC hC4_Z b0
    have hprod_mod : φM (((AUnit ^ 2) ^ a * (CUnit ^ 4) ^ b : R4ˣ) : R4) =
        1 + ((2 ^ (s0 + 2) : ℤ) : R4Of (ZMod M)) *
          ((a0 : R4Of (ZMod M)) * φM ZA + (b0 : R4Of (ZMod M)) * φM ZC) := by
      rw [Units.val_mul, map_mul, ha_eq, hb_eq, hA_mod, hC_mod]
      have hsq : ((2 ^ (s0 + 2) : ℤ) : R4Of (ZMod M)) *
          ((2 ^ (s0 + 2) : ℤ) : R4Of (ZMod M)) = 0 := by
        rw [← Int.cast_mul, ← pow_add]
        obtain ⟨t, ht⟩ : (2 : ℤ) ^ (s0 + 3) ∣ 2 ^ (s0 + 2 + (s0 + 2)) := pow_dvd_pow 2 (by omega)
        rw [ht, Int.cast_mul]
        have h0 : ((2 ^ (s0 + 3) : ℤ) : R4Of (ZMod M)) = 0 := by
          rw [show (2 ^ (s0 + 3) : ℤ) = ((2 ^ (s0 + 3) : ℕ) : ℤ) by push_cast; rfl]
          exact intCast_zmod_eq_zero_R4 (2 ^ (s0 + 3))
        rw [h0, zero_mul]
      push_cast at hsq ⊢
      linear_combination (a0 : R4Of (ZMod M)) * (b0 : R4Of (ZMod M)) * φM ZA * φM ZC * hsq
    have hcd_zero : (φM (((AUnit ^ 2) ^ a * (CUnit ^ 4) ^ b : R4ˣ) : R4)).c = 0 ∧
        (φM (((AUnit ^ 2) ^ a * (CUnit ^ 4) ^ b : R4ˣ) : R4)).d = 0 := by
      rw [← hunit_eq]
      rcases hε with rfl | rfl <;> simp [φM, R4Of.mapHom, x]
    rw [hprod_mod] at hcd_zero
    have hc_dvd : ((M : ℕ) : ℤ) ∣ 2 ^ (s0 + 2) * (a0 * ZA.c + b0 * ZC.c) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by
        have h := hcd_zero.1
        simp only [R4Of.add_c, R4Of.one_c, zero_add, R4Of.mul_c, R4Of.intCast_a,
                   R4Of.intCast_b, R4Of.intCast_c, R4Of.intCast_d, zero_mul, mul_zero,
                   add_zero, φM, R4Of.mapHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                   Int.coe_castRingHom] at h
        simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using h)
    have hd_dvd : ((M : ℕ) : ℤ) ∣ 2 ^ (s0 + 2) * (a0 * ZA.d + b0 * ZC.d) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by
        have h := hcd_zero.2
        simp only [R4Of.add_d, R4Of.one_d, zero_add, R4Of.mul_d, R4Of.intCast_a,
                   R4Of.intCast_b, R4Of.intCast_c, R4Of.intCast_d, zero_mul, mul_zero,
                   add_zero, φM, R4Of.mapHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
                   Int.coe_castRingHom] at h
        simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using h)
    have h2_b0 : 2 ∣ b0 := by
      obtain ⟨t, ht⟩ := hc_dvd
      have hpos : (2 : ℤ) ^ (s0 + 2) ≠ 0 := by positivity
      have hsum : a0 * 1080 + b0 * 177829 = 2 * t := by
        dsimp [M, ZA, ZC] at ht
        rw [show (2 : ℤ) ^ (s0 + 3) = 2 ^ (s0 + 2) * 2 by rw [pow_succ], mul_assoc] at ht
        exact mul_left_cancel₀ hpos ht
      exact ⟨t - 540 * a0 - 88914 * b0, by omega⟩
    have h2_a0 : 2 ∣ a0 := by
      obtain ⟨t, ht⟩ := hd_dvd
      have hpos : (2 : ℤ) ^ (s0 + 2) ≠ 0 := by positivity
      have hsum : a0 * (-493) + b0 * (-75800) = 2 * t := by
        dsimp [M, ZA, ZC] at ht
        rw [show (2 : ℤ) ^ (s0 + 3) = 2 ^ (s0 + 2) * 2 by rw [pow_succ], mul_assoc] at ht
        exact mul_left_cancel₀ hpos ht
      exact ⟨-(t + 246 * a0 + 37900 * b0), by omega⟩
    rcases hodd with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨j, hj⟩ := h2_a0; omega
    · obtain ⟨j, hj⟩ := h2_b0; omega
  rw [hab0.1, hab0.2, zpow_zero, zpow_zero, one_mul] at hunit_eq
  rcases hε with rfl | rfl
  · simp only [Units.val_one, one_mul] at hunit_eq
    exact ⟨by have := congrArg R4Of.b hunit_eq; simp [x] at this; omega,
           Or.inl (by have := congrArg R4Of.a hunit_eq; simp [x] at this; exact this)⟩
  · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at hunit_eq
    exact ⟨by have := congrArg R4Of.b hunit_eq; simp [x] at this; omega,
           Or.inr (by have := congrArg R4Of.a hunit_eq; simp [x] at this; omega)⟩

end R4

private theorem mordell_D2_add_3_eq_4H3 {D H : ℤ} (hEq : D ^ 2 + 3 = 4 * H ^ 3) :
    H = 1 ∨ H = 7 := by
  obtain ⟨⟨i, hi⟩, β, hβ⟩ := ZMu.mordell_two_square_classes hEq
  interval_cases i
  · obtain ⟨m, n, hquart, hH⟩ := ZMu.case_i0_to_quartic hβ
    obtain ⟨hm, hn⟩ := R4.quartic_thue_1 hquart
    left; rw [hm] at hH; rcases hn with rfl | rfl <;> linarith
  · exact Or.inr (ZMu.case_i1_forces_H_eq_7 hβ)

private theorem thue_eq_one_solutions (X Y : ℤ) (hF : thueF X Y = 1) :
    (X, Y) ∈ ({(0, -1), (1, 0), (-1, 1), (1, -3), (2, 1), (-3, 2)} : Set (ℤ × ℤ)) := by
  have hMord : thueG X Y ^ 2 + 3 = 4 * thueH X Y ^ 3 := by
    have hid := fundamental_identity X Y; rw [hF] at hid; linarith
  have hH_cases : thueH X Y = 1 ∨ thueH X Y = 7 := mordell_D2_add_3_eq_4H3 hMord
  have hH_le : thueH X Y ≤ 7 := by omega
  have hXle : -3 ≤ X ∧ X ≤ 3 := by
    have h1 := three_X_sq_le_four_H X Y; constructor <;> nlinarith
  have hYle : -3 ≤ Y ∧ Y ≤ 3 := by
    have h1 := three_Y_sq_le_four_H X Y; constructor <;> nlinarith
  have hX1 := hXle.1; have hX2 := hXle.2
  have hY1 := hYle.1; have hY2 := hYle.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  interval_cases X <;> interval_cases Y <;> simp [thueF] at hF ⊢

theorem thue_solutions :
    ∀ (X Y : ℤ), IsCoprime X Y →
      (X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3 = 1 ∨ X ^ 3 - 3 * X * Y ^ 2 - Y ^ 3 = 3) →
      (X, Y) ∈ ({(0, -1), (1, 0), (-1, 1), (1, -3), (2, 1), (-3, 2),
                 (2, -1), (-1, -1), (-1, 2)} : Set (ℤ × ℤ)) := by
  intro X Y _ hF
  rcases hF with h1 | h3
  · have hm := thue_eq_one_solutions X Y h1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    tauto
  · have hm := thue_eq_three_solutions X Y h3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
    tauto

theorem classification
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
    (a = 2 ∨ a = 6860) :=
  CubicDescent.cubic_radical_classification_of_thue
    thue_solutions a hnc w om hw hom hKgen hLgen

theorem rational_multiple
    (a : ℤ) (hnc : ¬ ∃ c : ℤ, c ^ 3 = a)
    {K L : Type*} [Field K] [Field L]
    [Algebra ℚ K] [Algebra K L] [Algebra ℚ L] [IsScalarTower ℚ K L]
    (w : K) (om : L)
    (hw : w ^ 3 = (a : K))
    (hom : om ^ 2 + om + 1 = 0)
    (hKgen : Algebra.adjoin ℚ ({w} : Set K) = ⊤)
    (hLgen : Algebra.adjoin K ({om} : Set L) = ⊤) :
    (∃ q : ℚ, q ≠ 0 ∧ ∃ x : K, x ≠ 0 ∧ 1 - w = algebraMap ℚ K q * x ^ 3) ↔
    (a = 2 ∨ a = 6860) := by
  constructor
  · rintro ⟨q, hq, x, hx, e⟩
    exact (classification a hnc w om hw hom hKgen hLgen).mp
      (CubicDescent.conjugate_cube a hnc w om hw hom hKgen hLgen q hq x hx e)
  intro ha
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hne : 1 - w ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, one_pow] at hw
    exact hnc ⟨1, by rw [one_pow]; exact_mod_cast hw⟩
  suffices h : ∃ q : ℚ, q ≠ 0 ∧ ∃ x : K, 1 - w = algebraMap ℚ K q * x ^ 3 by
    obtain ⟨q, hq, x, e⟩ := h
    exact ⟨q, hq, x, fun hx => hne (by simpa [hx] using e), e⟩
  rcases ha with rfl | rfl
  · refine ⟨-1 / 9, by norm_num, w ^ 2 - w + 1, ?_⟩
    norm_num at hw ⊢
    linear_combination (w ^ 3 - 3 * w ^ 2 + 6 * w - 5) / 9 * hw
  · refine ⟨1 / 720, by norm_num, (w / 7) ^ 2 - 4 * (w / 7) - 20, ?_⟩
    norm_num at hw ⊢
    have hz : (w / 7) ^ 3 = 20 := by rw [div_pow, hw]; norm_num
    rw [CubicDescent.cubic_radical_6860_commring_identity K _ hz]
    ring

end CubicRadicals

assert_no_sorry CubicRadicals.thue_solutions
assert_no_sorry CubicRadicals.classification
assert_no_sorry CubicRadicals.rational_multiple
assert_no_sorry CubicDescent.infinite_rational_radical_family

#print axioms CubicRadicals.thue_solutions
#print axioms CubicRadicals.classification
#print axioms CubicRadicals.rational_multiple
#print axioms CubicDescent.infinite_rational_radical_family
