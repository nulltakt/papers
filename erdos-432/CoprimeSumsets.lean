import Mathlib
import Mathlib.Util.AssertNoSorry

/-! The finite ordered-pair bounds in *Ordered Representations in Coprime Sumsets*. -/

open Finset
open scoped Pointwise

namespace Erdos432

def divisiblePairs (A B : Finset ℕ) (d : ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ B).filter fun ab => d ∣ ab.1 + ab.2

/-- Reduction of the first coordinate modulo `d` is injective on pairs with sum divisible by `d`. -/
theorem divisiblePairs_card_le (A B : Finset ℕ) {d : ℕ} (hd : 1 < d)
    (hcop : ∀ s ∈ A + B, ∀ t ∈ A + B, s ≠ t → s.Coprime t) :
    (divisiblePairs A B d).card ≤ d := by
  have sameSum {s t : ℕ} (hs : s ∈ A + B) (ht : t ∈ A + B)
      (hds : d ∣ s) (hdt : d ∣ t) : s = t := by
    by_contra hne
    have dividesGcd := Nat.dvd_gcd hds hdt
    rw [(hcop s hs t ht hne).gcd_eq_one] at dividesGcd
    exact (not_le_of_gt hd) (Nat.le_of_dvd (by decide) dividesGcd)
  refine le_trans ?_ (card_range d).le
  refine card_le_card_of_injOn (fun ab => ab.1 % d) ?_ ?_
  · intro ab _
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · rintro ⟨a, b⟩ hpair ⟨a', b'⟩ hpair' hresidue
    obtain ⟨⟨ha, hb⟩, hsum⟩ : (a ∈ A ∧ b ∈ B) ∧ d ∣ a + b := by
      simpa only [divisiblePairs, mem_coe, mem_filter, mem_product] using hpair
    obtain ⟨⟨ha', hb'⟩, hsum'⟩ : (a' ∈ A ∧ b' ∈ B) ∧ d ∣ a' + b' := by
      simpa only [divisiblePairs, mem_coe, mem_filter, mem_product] using hpair'
    have congruent : a ≡ a' [MOD d] := hresidue
    have hcross : d ∣ a + b' := Nat.modEq_zero_iff_dvd.mp
      ((congruent.add_right b').trans (Nat.modEq_zero_iff_dvd.mpr hsum'))
    have cross_eq := sameSum (add_mem_add ha hb') (add_mem_add ha' hb') hcross hsum'
    have sums_eq := sameSum (add_mem_add ha hb) (add_mem_add ha' hb') hsum hsum'
    exact Prod.ext (by omega) (by omega)

/-- Each composite sum up to `Y` has a prime divisor at most `√Y`. -/
theorem compositePairs_card_le (A B : Finset ℕ) {Y : ℕ}
    (hposA : ∀ a ∈ A, 0 < a) (hposB : ∀ b ∈ B, 0 < b)
    (hcop : ∀ s ∈ A + B, ∀ t ∈ A + B, s ≠ t → s.Coprime t) :
    ((A ×ˢ B).filter (fun ab => ab.1 + ab.2 ≤ Y ∧ ¬ (ab.1 + ab.2).Prime)).card ≤
      ∑ p ∈ (range (Y.sqrt + 1)).filter Nat.Prime, p := by
  let smallPrimes := (range (Y.sqrt + 1)).filter Nat.Prime
  calc
    _ ≤ (smallPrimes.biUnion (divisiblePairs A B)).card := by
      apply card_le_card
      rintro ⟨a, b⟩ hab
      obtain ⟨⟨ha, hb⟩, hy, hnot⟩ := by
        simpa only [mem_filter, mem_product] using hab
      have sum_gt_one : 1 < a + b := by
        have a_pos := hposA a ha
        have b_pos := hposB b hb
        omega
      let p := (a + b).minFac
      have hp : p.Prime := Nat.minFac_prime sum_gt_one.ne'
      have square_le_sum : p ^ 2 ≤ a + b :=
        Nat.minFac_sq_le_self (by omega) hnot
      have p_le_sqrt : p ≤ Y.sqrt := Nat.le_sqrt.mpr (by
        simpa only [pow_two] using square_le_sum.trans hy)
      have hpMem : p ∈ smallPrimes := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
      have pairMem : (a, b) ∈ divisiblePairs A B p :=
        mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, Nat.minFac_dvd _⟩
      exact mem_biUnion.mpr ⟨p, hpMem, pairMem⟩
    _ ≤ ∑ p ∈ smallPrimes, (divisiblePairs A B p).card := card_biUnion_le
    _ ≤ ∑ p ∈ smallPrimes, p := sum_le_sum fun p hp =>
      divisiblePairs_card_le A B (mem_filter.mp hp).2.one_lt hcop

assert_no_sorry divisiblePairs_card_le
assert_no_sorry compositePairs_card_le

#print axioms divisiblePairs_card_le
#print axioms compositePairs_card_le

end Erdos432
