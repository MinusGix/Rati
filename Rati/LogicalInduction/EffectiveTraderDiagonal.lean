/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderValue
import Rati.LogicalInduction.OpenFrontier
import Rati.LogicalInduction.UniversalSums

/-!
# Computable trading on today's unresolved bit

A buyer of one share each day tests the total discount. Short sales
with bounded total discounted cost test whether a computable position
can grow without bound. Together these tests characterize safety,
even when traders alternate signs and reinvest their proceeds.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal

open Finset OpenFrontier
open scoped Groups.Program
open Groups.Program (sub_prim)

noncomputable def orders (a : ℕ → ℚ) : Trader ℕ ℚ := fun n => Finsupp.single n (a n)

/-- A date determines one rational quantity on the claim of that date. -/
noncomputable def traders : Set (Trader ℕ ℚ) :=
  Set.range (fun a : {a : ℕ → ℚ // Computable a} => orders a.val)

def discount (P : Market ℕ ℚ) (n : ℕ) : ℚ := 1 - P n n

variable {P : Market ℕ ℚ} {a d : ℕ → ℚ} {B : ℚ}

theorem orders_mem (comp : Computable a) : orders a ∈ traders := ⟨⟨a, comp⟩, rfl⟩

theorem traders_subset : traders ⊆ schedules ℕ := by
  rintro _ ⟨⟨a, comp⟩, rfl⟩
  refine ⟨fun n => [(n, a n)], Computable.list_cons.comp
    (Computable.id.pair comp) (Computable.const []), fun _ => ?_⟩
  simp [orders]

/-- Profit on the all-true world from trades strictly before n. -/
def mark (d a : ℕ → ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, a i * d i

/-- Only the last order differs between the two possible settlements. -/
theorem profit (P : Market ℕ ℚ) (a : ℕ → ℚ) (n : ℕ) {w : ℕ → Bool}
    (hw : w ∈ bits.atDay n) :
    worldProfit P bitPayoff (orders a) w n =
      if w n then mark (discount P) a (n + 1) else mark (discount P) a (n + 1) - a n := by
  have past : (∑ i ∈ range n, dayProfit P bitPayoff (orders a) w i) =
      mark (discount P) a n := by
    refine sum_congr rfl fun i hi => ?_
    simp [dayProfit, orders, bitPayoff, hw i (mem_range.mp hi), discount]
  rw [worldProfit, sum_range_succ, past]
  cases h : w n <;> simp [dayProfit, orders, bitPayoff, h, mark, discount, sum_range_succ]
  ring

theorem marks_iff (P : Market ℕ ℚ) (a : ℕ → ℚ) (r : ℚ → Prop) :
    (∀ n, ∀ w ∈ bits.atDay n, r (worldProfit P bitPayoff (orders a) w n)) ↔
      ∀ n, r (mark (discount P) a (n + 1)) ∧ r (mark (discount P) a (n + 1) - a n) := by
  constructor
  · intro all n
    have first (i : ℕ) (_ : i < n) : (fun _ => true) i = true := rfl
    have last : (fun i => decide (i < n)) ∈ bits.atDay n := fun i hi => by simp [hi]
    have pos := all n _ first
    have neg := all n _ last
    exact ⟨by simpa [profit P a n first] using pos, by simpa [profit P a n last] using neg⟩
  intro cases n w hw
  rw [profit _ _ _ hw]
  split
  · exact (cases n).1
  exact (cases n).2

private theorem upper (safe : IsLogicalInductorStream bits bitPayoff traders P)
    (comp : Computable a)
    (low : ∀ n, -B ≤ mark (discount P) a (n + 1) ∧ -B ≤ mark (discount P) a (n + 1) - a n) :
    ∃ C, ∀ n, mark (discount P) a (n + 1) ≤ C ∧ mark (discount P) a (n + 1) - a n ≤ C := by
  have bounded : ¬ UnboundedAboveStream bits bitPayoff P (orders a) :=
    fun big => safe _ (orders_mem comp) ⟨⟨B, (marks_iff P a (-B ≤ ·)).mpr low⟩, big⟩
  unfold UnboundedAboveStream at bounded
  push Not at bounded
  obtain ⟨C, cap⟩ := bounded
  exact ⟨C, (marks_iff P a (· ≤ C)).mp cap⟩

/-- Buying one share every day risks at most a single unit. -/
theorem finite (safe : IsLogicalInductorStream bits bitPayoff traders P)
    (nn : ∀ i, 0 ≤ discount P i) : FiniteCost (discount P) := by
  let a : ℕ → ℚ := fun _ => 1
  have low (n : ℕ) : 0 ≤ mark (discount P) a (n + 1) :=
    sum_nonneg fun i _ => mul_nonneg zero_le_one (nn i)
  obtain ⟨C, cap⟩ := upper (B := 1) safe (a := a) (Computable.const 1)
    (fun n => ⟨le_trans (by norm_num) (low n), by dsimp [a]; linarith only [low n]⟩)
  refine ⟨nn, C, ?_⟩
  rintro (_ | n)
  · simpa using (low 0).trans (cap 0).1
  simpa [a, mark] using (cap n).1

/-- A computable short seller pays exactly the discounted position in
the all-true world, with all of today's shares added back if it pays zero. -/
theorem shorts (safe : IsLogicalInductorStream bits bitPayoff traders P)
    (comp : Computable a) (nn : ∀ n, 0 ≤ a n)
    (paid : FiniteCost (fun n => a n * discount P n)) : ∃ C : ℚ, ∀ n, a n ≤ C := by
  obtain ⟨D, cap⟩ := paid.2
  have neg : Computable fun i => -a i :=
    (sub_prim.to_comp.comp (Computable.const 0) comp).of_eq fun _ => zero_sub _
  have low (n : ℕ) : -D ≤ mark (discount P) (fun i => -a i) (n + 1) := by
    simpa only [mark, neg_mul, sum_neg_distrib] using neg_le_neg (cap (n + 1))
  obtain ⟨C, high⟩ := upper (B := D) safe neg fun n =>
    ⟨low n, (low n).trans (by linarith only [nn n])⟩
  exact ⟨C + D, fun n => by linarith only [low n, (high n).2]⟩

/-- Reinvestment cannot produce arbitrarily large long positions.
On a tail of cost at most one half, the largest purchase in each
finite interval can fund at most half its own size. -/
theorem long_bound (cost : FiniteCost d) (margin : ∀ n, a n ≤ B + mark d a (n + 1)) :
    ∃ M : ℚ, 0 ≤ M ∧ ∀ n, a n ≤ M := by
  obtain ⟨_, cap⟩ := cost.2
  obtain ⟨m, _, tail⟩ := quiet_tail cost.1 cap 0 (by norm_num : (0 : ℚ) < 1 / 2)
  let H := ∑ i ∈ range m, |a i|
  have hn : 0 ≤ H := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨H + 2 * |B + mark d a m|, by positivity, fun n => ?_⟩
  rcases lt_or_ge n m with early | later
  · have seen : |a n| ≤ H := single_le_sum (fun i _ => abs_nonneg (a i)) (mem_range.mpr early)
    exact (le_abs_self _).trans (seen.trans (le_add_of_nonneg_right (by positivity)))
  have inc : n ∈ Icc m n := mem_Icc.mpr ⟨later, le_rfl⟩
  obtain ⟨k, hk, best⟩ := (Icc m n).exists_max_image a ⟨n, inc⟩
  refine (best n inc).trans ?_
  rcases le_total (a k) 0 with nonpos | pos
  · exact nonpos.trans (by positivity)
  obtain ⟨start, last⟩ := mem_Icc.mp hk
  have span := start.trans (Nat.le_succ k)
  have gain : ∑ i ∈ Ico m (k + 1), a i * d i ≤ a k * (1 / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail m le_rfl _ span) pos)
    rw [mul_sum]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (best i ?_) (cost.1 i)
    obtain ⟨lo, hi⟩ := mem_Ico.mp hi
    exact mem_Icc.mpr ⟨lo, (Nat.le_of_lt_succ hi).trans last⟩
  have bound := margin k
  rw [mark, ← sum_range_add_sum_Ico _ span] at bound
  unfold mark
  linarith only [bound, gain, hn, le_abs_self (B + ∑ i ∈ range m, a i * d i)]

/-- Once purchases are bounded by M, the complementary position
M - a is nonnegative and computable. Its total cost is at most the
cost of M shares per day plus the original downside bound. -/
theorem safe (cost : FiniteCost (discount P))
    (short : ∀ b : ℕ → ℚ, Computable b → (∀ n, 0 ≤ b n) →
      FiniteCost (fun n => b n * discount P n) → ∃ C : ℚ, ∀ n, b n ≤ C) :
    IsLogicalInductorStream bits bitPayoff traders P := by
  rintro _ ⟨⟨a, comp⟩, rfl⟩ ⟨⟨B, low⟩, big⟩
  have both := (marks_iff P a (-B ≤ ·)).mp low
  obtain ⟨M, nn, long⟩ := long_bound (a := a) (B := B) cost
    (fun n => by linarith only [(both n).2])
  obtain ⟨D, cap⟩ := cost.2
  have credit (n) : ∑ i ∈ range n, M * discount P i ≤ M * D := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (cap n) nn
  have high (n) : mark (discount P) a n ≤ M * D :=
    le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (long i) (cost.1 i)) (credit n)
  have floor (n) : -|B| ≤ mark (discount P) a n := by
    cases n with
    | zero => simp [mark]
    | succ n => exact (neg_le_neg (le_abs_self B)).trans (both n).1
  have paid : FiniteCost (fun i => (M - a i) * discount P i) := by
    refine ⟨fun i => mul_nonneg (sub_nonneg.mpr (long i)) (cost.1 i), M * D + |B|, fun n => ?_⟩
    simp only [sub_mul, sum_sub_distrib]
    have lower := floor n
    unfold mark at lower
    linarith only [credit n, lower]
  obtain ⟨C, bound⟩ := short _ (sub_prim.to_comp.comp (Computable.const M) comp)
    (fun i => sub_nonneg.mpr (long i)) paid
  obtain ⟨n, w, hw, gain⟩ := big (M * D + |C|)
  rw [profit P a n hw] at gain
  split at gain <;> linarith only [gain, high (n + 1), bound n, nn, le_abs_self C, abs_nonneg C]

/-- **Exact diagonal criterion.** Safety is determined by the discounts
and the computable nonnegative sequences they can finance. The quote
path itself need not be computable. -/
theorem safe_iff (unit : ∀ n, 0 ≤ P n n ∧ P n n ≤ 1) :
    IsLogicalInductorStream bits bitPayoff traders P ↔
      FiniteCost (discount P) ∧
      (∀ a : ℕ → ℚ, Computable a → (∀ n, 0 ≤ a n) →
        FiniteCost (fun n => a n * discount P n) → ∃ B : ℚ, ∀ n, a n ≤ B) :=
  ⟨fun h => ⟨finite h (fun i => sub_nonneg.mpr (unit i).2), fun _ => shorts h⟩,
    fun ⟨cost, bound⟩ => safe cost bound⟩

end Rati.LogicalInduction.Universal.Effective.Diagonal
