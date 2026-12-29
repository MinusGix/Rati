/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadSchedule
import Rati.LogicalInduction.EffectiveLoadDual
import Rati.LogicalInduction.UniversalGroupCoarsen

/-!
# A sequence of finite covers with a bounded total cost

Assume a uniformly small packing bound on tails. Choose successive intervals
where it is geometrically small and turn each bound into one finite
mixture, using the finite duality theorem with slack.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {Y X : Market Φ ℚ} {T : Trader Φ ℚ} {a : ℕ → ℚ} {pay : World → ℕ → ℚ}

namespace Schedule

variable (b : ℕ → Mixture W) (index : ℕ → ℕ)

/-- Pay when the interval number changes. The very first date also
starts a new interval. -/
def charge : ℕ → ℚ
  | 0 => (b (index 0)).total
  | n + 1 => if index (n + 1) = index n then 0 else (b (index (n + 1))).total

theorem charge_cost (inc : Monotone index) (paid : FiniteCost (fun i => (b i).total)) :
    FiniteCost (charge b index) := by
  obtain ⟨nn, B, bound⟩ := paid
  refine ⟨?_, B, fun n => ?_⟩
  · rintro (_|n)
    · exact nn _
    rw [charge]
    split
    · exact le_rfl
    exact nn _
  have cap (m) : ∑ i ∈ range (m+1), charge b index i ≤
      ∑ j ∈ range (index m + 1), (b j).total := by
    induction m with
    | zero =>
      rw [sum_range_one, charge]
      exact single_le_sum (fun j _ => nn j) (mem_range.mpr (Nat.lt_succ_self _))
    | succ m ih =>
      rw [sum_range_succ, charge]
      split
      · next eq => rwa [eq, add_zero]
      next ne =>
        rw [sum_range_succ _ (index (m+1))]
        have lt := lt_of_le_of_ne (inc (Nat.le_succ m)) (Ne.symm ne)
        exact add_le_add_left (ih.trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (Nat.succ_le_iff.mpr lt)) (fun j _ _ => nn j))) _
  cases n with
  | zero => simpa using bound 0
  | succ n => exact (cap n).trans (bound _)

def byInterval (inc : Monotone index) (paid : FiniteCost (fun i => (b i).total)) :
    Schedule W where
  book n := b (index n)
  fee := charge b index
  budget := charge_cost b index inc paid
  first := le_rfl
  step n := by
    by_cases eq : index (n + 1) = index n
    · exact .inl (congrArg b eq)
    exact .inr (ite_eq_right eq).symm.le

end Schedule

theorem Cover.covers_sum {S : Finset ℕ} (z : Cover W pay S a) {n : ℕ} (mem : n ∈ S) :
    a n ≤ z.mixture.sum n (fun w => 1 - pay w n) := by
  rw [Mixture.loss_eq]
  exact z.covers n mem

/-- A schedule covers the desired discounts from a finite date onward
and its active mass can be kept below any prescribed positive number. -/
theorem Tails.schedule (tails : Tails W pay a) (h : OpenDays W pay) {c : ℚ} (pos : 0 < c) :
    ∃ z : Schedule W, (∀ n, (z.book n).mass n ≤ c) ∧
      ∃ m, ∀ n ≥ m, a n ≤ (z.book n).sum n (fun w => 1 - pay w n) := by
  obtain ⟨D, inc, covers⟩ := tails.intervals h pos
  choose z eq using covers
  let b : ℕ → Mixture W := fun k => Nat.casesOn k (Mixture.empty W)
    (fun i => (z i).mixture)
  have zero : (b 0).total = 0 := by simp [b, Mixture.total, Mixture.empty]
  have next (k) : (b (k+1)).total = c * (1 / 2 : ℚ) ^ k := eq k
  have paid : FiniteCost (fun i => (b i).total) := by
    refine ⟨fun i => (b i).total_nn, 2 * c, ?_⟩
    rintro (_ | n)
    · simpa using (show 0 ≤ 2 * c by positivity)
    rw [sum_range_succ', zero, add_zero]
    simp_rw [next, ← mul_sum]
    have bound := Moving.Gate.mesh_sum n
    unfold Moving.Gate.mesh at bound
    have ok : 0 < (1 / 2 : ℚ)^n := by positivity
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith) pos.le
  obtain ⟨index, cut⟩ := Groups.intervals inc
  have mono : Monotone index := fun i j le => (cut i _).mpr
    (le.trans_lt ((cut j _).mp le_rfl))
  refine ⟨Schedule.byInterval b index mono paid, fun n => ?_, D 0, fun n late => ?_⟩
  · apply ((b (index n)).mass_le n).trans
    cases index n with
    | zero => exact zero.trans_le pos.le
    | succ k =>
      rw [next]
      exact mul_le_of_le_one_right pos.le (pow_le_one₀ (by norm_num) (by norm_num))
  change a n ≤ (b (index n)).sum n _
  cases hi : index n with
  | zero => exact (late.not_gt ((cut n 0).mp hi.le)).elim
  | succ k =>
    apply (z k).covers_sum
    exact mem_Ico.mpr ⟨le_of_not_gt fun lt => (Nat.not_succ_le_self k)
      (hi.ge.trans ((cut n k).mpr lt)), (cut n _).mp hi.le⟩

end Rati.LogicalInduction.Universal.Effective.Load
