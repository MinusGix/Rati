/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadExistence

/-!
# Covering discounts on every future claim at once

A dated world with date t can contribute to the fresh loss only at t.
Keep its date and set every bit from t onward to false. Its mass now
also pays on every later claim, as long as the current date is at most t.

On a finite block we cover the individual dates and one extra date
just beyond the block. This last allocation covers every longer sum.
The block budgets decrease geometrically.
-/

namespace Rati.LogicalInduction.Compact.Band

open Finset OpenFrontier Universal Universal.Effective

variable {a : ℕ → ℚ} {c : ℚ}

private def fails (t i : ℕ) : Bool := decide (i < t)

private theorem live (t : ℕ) : fails t ∈ bits.atDay t :=
  fun _ lt => decide_eq_true lt

private theorem days : Load.OpenDays bits bitPayoff where
  unit _ _ _ := by unfold bitPayoff; split <;> norm_num
  zero t := ⟨fails t, live t, by simp [bitPayoff, fails]⟩

private def extend (z : Load.Mixture bits) : Load.Mixture bits where
  size := z.size
  rows i := ((z.rows i).1, fails (z.rows i).1)
  live _ := live _
  weight := z.weight
  nn := z.nn

/-- Each original row can contribute to at most one summand on the
left. The corresponding extended row pays that much at the right. -/
private theorem span (z : Load.Mixture bits) {n j : ℕ} {S : Finset ℕ}
    (inside : ∀ t ∈ S, n ≤ t ∧ t ≤ j) :
    ∑ t ∈ S, z.sum t (fun w => 1 - bitPayoff w t) ≤
      (extend z).sum n (fun w => 1 - bitPayoff w j) := by
  simp_rw [Load.Mixture.loss_eq]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have other (t) (_ : t ∈ S) (ne : t ≠ (z.rows i).1) :
      z.weight * Load.row bitPayoff (z.rows i) t = 0 := by
    rcases ne.lt_or_gt with lt | gt
    · simp [Load.row, bitPayoff, z.live i t lt]
    simp [Load.row, gt.not_ge]
  by_cases mem : (z.rows i).1 ∈ S
  · obtain ⟨lo, hi⟩ := inside _ mem
    rw [sum_eq_single_of_mem _ mem other]
    have cap := (days.row_unit (z.rows i) (z.live i) (z.rows i).1).2
    simpa [extend, Load.Mixture.coeff, lo, bitPayoff, fails, hi.not_gt] using
      mul_le_of_le_one_right z.nn cap
  rw [sum_eq_zero fun t ht => other t ht (fun eq => mem (eq ▸ ht))]
  apply mul_nonneg
  · unfold Load.Mixture.coeff
    split
    · exact z.nn
    exact le_rfl
  dsimp only [bitPayoff]
  split <;> norm_num

private theorem block {l r : ℕ} {H : ℚ} (nn : ∀ i, 0 ≤ a i) (pos : 0 < H) (le : l ≤ r)
    (small : ∀ n ≥ l, ∀ u ≥ n, ∑ t ∈ Ico n u, a t ≤ H / 8) :
    ∃ z : Load.Mixture bits, z.total = H ∧ ∀ n ∈ Ico l r, ∀ j ≥ n,
      2 * (∑ t ∈ Ico n (j + 1), a t) ≤ z.sum n (fun w => 1 - bitPayoff w j) := by
  let d (t : ℕ) := if t = r then H / 4 else 2 * a t
  have cost : ∑ t ∈ Ico l (r + 1), d t ≤ H / 2 := by
    rw [sum_Ico_succ_top le]
    have sum : ∑ t ∈ Ico l r, d t = 2 * ∑ t ∈ Ico l r, a t := by
      rw [mul_sum]
      exact sum_congr rfl fun t ht => ite_eq_right (mem_Ico.mp ht).2.ne
    rw [sum, show d r = H / 4 from ite_eq_left rfl]
    linarith only [small l le_rfl r le]
  have bound (x : ℕ → ℚ) (hx : Load.Feasible bits bitPayoff x) :
      ∑ t ∈ Ico l (r + 1), x t * d t ≤ H / 2 := by
    refine le_trans (sum_le_sum fun t _ => mul_le_of_le_one_left ?_ (hx.le_one days t)) cost
    unfold d
    split
    · positivity
    exact mul_nonneg (by norm_num) (nn t)
  obtain ⟨z, total⟩ := (Load.finite_duality days).mp bound H (half_lt_self pos)
  refine ⟨extend z.mixture, total, fun n hn j hj => ?_⟩
  obtain ⟨ln, nr⟩ := mem_Ico.mp hn
  by_cases short : j < r
  · refine le_trans ?_ (span z.mixture (S := Ico n (j + 1)) fun t ht => ?_)
    · rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨nt, tj⟩ := mem_Ico.mp ht
      have tr := lt_of_lt_of_le tj short
      have cover := z.covers_sum (mem_Ico.mpr ⟨ln.trans nt, Nat.lt_succ_of_lt tr⟩)
      simpa only [d, ite_eq_right tr.ne] using cover
    exact ⟨(mem_Ico.mp ht).1, Nat.le_of_lt_succ (mem_Ico.mp ht).2⟩
  have pay := span z.mixture (n := n) (j := j) (S := {r}) (by
    simpa using And.intro nr.le (le_of_not_gt short))
  rw [sum_singleton] at pay
  have cover := z.covers_sum (mem_Ico.mpr ⟨le, Nat.lt_succ_self r⟩)
  rw [show d r = H / 4 from ite_eq_left rfl] at cover
  exact le_trans (by linarith only [small n ln (j + 1) (Nat.le_succ_of_le hj)]) (cover.trans pay)

/-- One schedule with arbitrarily small active mass simultaneously
covers every interval starting at any sufficiently late date. -/
theorem schedule (cost : FiniteCost a) (pos : 0 < c) :
    ∃ z : Load.Schedule bits, (∀ n, (z.book n).mass n ≤ c) ∧
      ∃ m : ℕ, ∀ n ≥ m, ∀ j ≥ n,
        2 * (∑ t ∈ Ico n (j + 1), a t) ≤ (z.book n).sum n (fun w => 1 - bitPayoff w j) := by
  let H (k : ℕ) := c * Moving.Gate.mesh k
  have hp (k) : 0 < H k := mul_pos pos (Moving.Gate.mesh_pos k)
  obtain ⟨_, cap⟩ := cost.2
  choose next le small using fun k m =>
    quiet_tail cost.1 cap m (div_pos (hp k) (by norm_num : (0 : ℚ) < 8))
  let d : ℕ → ℕ := Nat.rec 0 (fun k n => next k (n + 1))
  have inc : StrictMono d := strictMono_nat_of_lt_succ fun k => le k (d k + 1)
  let D (k : ℕ) := d (k + 1)
  have strict : StrictMono D := fun _ _ lt => inc (Nat.succ_lt_succ lt)
  choose z total covers using fun k => block (l := D k) (r := D (k + 1)) cost.1 (hp k)
    (strict (Nat.lt_succ_self k)).le (small k (d k + 1))
  let b (k : ℕ) : Load.Mixture bits := Nat.casesOn k (Load.Mixture.empty bits) z
  have zero : (b 0).total = 0 := by simp [b, Load.Mixture.total, Load.Mixture.empty]
  have succ (k) : (b (k + 1)).total = c * Moving.Gate.mesh k := total k
  have paid : FiniteCost fun i => (b i).total := by
    refine ⟨fun i => (b i).total_nn, c * 2, ?_⟩
    rintro (_ | n)
    · simpa using (show 0 ≤ c * 2 by positivity)
    rw [sum_range_succ', zero, add_zero]
    simp_rw [succ, ← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (by linarith only [Moving.Gate.mesh_sum n, Moving.Gate.mesh_pos n]) pos.le
  obtain ⟨index, cut⟩ := Groups.intervals strict
  have mono : Monotone index := fun i j ij => (cut i _).mpr (ij.trans_lt ((cut j _).mp le_rfl))
  refine ⟨Load.Schedule.byInterval b index mono paid, fun n => ?_, D 0, fun n late => ?_⟩
  · apply ((b (index n)).mass_le n).trans
    cases index n with
    | zero => exact zero.trans_le pos.le
    | succ k =>
      rw [succ]
      exact mul_le_of_le_one_right pos.le (pow_le_one₀ (by norm_num) (by norm_num))
  change ∀ j ≥ n, _ ≤ (b (index n)).sum n _
  cases hi : index n with
  | zero => exact (late.not_gt ((cut n 0).mp hi.le)).elim
  | succ k =>
    apply covers k n
    exact mem_Ico.mpr ⟨le_of_not_gt fun lt => (Nat.not_succ_le_self k)
      (hi.ge.trans ((cut n k).mpr lt)), (cut n _).mp hi.le⟩

/-- For the converse, the active mass on the first covered date
alone bounds every partial sum starting there. -/
theorem schedule_iff (nn : ∀ i, 0 ≤ a i) (pos : 0 < c) :
    FiniteCost a ↔ ∃ z : Load.Schedule bits, (∀ n, (z.book n).mass n ≤ c) ∧
      ∃ m : ℕ, ∀ n ≥ m, ∀ j ≥ n,
        2 * (∑ t ∈ Ico n (j + 1), a t) ≤ (z.book n).sum n (fun w => 1 - bitPayoff w j) := by
  refine ⟨fun cost => schedule cost pos, ?_⟩
  rintro ⟨z, small, m, cover⟩
  refine FiniteCost.of_tail (m := m) (d := c / 2) nn fun j late => ?_
  have cap : (z.book m).sum m (fun w => 1 - bitPayoff w j) ≤ (z.book m).mass m := by
    apply Load.Mixture.mono
    intro w _
    dsimp only [bitPayoff]
    split <;> norm_num
  have bound := (cover m le_rfl j late).trans (cap.trans (small m))
  rw [sum_Ico_succ_top late] at bound
  linarith only [bound, nn j]

end Rati.LogicalInduction.Compact.Band
