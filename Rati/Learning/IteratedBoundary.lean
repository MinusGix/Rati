/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LogPenalty
import Rati.Learning.PathLimits

/-! # Iterated logarithm boundaries at every finite depth

The first family is 2W + (1 + 2p) log W for W = log log t.
Each new family starts at the previous critical boundary and adds
2p times the next logarithm. The upper class is exactly p > 1.
-/

noncomputable section
namespace Rati.Learning.LogEpoch
open Set Filter
open scoped Topology

variable {j i : ℕ} {a z t : ℝ} {S T : ℕ → ℝ}
variable {B D : ℝ → ℝ} {A F : ℕ → ℝ} {c : ℝ}
open Real
variable {f g : ℝ → ℝ} {x y b : ℝ}
variable {p : ℝ} {k : ℕ}

def penalty : ℕ → ℝ → ℝ → ℝ
  | 0, p => fun x => p * log x
  | k + 1, p => step (penalty k p)

def iterated (k : ℕ) (p : ℝ) := adjusted (penalty k p)

def depth : ℕ → ℝ → ℝ
  | 0 => log
  | k + 1 => fun x => depth k (log x)

def layer (k : ℕ) (t : ℝ) := depth k (scale t)

theorem depth_top (k : ℕ) : Tendsto (depth k) atTop atTop := by
  induction k with
  | zero => exact tendsto_log_atTop
  | succ k ih => exact ih.comp tendsto_log_atTop

theorem layer_top (k : ℕ) : Tendsto (layer k) atTop atTop :=
  (depth_top k).comp scale_boundary.grow

theorem valid (k : ℕ) (hp : 0 ≤ p) : Penalty (penalty k p) := by
  induction k with
  | zero =>
    constructor
    · filter_upwards [log_multiple p, eventually_ge_atTop 1] with x h hx
      exact ⟨mul_nonneg hp (Real.log_nonneg hx), h⟩
    exact ⟨1, fun _ hx _ _ h => mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans_le hx) h) hp⟩
  | succ k ih => exact ih.step

theorem iterated_boundary (k : ℕ) (hp : 0 ≤ p) : Boundary (iterated k p) :=
  (valid k hp).boundary

theorem penalty_iff (k : ℕ) (hp : 0 ≤ p) : Converges (penalty k p) ↔ 1 < p := by
  induction k with
  | zero =>
    rw [← Real.summable_one_div_nat_rpow]
    apply summable_congr_atTop
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with j hj
    rw [weight, penalty, Real.exp_neg, one_div, Real.rpow_def_of_pos hj, mul_comm]
  | succ k ih => exact (valid k hp).step_iff.trans ih

theorem iterated_iff (k : ℕ) (hp : 0 ≤ p) : UpperClass (iterated k p) ↔ 1 < p :=
  (valid k hp).upper_iff.trans (penalty_iff k hp)

theorem iterated_zero (p t : ℝ) :
    iterated 0 p t = 2 * scale t + (1 + 2 * p) * log (scale t) := by
  rw [iterated, adjusted, penalty]
  ring

private theorem penalty_diff (k : ℕ) (p x : ℝ) :
    penalty k p x = penalty k 0 x + p * depth k x := by
  induction k generalizing x with
  | zero => simp [penalty, depth]
  | succ k ih =>
    rw [penalty, step, penalty, step, ih, depth, add_assoc]

theorem iterated_eq (k : ℕ) (p t : ℝ) :
    iterated k p t = iterated k 0 t + 2 * p * layer k t := by
  unfold iterated adjusted layer
  rw [penalty_diff k p]
  ring

private theorem penalty_next (k : ℕ) (x : ℝ) : penalty (k + 1) 0 x = penalty k 1 x := by
  induction k generalizing x with
  | zero => simp [penalty, step]
  | succ k ih =>
    change log x + penalty (k + 1) 0 (log x) = log x + penalty k 1 (log x)
    rw [ih]

theorem iterated_next (k : ℕ) : iterated (k + 1) 0 = iterated k 1 := by
  unfold iterated
  exact congrArg adjusted (funext (penalty_next k))

theorem iterated_le (k : ℕ) {q : ℝ} (hpq : p ≤ q) (ht : 0 ≤ layer k t) :
    iterated k p t ≤ iterated k q t := by
  rw [iterated_eq k p, iterated_eq k q]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpq zero_le_two) ht)

end Rati.Learning.LogEpoch
