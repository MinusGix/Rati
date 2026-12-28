/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScorePowers

/-! # Normal moments in logarithmic occupation time

The only stochastic input needed here is cancellation of predictable
transforms of the signed increments. Everything else is a deterministic
statement about a single standardized path.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}
open Real

def moment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k + 2 => ((k : ℝ) + 1) * moment k

theorem moment_next (k : ℕ) : moment (k + 1) = k * moment (k - 1) := by
  cases k <;> simp [moment]

def HasNormalMoments (w z : ℕ → ℝ) :=
  ∀ k : ℕ, Tendsto (mean w (fun i => z i ^ k)) atTop (𝓝 (moment k))

structure Balanced (z e : ℕ → ℝ) : Prop extends ScoreStep z e where
  weights : Weights (tick e)
  end_small : ∀ k : ℕ, Tendsto (fun n => z n ^ k / mass (tick e) n) atTop (𝓝 0)
  cancel : ∀ k : ℕ, Tendsto
    (fun n => (∑ i ∈ range n, z i ^ k * e i) / mass (tick e) n) atTop (𝓝 0)

namespace Balanced
variable (h : Balanced z e)
include h

theorem stationary (k : ℕ) :
    Tendsto (mean (tick e) (fun i => generator k (z i))) atTop (𝓝 0) := by
  obtain ⟨f, hf, he⟩ := h.toScoreStep.log_power k
  have hc := (h.cancel k).const_mul ((k : ℝ) + 1)
  have ht := (tendsto_const_nhds (x := z 0 ^ (k + 1))).div_atTop h.weights.top
  have hh := (((h.end_small (k + 1)).sub ht).sub hc).sub (h.weights.mean_zero hf)
  simp only [mul_zero, sub_zero] at hh
  refine hh.congr fun n => ?_
  have hs := sum_congr (s₁ := range n) rfl (fun i _ => he i)
  rw [sum_range_sub (fun i => z i ^ (k + 1))] at hs
  simp only [mul_add, sum_add_distrib, mul_assoc, ← mul_sum] at hs
  rw [mean, mean, ← sub_div, hs]
  ring

theorem recurrence (k : ℕ) :
    Tendsto (fun n => k * mean (tick e) (fun i => z i ^ (k - 1)) n -
      mean (tick e) (fun i => z i ^ (k + 1)) n) atTop (𝓝 0) := by
  have hp : 0 < ((k : ℝ) + 1) / 2 := by positivity
  have hh := (h.stationary k).div_const (((k : ℝ) + 1) / 2)
  rw [zero_div] at hh
  refine hh.congr fun n => ?_
  simp only [generator, mean_mul, mean_sub, mul_div_cancel_left₀ _ hp.ne']

theorem normal : HasNormalMoments (tick e) z := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [pow_zero, moment] using h.weights.mean_const 1
    | succ k =>
      have hh := ((ih (k - 1) (by omega)).const_mul (k : ℝ)).sub (h.recurrence k)
      rw [sub_zero, ← moment_next] at hh
      exact hh.congr fun _ => sub_sub_cancel _ _

end Balanced
end Rati.Learning.Occupation
