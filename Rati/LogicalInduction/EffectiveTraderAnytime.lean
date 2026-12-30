/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderPlan
import Rati.LogicalInduction.EffectiveTraderPhase
import Rati.LogicalInduction.EffectiveTraderSeries
import Rati.LogicalInduction.EffectiveTraderHorizon

/-!
# The exact deadline criterion up to a common slowdown

One trader can meet all the deadlines if and only if each deadline is
individually feasible up to a common factor and only exponentially many
targets are cheap at each time-to-wealth ratio. Both constants are uniform.
There is no monotonicity requirement on the deadlines.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open scoped Groups.Program

variable {T : ℕ → ℕ} {C B k : ℕ}

namespace Plan

/-- Execute at most one phase per time scale. -/
def run (T : ℕ → ℕ) (C : ℕ) : Rule :=
  series (start C) (fun t => phase (height T t) (bits T C t))

theorem run_spec (few : Sparse T C) : Solvent 1 (run T C) ∧
    ∀ k, Forces 1 (run T C) (2 ^ (index T k)) (start C (k+1)) := by
  let g (t : ℕ) := phase (height T t) (bits T C t)
  have high (t : ℕ) : 0 < height T t := by unfold height; positivity
  obtain ⟨safe, hit⟩ := series_spec (g := g) (target := fun t => (height T t : ℚ))
    (increasing C) rfl (fun t => phase_safe _ _ (high t))
    (fun t => phase_retain _ _ (high t)) (fun t =>
      (phase_forces _ _ (high t)).relax le_rfl (duration T C t)) (budget few)
  refine ⟨safe, fun k => ?_⟩
  have eq : (height T k : ℚ) / 2 = 2^(index T k) := by
    unfold height
    push_cast
    rw [pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
  exact (hit k).relax eq.ge le_rfl

theorem achieve (few : Sparse T C) (lower : ∀ k, 2 ^ k ≤ T k) :
    Solvent 1 (run T C) ∧ ∀ k, Forces 1 (run T C) (2 ^ k) (8 * (2*C + 3) * T k) := by
  obtain ⟨safe, hit⟩ := run_spec few
  refine ⟨safe, fun k => ?_⟩
  have ne : T k ≠ 0 := ((show 0 < 2^k by positivity).trans_le (lower k)).ne'
  have le := (Nat.le_log2 ne).mpr (lower k)
  have due := covered le (Nat.lt_log2_self (n := T k)).le
  exact (hit _).relax (pow_le_pow_right₀ (by norm_num) due)
    (deadline (T := T) (k := k) C ((Nat.le_log2 ne).mp le_rfl))

end Plan

/-- A finite horizon can support at most one unit more than its length.
This is the individual restriction on an arbitrary list of deadlines. -/
def Feasible (T : ℕ → ℕ) (B : ℕ) : Prop := ∀ k, 2 ^ k ≤ B * T k + 1

theorem Anytime.feasible (win : Anytime T) : ∃ B, Feasible T B := by
  obtain ⟨f, b, _, safe, hit⟩ := win
  refine ⟨b, fun k => ?_⟩
  exact_mod_cast horizon_iff.mp ⟨f, safe, hit k⟩

def normalize (T : ℕ → ℕ) (k : ℕ) : ℕ := max (2^k) (T k)

def trader (T : ℕ → ℕ) (C : ℕ) : Rule := Plan.run (normalize T) C

theorem trader_spec (can : Feasible T B) (few : Sparse T C) :
    Solvent 1 (trader T C) ∧
    ∀ k, Forces 1 (trader T C) (2 ^ k) (8 * (2*C + 3) * (B+1) * T k) := by
  have thin : Sparse (normalize T) C := fun r hr I ok =>
    few r hr I (fun k hk => (le_max_right ..).trans (ok k hk))
  obtain ⟨safe, hit⟩ := Plan.achieve thin (fun _ => le_max_left ..)
  refine ⟨safe, fun k => ?_⟩
  by_cases zero : T k = 0
  · have low : 2^k ≤ 1 := by simpa [zero] using can k
    rw [zero, mul_zero]
    intro s _ len h
    have start : (2 : ℚ)^k ≤ 1 := by exact_mod_cast low
    rw [List.length_eq_zero_iff.mp len, Below] at h
    exact h.not_ge start
  have le : normalize T k ≤ (B+1) * T k := by
    rw [normalize, Nat.succ_mul]
    have := can k
    omega
  rw [Nat.mul_assoc _ (B+1)]
  exact (hit k).relax le_rfl (Nat.mul_le_mul_left _ le)

/-- **Simultaneous deadlines.** The same rule and slowdown apply to every
target. The number of cheap targets controls the cost of retaining cash
for later deadlines. -/
theorem anytime_iff : Anytime T ↔ (∃ B, Feasible T B) ∧ ∃ C, Sparse T C := by
  constructor
  · exact fun h => ⟨h.feasible, h.sparse⟩
  rintro ⟨⟨B, can⟩, C, few⟩
  exact ⟨_, 8 * (2*C + 3) * (B+1), by positivity, trader_spec can few⟩

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
