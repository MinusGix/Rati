/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchWeights
import Rati.LogicalInduction.BranchPreview
import Rati.LogicalInduction.BranchLog
import Rati.LogicalInduction.BranchSurrogate

/-!
# What a loss can certify about rational prices

The midpoint follows the evidence but changes too quickly. A false
constant never changes. Even a price that predicts every bit correctly
can have unbounded cumulative revision cost.
-/

namespace BranchSupervisionExamples

open Rati.LogicalInduction Universal Universal.Interval Branching Branching.Preview

abbrev Safe (x : Path) (P : Market Unit ℚ) :=
  IsLogicalInductorStream (stream ℚ x) payoff Set.univ P

def midpoint (x : Path) : Market Unit ℚ := fun i => payoff (center ℚ x i)

private theorem quarter (x : Path) (i : ℕ) : revision (midpoint x) i = 1 / 4 := by
  have pos := radius_pos ℚ i
  simp only [revision, midpoint, payoff]
  rw [offset, div_eq_iff (by positivity)]
  ring

/-- Even on a single path, finite raw absolute error can coexist with
a cost of exactly one quarter of the interval width every night. -/
theorem moving_midpoint (x : Path) :
    FiniteCost (fun i => |target ℚ x i () - midpoint x i ()|) ∧
    (∀ i, revision (midpoint x) i = 1 / 4) ∧ ¬ Safe x (midpoint x) := by
  refine ⟨?_, quarter x, ?_⟩
  · refine (radius_cost ℚ).of_eventually_le (fun _ => abs_nonneg _) ⟨0, fun i _ => ?_⟩
    exact (target_error ℚ x i).trans (by linarith [radius_pos ℚ i])
  · intro safe
    obtain ⟨_, B, cap⟩ := (next_quote_iff x _).mp safe
    obtain ⟨n, high⟩ := exists_nat_gt (4 * B)
    have small := cap n
    simp only [quarter] at small
    simp [midpoint, payoff] at small
    linarith

def wrong : Market Unit ℚ := fun _ => payoff 2

/-- Even a positive check at every date can miss a wrong constant
if the total weight of those checks is finite. -/
theorem wrong_constant_price (x : Path) :
    (∀ i, revision wrong i = 0) ∧ FiniteCost (score (radius ℚ) x wrong) ∧ ¬ Safe x wrong := by
  refine ⟨by simp [revision, wrong], wrong_constant x (radius_cost ℚ), ?_⟩
  intro safe
  obtain ⟨⟨m, inside⟩, _⟩ := (updates_iff x _).mp safe
  have initialPrice := (initial ℚ x 2).mp ((stream ℚ x).anti (Nat.zero_le m) (inside m le_rfl))
  norm_num at initialPrice

def Exact (x : Path) (w : ℕ → ℚ) :=
  ∀ P, Safe x P ↔ FiniteCost (score w x P)

/-- Weight by the radius, by one, or by its reciprocal. Only the
middle choice certifies safety for all markets on the given path. -/
theorem weight_scale (x : Path) :
    ¬ Exact x (radius ℚ) ∧ Exact x (fun _ => 1) ∧ ¬ Exact x (fun i => (radius ℚ i)⁻¹) := by
  refine ⟨fun ok => ?_, fun P => ?_, fun ok => ?_⟩
  · exact ((weights_iff x (fun i => (radius_pos ℚ i).le)).mp ok).1 (radius_cost ℚ)
  · unfold score
    simpa only [one_mul] using next_quote_iff x P
  · have pos (i : ℕ) := radius_pos ℚ i
    obtain ⟨_, B, cap⟩ := ((weights_iff x (w := fun i => (radius ℚ i)⁻¹)
      (fun i => inv_nonneg.mpr (pos i).le)).mp ok).2
    obtain ⟨n, high⟩ := exists_nat_gt B
    exact high.not_ge (by simpa [inv_mul_cancel₀ (pos _).ne'] using cap n)

/-- Relative absolute loss to a common label must recognize every
safe market on every path, including prices outside today's interval. -/
def Supervisor (a : ℕ → ℕ) :=
  ∃ M : Rule (Unit → ℚ), Sees a M ∧ ∀ x P, Safe x P ↔ FiniteCost (relative (M x) P)

def delay (b i : ℕ) := Nat.log b (i + 1)

/-- The same boundary returns when correcting base four by a second
logarithm. Each delay is measured in additional future observations. -/
theorem logarithms :
    Supervisor (delay 3) ∧ ¬ Supervisor (delay 4) ∧
    Supervisor (fun i => delay 4 i + delay 3 (delay 4 i)) ∧
    ¬ Supervisor (fun i => delay 4 i + delay 4 (delay 4 i)) := by
  unfold Supervisor delay
  simp only [supervision_iff, log_cost_iff ℚ (by decide : 2 ≤ 3),
    log_cost_iff ℚ (by decide : 2 ≤ 4), log_log_cost_iff ℚ (by decide : 2 ≤ 3),
    log_log_cost_iff ℚ (by decide : 2 ≤ 4)]
  decide

/-- A single price path fools both raw and squared losses below 0.001.
The revision test, the full relative target, and the shorter base-three
label all detect its failure. -/
theorem tiny_errors :
    ∃ P, Surrogate.SmallLoss (fun _ => false) P (1 / 1000 : ℚ) ∧
      ¬ FiniteCost (revision P) ∧
      ¬ FiniteCost (relative (target ℚ (fun _ => false)) P) ∧
      ¬ FiniteCost (relative (label ℚ (delay 3) (fun _ => false)) P) := by
  obtain ⟨P, good, bad⟩ := Surrogate.rational_false (ε := 1 / 1000) (by norm_num)
  refine ⟨P, good, fun cost => bad ?_, mt (target_iff _ _).mpr bad,
    mt (loss_iff _ _ ((log_cost_iff ℚ (by decide : 2 ≤ 3)).mpr (by decide))).mpr bad⟩
  refine (updates_iff _ _).mpr ⟨⟨0, fun i _ => ?_⟩, cost⟩
  exact mem (radius_pos ℚ i).le (good.depth i)

end BranchSupervisionExamples
