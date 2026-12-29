/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalRuns
import Rati.Learning.WeightedBlocks

/-! # Comparing clocks for successive decision reports

Logarithmic Fisher time, Fisher information and squared probe strength
are controlled between the same lower and upper clocks. A weight
sequence may instead have increasing relative mass on any such clock.
In particular, ordinary counts qualify for decreasing squared probes.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation Rati.Learning.Tube
open MeasureTheory Filter Set Real
open scoped Topology

variable {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {u : ℝ}
  {w U V : ℕ → ℝ}

/-- A weighting that can be compared to squared strength from above
and log strength from below through an intermediate clock. -/
def DecisionWeights (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (w : ℕ → ℝ) :=
  ∃ U : ℕ → ℝ, Clock U ∧ ClockWeights U w ∧
    (∀ n, U n ≤ H.timePath X n ω) ∧
    (∀ᶠ n in atTop, log (curvature * H.timePath X n ω / 4) ≤ U n)

def logFisher (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :=
  log (H.fisherTime u X ω n)

namespace SignalPath
variable (h : H.SignalPath u X ω) (hu : |u| ≤ 1)
include h hu

theorem fisher_log_clock :
    LogClock (H.fisherTime u X ω) (SelfNormalized.jump (H.fisherRoot u X ω)) := by
  have ht : Tendsto (H.fisherTime u X ω) atTop atTop := by
    unfold fisherTime
    simp only [div_eq_mul_inv]
    exact tendsto_atTop_add_const_left _ 2
      ((h.information_top hu).atTop_mul_const (by norm_num))
  rw [fisherTime_eq] at ht ⊢
  exact SelfNormalized.log_clock (h.bounded.fisherRoot_le _ _ _) ht

theorem logFisher_clock : Clock (H.logFisher u X ω) := by
  have hc := h.fisher_log_clock hu
  refine ⟨hc.log_pos, fun _ _ h => log_le_log (hc.pos _) (hc.mono h), fun i => ?_, hc.log_top⟩
  rw [logFisher, logFisher, ← sub_le_iff_le_add', ← hc.tick_eq]
  exact (tick_bounds _ _).2.trans ((le_mul_of_one_le_left (sq_nonneg _)
    (one_le_two.trans (hc.lower i))).trans (hc.bounded i))

theorem comparison (n : ℕ) :
    H.logFisher u X ω n ≤ (H.fisherPlan u).timePath X n ω ∧
      (H.fisherPlan u).timePath X n ω ≤ H.timePath X n ω := by
  have hc := h.fisher_log_clock hu
  rw [logFisher, fisherPlan_time]
  have hp := (H.fisherPlan u).time_ge X n ω
  rw [fisherPlan_time] at hp
  refine ⟨(log_le_self (hc.pos n).le).trans ?_, add_le_add le_rfl (information_le_strength _ _)⟩
  unfold fisherTime
  linarith only [hp]

theorem lower_log :
    ∀ᶠ n in atTop, log (curvature * H.timePath X n ω / 4) ≤ H.logFisher u X ω n := by
  filter_upwards [h.information_ge hu] with n hn
  apply log_le_log (div_pos (mul_pos curvature_pos (h.clock.pos n)) (by norm_num))
  unfold fisherTime
  linarith only [hn]

theorem log_weights : H.DecisionWeights X ω (H.fisherStep u X ω) := by
  have hc := h.logFisher_clock hu
  refine ⟨_, hc, of_increments hc (fun n => ?_), fun n =>
    (h.comparison hu n).1.trans (h.comparison hu n).2, h.lower_log hu⟩
  rw [logFisher, logFisher, fisherStep, add_sub_cancel]

theorem fisher_weights : H.DecisionWeights X ω ((H.fisherPlan u).infoStep X ω) := by
  have hc := h.information_clock hu
  exact ⟨_, hc, of_increments hc (fun n => (H.fisherPlan u).time_succ X n ω),
    fun n => (h.comparison hu n).2,
    (h.lower_log hu).mono fun n hn => hn.trans (h.comparison hu n).1⟩

theorem probe_weights (hw : ClockWeights (fun n => H.timePath X n ω) w) :
    H.DecisionWeights X ω w :=
  ⟨_, h.clock, hw, fun _ => le_rfl,
    (h.lower_log hu).mono fun n hn => hn.trans ((h.comparison hu n).1.trans (h.comparison hu n).2)⟩

theorem strength_weights : H.DecisionWeights X ω (H.infoStep X ω) :=
  h.probe_weights hu (of_increments h.clock (fun n => H.time_succ X n ω))

theorem count_weights (hd : Antitone (H.infoStep X ω)) : H.DecisionWeights X ω count :=
  h.probe_weights hu (of_decreasing h.clock (fun n => H.time_succ X n ω) hd)

end SignalPath
end Rati.SLT.DiscountProbe.ProbePlan
