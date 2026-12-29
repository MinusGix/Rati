/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptivePrior
import RatiSLT.AdaptiveRecovery
import RatiSLTExamples.RewardSupport

/-! # A first action can decide whether infinite data suffice

Both branches can use strictly positive probes vanishing to zero.
A first probe of size one chooses the decay exponent for all
remaining observations on the same history.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open ProductModel ScaleIdentity
variable {μ : Measure ℝ}
variable {r : Bool → ℝ}
open Real

/-- The first action chooses how quickly mismatch will decay. -/
def branchPlan (r : Bool → ℝ) : ProbePlan where
  pick
    | 0, _ => 1
    | n + 1, a => decay (r (a 0)) (n + 2)

theorem branch_bounded (h : ∀ b, 0 ≤ r b) : (branchPlan r).Bounded := by
  rintro (_ | n) a
  · simp [branchPlan]
  exact abs_decay_le_one (h (a 0)) (Nat.succ_pos _)

theorem branch_pick (r : Bool → ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    (branchPlan r).pick n (history X n ω) = decay (r (X 0 ω)) (n + 1) := by
  cases n with
  | zero => simp [branchPlan, decay]
  | succ n => rfl

theorem branch_vanish (h : ∀ b, 0 < r b) (X : ℕ → Ω → Bool) (ω : Ω) :
    Tendsto (fun n => (branchPlan r).pick n (history X n ω)) atTop (𝓝 0) := by
  simp only [branch_pick]
  exact (tendsto_rpow_neg_atTop (h (X 0 ω))).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

theorem branch_time (r : Bool → ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    (branchPlan r).timePath X n ω = (powerPlan (r (X 0 ω))).timePath X n ω := by
  induction n with
  | zero => simp [timePath, clock, info, strength]
  | succ n ih => rw [time_succ, time_succ, ih, branch_pick]; rfl

theorem branch_growing (r : Bool → ℝ) (X : ℕ → Ω → Bool) (ω : Ω) :
    (branchPlan r).Growing X ω ↔ r (X 0 ω) ≤ 1 / 2 := by
  rw [Growing, ← cumulative_decay_diverges_iff]
  simp only [branch_time, power_time]
  refine ⟨fun hh => ?_, tendsto_atTop_add_const_left _ 2⟩
  simpa only [neg_add_cancel_left] using tendsto_atTop_add_const_left _ (-2) hh

abbrev splitPlan := branchPlan (fun b => if b then 1 / 2 else 1)

theorem split_bounded : splitPlan.Bounded :=
  branch_bounded (by intro b; cases b <;> norm_num)

theorem split_growing (X : ℕ → Ω → Bool) (ω : Ω) : splitPlan.Growing X ω ↔ X 0 ω = true := by
  rw [splitPlan, branch_growing]
  cases X 0 ω <;> norm_num

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem first_probability (hx : Follows P (branchPlan r) u X) :
    P.real {ω | X 0 ω = true} = choice u true := by
  let A := {a : Row 1 | a 0 = true}
  have hm := A.toFinite.measurableSet
  have he : {ω | X 0 ω = true} = history X 1 ⁻¹' A := rfl
  rw [he, (hx 1).measureReal_preimage hm.nullMeasurableSet, ← integral_indicator_one hm,
    ProbDist.integral_toPMF, ProbDist.expect, sum_follow (n := 0)]
  have h₀ (a : Row 0) (b : Bool) : follow a b 0 = b :=
    Fin.snoc_last (α := fun _ => Bool) b a
  have hh (a : Row 0) (b : Bool) : (branchPlan r).law u 1 (follow a b) = choice u b := by
    rw [law_follow]
    simp [law_apply, likelihood, branchPlan]
  simp [Set.indicator, A, hh, h₀]

theorem split_signal_probability {W : Type*} [MeasurableSpace W] {ν : Measure W}
    {S : Set W} {f g : W → ℝ} (hx : Follows P splitPlan u X)
    (hu : |u| ≤ 1) (hS : MeasurableSet S) (hm : ν S ≠ ∞)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hl : HasLocalMass ν S f u)
    (hc : ∀ c > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w ∈ S, |f w - u| ≤ r → g w ≤ c)
    (hn : posteriorMean ν S g 1 ≠ 0) :
    P.real {ω | Tendsto (splitPlan.signalPosterior X ω ν S g f) atTop (𝓝 0)} =
      choice u true := by
  rw [← first_probability hx]
  refine measureReal_congr ?_
  filter_upwards [hx.ae_signal_iff split_bounded hu hS hm hg hg' hf hb hl hc] with ω hh
  exact hh.trans ((or_iff_left hn).trans (split_growing X ω))

theorem split_reward_probability [IsFiniteMeasure μ] (hx : Follows P splitPlan 0 X)
    (ho : OffZero μ) (hs : 0 ∈ μ.support) :
    P.real {ω | Tendsto (splitPlan.directLoss X ω μ) atTop (𝓝 0)} = 1 / 2 ∧
    P.real {ω | Tendsto (splitPlan.latentLoss X ω μ) atTop (𝓝 0)} =
      if inverseMass μ = ∞ then 1 / 2 else 0 := by
  have he := hx.ae_learn_prior_iff split_bounded
  have hp : P.real {ω | X 0 ω = true} = 1 / 2 := by
    rw [first_probability hx, choice_zero, ProbDist.uniform_apply]
    norm_num
  constructor
  · rw [← hp]
    refine measureReal_congr ?_
    filter_upwards [he] with ω hh
    exact (hh μ ‹_› ho.mass).1.trans
      ((or_iff_right (not_not.mpr ho)).trans ((and_iff_left hs).trans (split_growing X ω)))
  split_ifs with hf
  · rw [← hp]
    refine measureReal_congr ?_
    filter_upwards [he] with ω hh
    exact (hh μ ‹_› ho.mass).2.trans
      ((or_iff_right (not_not.mpr ho)).trans ((and_iff_left hf).trans (split_growing X ω)))
  refine Eq.trans (measureReal_congr (t := ∅) ?_) measureReal_empty
  filter_upwards [he] with ω hh
  exact (hh μ ‹_› ho.mass).2.trans (iff_of_false
    (fun h => h.elim (fun nh => nh ho) (fun hp => hf hp.2)) id)

theorem split_powers (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    {p : ℝ} (hp : -1 < p) :
    P.real {ω | Tendsto (splitPlan.directLoss X ω (powerMeasure p)) atTop (𝓝 0)} = 1 / 2 ∧
    P.real {ω | Tendsto (splitPlan.latentLoss X ω (powerMeasure p)) atTop (𝓝 0)} =
      if p ≤ 0 then 1 / 2 else 0 := by
  have := powerMeasure_finite hp
  have ho : OffZero (powerMeasure p) := by
    rw [OffZero, measure_sdiff_null (powerMeasure_null _)]
    exact powerMeasure_mass _
  have h : inverseMass (powerMeasure p) = ∞ ↔ p ≤ 0 := by
    rw [← not_lt, ← powerMeasure_criterion, not_ne_iff]
  simpa only [h] using split_reward_probability (follows_fair hiid splitPlan) ho
    (powerMeasure_support p)

end Rati.SLT.DiscountProbe.ProbePlan
