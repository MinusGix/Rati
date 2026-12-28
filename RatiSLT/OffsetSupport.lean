/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeRestart
import RatiSLT.ProbeMargins
import Rati.Learning.RootDrift

/-! # Path support at a fixed score threshold

The centered raw score follows every continuous target on bounded
information intervals infinitely often. The full-measure event is
for a fixed threshold. The targets, tolerances and durations may
all be chosen on that event.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Filter Set BinaryEvidence Trials Tube Real
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
  {n i j k : ℕ} {C B : ℝ} {E : Events}
open Rati.Learning.Occupation Local NormalBand
variable {a b ε : ℝ}

def offset (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (i : ℕ) :=
  H.scorePath 0 X i ω - a * √(H.timePath X i ω)

theorem offset_eq (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (i : ℕ) :
    H.offset X ω a i = √(H.timePath X i ω) * (H.standardized X i ω - a) := by
  have hp := sqrt_pos.mpr (zero_lt_two.trans_le (H.time_ge X i ω))
  rw [offset, standardized_eq, mul_sub, mul_div_cancel₀ _ hp.ne', mul_comm a]

theorem small_of_harmonic (hw : HarmonicOrder (H.infoStep X ω)) : H.smallSteps X ω := by
  obtain ⟨_, _, c, hc, he⟩ := hw
  have ht : Tendsto (fun i : ℕ => (i + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hu := (ht.const_div_atTop c).sqrt
  rw [sqrt_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hu
  filter_upwards [he] with i hi
  rw [le_sqrt (abs_nonneg _) (div_nonneg hc.le (by positivity)), sq_abs]
  exact (le_div_iff₀' (by positivity)).mpr hi.2

theorem smallSteps.score (hs : H.smallSteps X ω) :
    Tendsto (fun n => |H.scorePath 0 X (n + 1) ω - H.scorePath 0 X n ω|) atTop (𝓝 0) := by
  unfold smallSteps at hs
  refine hs.congr fun n => ?_
  rw [score_succ, add_sub_cancel_left, scoreTerm, mul_zero, tanh_zero, sub_zero, abs_mul,
    show |sign (X n ω)| = 1 by cases X n ω <;> norm_num [sign], mul_one]

theorem SupportedPath.offset_returns (h : H.SupportedPath X ω) (hs : H.smallSteps X ω)
    (a b : ℝ) (he : 0 < ε) :
    ∃ᶠ i in atTop, |H.offset X ω a i - b| < ε :=
  root_returns h.clock h.lil hs.score a b he

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- One trigger, all continuous target increments and all fixed horizons. -/
theorem Follows.ae_tracks (hx : Follows P H 0 X) (E : Events) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.smallSteps X ω → (∃ᶠ n in atTop, triggered E X ω n) →
      Tracks (fun i => H.scorePath 0 X i ω) (fun i => H.timePath X i ω) (triggered E X ω) := by
  obtain ⟨A, _, hc, ha⟩ := Tube.tests
  have hall := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun m : ℕ => ae_all_iff.mpr fun k : ℕ =>
      hx.ae_restart E (by positivity : 0 ≤ (m + 1 : ℝ)) ((hc i j).stretch m)
        (by positivity : 0 < 1 / (k + 1 : ℝ))
  filter_upwards [hall] with ω hh ht hd hr
  exact tracks_of_tests (H.time_mono X ω) ha fun i j m k => hh i j m k ht hd hr

/-- Allow an arbitrary predictable center with small local drift,
provided the centered process returns to every neighborhood. -/
theorem Follows.ae_local_support (hx : Follows P H 0 X) (D : Weight) :
    ∀ᵐ ω ∂P,
      let d := fun i => D i (history X i ω)
      let Y := fun i => H.scorePath 0 X i ω - d i
      let T := fun i => H.timePath X i ω
      H.Growing X ω → H.smallSteps X ω → SlowDrift d T →
      (∀ b : ℝ, ∀ ε > (0 : ℝ), ∃ᶠ i in atTop, |Y i - b| < ε) → LocalSupport Y T := by
  let E (q : ℚ) (m : ℕ) : Events := fun n b =>
    |H.residual 0 n b - D n b - q| < 1 / (m + 1 : ℝ)
  have he := ae_all_iff.mpr fun q => ae_all_iff.mpr fun m => hx.ae_tracks (E q m)
  filter_upwards [he] with ω hh
  dsimp only
  intro ht hs hd hv
  exact support_of_tracks hd fun q m => hh q m ht hs (hv q _ (by positivity))

theorem Follows.ae_offset (hx : Follows P H 0 X) (hb : H.Bounded) (a : ℝ) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.smallSteps X ω →
      LocalSupport (H.offset X ω a) (fun i => H.timePath X i ω) := by
  filter_upwards [hx.ae_supported hb, hx.ae_local_support
    (fun n b => a * √(H.clock n b))] with ω hh he ht hs
  exact he ht hs (slow_root (hh ht).clock a) (fun b _ hp => (hh ht).offset_returns hs a b hp)

end Rati.SLT.DiscountProbe.ProbePlan
