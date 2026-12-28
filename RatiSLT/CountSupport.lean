/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PacedRestart
import RatiSLT.TangentBoundary
import Rati.Learning.CountProfile

/-! # Score profiles in ordinary observation time

Under adaptive probes of harmonic order, the centered score can
trace any continuous path over all but an arbitrarily small initial
fraction of the observations. We fix the score threshold first.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}

/-- Use an auxiliary deterministic plan solely for its information clock. -/
def countPlan := fixed (fun n => √(countClock (n + 1) - countClock n))

theorem countPlan_time (X : ℕ → Ω → Bool) (ω : Ω) :
    (fun i => countPlan.timePath X i ω) = countClock := by
  funext i
  induction i with
  | zero => simp [timePath, clock, info, strength, countClock]
  | succ i ih =>
    rw [time_succ, ih]
    change countClock i + √(countClock (i + 1) - countClock i) ^ 2 = _
    rw [sq_sqrt (sub_nonneg.mpr (countClock_mono (Nat.le_succ i)))]
    ring

structure ProfilePath (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) : Prop
    extends H.BoundaryPath X ω a where
  profile : PrefixSupport (H.absoluteOffset X ω a)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_count_support (hx : Follows P H 0 X) (hb : H.Bounded) (a : ℝ) :
    ∀ᵐ ω ∂P, HarmonicOrder (H.infoStep X ω) →
      LocalSupport (H.offset X ω a) countClock := by
  filter_upwards [hx.ae_paced_offset hb countPlan a] with ω hh hw
  rw [countPlan_time] at hh
  have he := countClock_bounds (T := fun i => H.timePath X i ω) hw (fun i => H.time_succ X i ω)
  exact hh (growing_of_harmonic hw) (small_of_harmonic hw) he.1 he.2

theorem Follows.ae_profile (hx : Follows P H 0 X) (hb : H.Bounded) (ha : 0 < a) :
    ∀ᵐ ω ∂P, HarmonicOrder (H.infoStep X ω) → H.ProfilePath X ω a := by
  filter_upwards [hx.ae_boundary_path hb ha, hx.ae_count_support hb a] with ω hh he hw
  have hs := he hw
  unfold offset at hs
  exact ⟨hh hw, (hs.abs_sub countClock_mono
    ((tendsto_sqrt_atTop.comp (growing_of_harmonic hw)).const_mul_atTop ha)).prefix⟩

end Rati.SLT.DiscountProbe.ProbePlan
