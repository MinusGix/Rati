/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalTracking
import RatiSLT.PosteriorUpdate
import RatiSLT.ProbeHistory

/-! # Posterior updates vanish on every history

If squared probe strength diverges, the posterior tracks the best
signal in the interval. Otherwise individual probes vanish. Both
give vanishing updates in total variation, regardless of the signs.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H V : ProbePlan} {ω : Ω} {n : ℕ}
  {μ : Measure ℝ} {u v r p : ℝ} {g : ℝ → ℝ}
open Local
variable {W : Type*} [MeasurableSpace W] {ν : Measure W} {S : Set W}
  {G f : W → ℝ} {R : ℝ}

theorem signalLikelihood_succ (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) (v : ℝ) :
    H.signalLikelihood X (n + 1) ω v = H.signalLikelihood X n ω v *
      choice (H.pick n (history X n ω) * v) (X n ω) := by
  rw [signalLikelihood, likelihood, Fin.prod_univ_castSucc]
  rfl

theorem probes_vanish (ht : ¬H.Growing X ω) :
    Tendsto (fun n => |H.pick n (history X n ω)|) atTop (𝓝 0) := by
  have hh := (((H.finite_iff X ω).mp ht).tendsto_atTop_zero.comp
    (tendsto_add_atTop_nat 1)).sqrt
  simpa only [Function.comp_apply, realized, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hh

namespace Bounded
variable (hb : H.Bounded) (hs : SignalInterval ν S f R)
include hb hs

theorem update (hu : |u| ≤ 1)
    (hg : AEStronglyMeasurable G (ν.restrict S)) (hG : ∀ᵐ w ∂ν.restrict S, |G w| ≤ 1)
    (n : ℕ) :
    |H.signalPosterior X ω ν S G f (n + 1) - H.signalPosterior X ω ν S G f n| ≤
      |H.pick n (history X n ω)| / (1 - actionCap) *
        H.signalPosterior X ω ν S (fun w => |f w - u|) f n := by
  let d := H.pick n (history X n ω)
  have hv : |d * u| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (hb _ _)
  exact posterior_update (hs.integrable (H.designs X ω n) (records X ω n))
    (hs.integrable (H.designs X ω (n + 1)) (records X ω (n + 1)))
    (hs.error_integrable _ _ hu) (ae_of_all _ fun _ => (likelihood_pos _ _ _).le)
    (hs.evidence _ _) (hs.evidence _ _) (fun _ => signalLikelihood_succ _ _ _ _ _) hv hg hG

theorem uniform_steps (X : ℕ → Ω → Bool) (ω : Ω) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ G : W → ℝ, AEStronglyMeasurable G (ν.restrict S) →
      (∀ᵐ w ∂ν.restrict S, |G w| ≤ 1) →
      |H.signalPosterior X ω ν S G f (n + 1) - H.signalPosterior X ω ν S G f n| < ε := by
  have hc := sub_pos.mpr actionCap_mem.2
  by_cases ht : H.Growing X ω
  · have hB : Tendsto (fun n => strength (H.designs X ω n)) atTop atTop := by
      rw [designs_eq, cumulative_diverges_iff]
      exact (H.growing_iff X ω).mp ht
    have hh := (hs.tracks_fit (records X ω) (fun _ => hb.probes_le _) hB).const_mul
      (1 / (1 - actionCap))
    rw [mul_zero] at hh
    filter_upwards [hh.eventually (gt_mem_nhds he)] with n hn G hg hG
    have hu := (empiricalFit_spec (H.designs X ω n) (records X ω n) hs.radius.1).mem.trans
      hs.radius.2
    refine ((hb.update hs hu hg hG n).trans ?_).trans_lt hn
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hb _ _) hc.le)
      (div_nonneg (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (likelihood_pos _ _ _).le)
        (hs.evidence _ _).le)
  have hh := (probes_vanish ht).div_const (1 - actionCap)
  rw [zero_div] at hh
  filter_upwards [hh.eventually (gt_mem_nhds he)] with n hn G hg hG
  refine ((hb.update hs (u := 0) (by norm_num) hg hG n).trans ?_).trans_lt hn
  apply mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hc.le)
  unfold signalPosterior posteriorMean signalLikelihood
  rw [div_le_one (hs.evidence _ _)]
  apply integral_mono_ae (hs.error_integrable (z := 0) _ _ (by norm_num)) (hs.integrable _ _)
  filter_upwards [hs.feasible] with w hw
  rw [sub_zero]
  exact mul_le_of_le_one_left (likelihood_pos _ _ _).le (hw.trans hs.radius.2)

end Bounded
end Rati.SLT.DiscountProbe.ProbePlan
