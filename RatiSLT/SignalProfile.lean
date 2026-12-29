/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherWindows
import Rati.Learning.PowerProfile

/-! # Score profiles under power-law information growth

When the probe magnitudes converge, the ratio of Fisher information
to accumulated squared mismatch is a weighted mean with an explicit
limit. A power growth law for either clock then controls the profile
of the standardized score over a fraction of the observed history.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open ProductModel ProductModel.Edge ScaleIdentity
variable {μ ν : Measure ℝ} {f g : ℝ → ℝ} {p c : ℝ}
open Fisher Tube
variable {w : ℕ → ℝ}
variable {a β : ℝ}

def efficiency (u a : ℝ) := (cosh (a * u) ^ 2)⁻¹

theorem efficiency_pos (u a : ℝ) : 0 < efficiency u a :=
  inv_pos.mpr (pow_pos (cosh_pos _) _)

theorem efficiency_continuous (u : ℝ) : Continuous (efficiency u) :=
  ((continuous_cosh.comp (continuous_id.mul continuous_const)).pow 2).inv₀
    (fun _ => pow_ne_zero _ (cosh_pos _).ne')

theorem efficiency_eq (u a : ℝ) : efficiency u |a| = 1 - tanh (a * u) ^ 2 := by
  rw [efficiency, tanh_sech, ← cosh_abs (|a| * u), ← cosh_abs (a * u),
    abs_mul, abs_abs, abs_mul]

theorem mean_efficiency (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    mean (H.infoStep X ω) (fun i => efficiency u |H.pick i (history X i ω)|) n =
      information (H.designs X ω n) u / strength (H.designs X ω n) := by
  rw [mean, info_mass, timePath, clock, add_sub_cancel_left, information]
  simp only [efficiency_eq, infoStep]
  exact congrArg (· / strength (H.designs X ω n)) (Fin.sum_univ_eq_sum_range
    (fun i => H.pick i (history X i ω) ^ 2 * (1 - tanh (H.pick i (history X i ω) * u) ^ 2))
    n).symm

namespace SignalPath
variable (h : H.SignalPath u X ω)
include h

theorem efficiency_limit (hd : Tendsto (fun i => |H.pick i (history X i ω)|) atTop (𝓝 a)) :
    Tendsto (fun n => information (H.designs X ω n) u / strength (H.designs X ω n))
      atTop (𝓝 (efficiency u a)) := by
  have hw : ClockWeights (fun n => H.timePath X n ω) (H.infoStep X ω) :=
    of_increments h.clock (fun n => H.time_succ X n ω)
  exact (hw.mean_tendsto (((efficiency_continuous u).tendsto _).comp hd)).congr
    (mean_efficiency H u X ω)

theorem fisher_power (hu : |u| ≤ 1)
    (hg : PowerClock (fun n => H.timePath X n ω) β c)
    (hd : Tendsto (fun i => |H.pick i (history X i ω)|) atTop (𝓝 a)) :
    PowerClock (fun n => (H.fisherPlan u).timePath X n ω) β (efficiency u a * c) := by
  refine ⟨h.information_clock hu, hg.exponent, mul_pos (efficiency_pos _ _) hg.scale, ?_⟩
  have h₀ := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop (power_top hg.exponent)
  have he := h₀.add ((h.efficiency_limit hd).mul (hg.growth.sub h₀))
  rw [sub_zero, zero_add] at he
  refine he.congr' ?_
  filter_upwards [h.strength_top.eventually (eventually_gt_atTop 0)] with n hn
  rw [fisherPlan_time, add_div, ← sub_div]
  change _ + _ * ((2 + strength (H.designs X ω n) - 2) / _) = _
  rw [add_sub_cancel_left, ← mul_div_assoc, div_mul_cancel₀ _ hn.ne']

end SignalPath

theorem SupportedSignal.profile (h : H.SupportedSignal u X ω)
    (hg : PowerClock (fun n => (H.fisherPlan u).timePath X n ω) β c) :
    PrefixSupport (H.fisherScore u X ω) :=
  (h.paths.power hg).transfer (h.correct_offset h.valid)

theorem SupportedSignal.probe_profile (h : H.SupportedSignal u X ω)
    (hg : PowerClock (fun n => H.timePath X n ω) β c)
    (hd : Tendsto (fun i => |H.pick i (history X i ω)|) atTop (𝓝 a)) :
    PrefixSupport (H.fisherScore u X ω) :=
  h.profile (h.fisher_power h.valid hg hd)

end Rati.SLT.DiscountProbe.ProbePlan
