/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherExpansion
import RatiSLT.NormalSignal

/-! # Interior paths for the normal approximation

The deterministic hypothesis on the score allows it to grow faster
than a bounded multiple of the square root of information. It follows
on the whole adaptive history from the iterated-logarithm upper bound.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Fisher
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w x y z r b c : ℝ}
variable {D : Design} {A : (n : ℕ) → Fin n → Bool} {n : ℕ}
  {g f : ℝ → ℝ}

structure Regular (D : Design) (A : (n : ℕ) → Fin n → Bool) (u : ℝ) : Prop where
  bounded : ∀ n i, |D n i| ≤ 1
  interior : |u| < 1
  grow : Tendsto (fun n => information (D n) u) atTop atTop
  small : Tendsto (fun n => score (D n) u (A n) ^ 2 / information (D n) u /
    √(information (D n) u)) atTop (𝓝 0)

namespace Regular
variable (h : Regular D A u)
include h

theorem root_top : Tendsto (fun n => √(information (D n) u)) atTop atTop :=
  tendsto_sqrt_atTop.comp h.grow

theorem positive : ∀ᶠ n in atTop, 0 < information (D n) u :=
  h.grow.eventually (eventually_gt_atTop _)

theorem center_limit : Tendsto (fun n => center (D n) (A n) u) atTop (𝓝 u) := by
  have he : Tendsto (fun n => (score (D n) u (A n) / information (D n) u) ^ 2)
      atTop (𝓝 0) := by
    refine (h.small.div_atTop h.root_top).congr' ?_
    filter_upwards [h.positive] with n hn
    rw [div_div, Real.mul_self_sqrt hn.le, div_div, div_pow, sq (information (D n) u)]
  have ht : Tendsto (fun n => score (D n) u (A n) / information (D n) u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [sqrt_sq_eq_abs, sqrt_zero, Function.comp_def] using he.sqrt
  simpa only [center, add_zero] using ht.const_add u

theorem center_interior : ∀ᶠ n in atTop, |center (D n) (A n) u| < 1 :=
  h.center_limit.abs.eventually (gt_mem_nhds h.interior)

theorem score_limit :
    Tendsto (fun n => score (D n) (center (D n) (A n) u) (A n) / √(information (D n) u))
      atTop (𝓝 0) := by
  have he := h.small.div_const curvature
  rw [zero_div] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [h.positive] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_pos.mpr hn),
    div_right_comm _ (√(information (D n) u)) curvature]
  exact div_le_div_of_nonneg_right
    (center_score (h.bounded n) h.interior.le hn _) (sqrt_nonneg _)

end Regular
end Rati.SLT.DiscountProbe.Fisher

namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open Fisher

theorem SignalPath.information_ge (h : H.SignalPath u X ω) (hu : |u| ≤ 1) :
    ∀ᶠ n in atTop, curvature * H.timePath X n ω ≤ information (H.designs X ω n) u := by
  filter_upwards [h.strength_top.eventually (eventually_ge_atTop 2)] with n hn
  have hh := information_lower (d := H.designs X ω n) (h.bounded.probes_le _) hu
  change curvature * (2 + strength (H.designs X ω n)) ≤ _
  refine le_trans ?_ hh
  linarith only [mul_le_mul_of_nonneg_left hn curvature_pos.le]

theorem SignalPath.regular (h : H.SignalPath u X ω) (hu : |u| < 1) :
    Regular (H.designs X ω) (records X ω) u := by
  refine ⟨fun _ => h.bounded.probes_le _, hu, h.information_top hu.le, ?_⟩
  have he := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num :
    (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp h.grow
  simp only [Real.rpow_one, ← Real.sqrt_eq_rpow, Function.comp_def] at he
  have ht := ((h.upper.sublog h.grow).mul he).div_const (curvature * √curvature)
  rw [zero_mul, zero_div] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h.information_ge hu.le] with n hn
  have hp := one_lt_two.trans_le (H.time_ge X n ω)
  have hc := curvature_pos
  have hh := zero_lt_one.trans hp
  have hi := (mul_pos hc hh).trans_le hn
  change ‖H.scorePath u X n ω ^ 2 / information (H.designs X ω n) u /
    √(information (H.designs X ω n) u)‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, div_mul_cancel₀ _ (log_pos hp).ne',
    div_div, div_div, div_div]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  have hb := mul_le_mul hn (sqrt_le_sqrt hn) (sqrt_nonneg _) hi.le
  rw [sqrt_mul hc.le] at hb
  refine le_trans ?_ hb
  exact le_of_eq (by ring)

end Rati.SLT.DiscountProbe.ProbePlan
