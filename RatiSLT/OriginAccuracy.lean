/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OriginReports
import RatiSLT.ModerateCorrection

/-! # Uniform accuracy through powers of the log clock

On any design with a polynomial saving in the fourth-power sum,
the error in recovering squared scores up to (log t)^m is smaller
than every fixed power of 1/log t.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u v t r : ℝ}
  {g : ℝ → ℝ} {D : Design} {a : (n : ℕ) → Fin n → Bool} {q : ℝ}
open Observable ProductModel
open Real

def attenuation (d : ι → ℝ) (a : ι → Bool) :=
  1 / (strength d * latentCost (likelihood d a))

def originRemainder (d : ι → ℝ) (a : ι → Bool) (m : ℕ) :=
  originError (strength d) (log (time d) ^ m) (exactTilt d a) (attenuation d a)
    (originDirect (strength d) (directCost (likelihood d a)) - score d 0 a ^ 2)
    (strength d * (exactCorrection d a - logShift (exactTilt d a)))

namespace SublogScore
variable (h : SublogScore D a)
include h

theorem time_ratio :
    Tendsto (fun n => time (D n) / strength (D n)) atTop (𝓝 1) := by
  have hh := (h.strength_top.const_div_atTop 2).add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [h.strength_top.eventually (eventually_gt_atTop 0)] with n hn
  rw [time, add_div, div_self hn.ne']

theorem log_div_strength (k : ℕ) :
    Tendsto (fun n => log (time (D n)) ^ k / strength (D n)) atTop (𝓝 0) := by
  have he := ((isLittleO_log_rpow_rpow_atTop k zero_lt_one).tendsto_div_nhds_zero.comp
    h.grow).mul h.time_ratio
  simp only [Function.comp_def, rpow_natCast, rpow_one, mul_one] at he
  refine he.congr fun n => ?_
  exact div_mul_div_cancel₀ (time_pos _).ne'

theorem exact_sublog :
    Tendsto (fun n => exactTilt (D n) (a n) ^ 2 / log (time (D n))) atTop (𝓝 0) := by
  have he := h.limit.mul h.time_ratio
  rw [mul_one] at he
  refine he.congr fun n => ?_
  have ht := time_pos (D n)
  rw [exact_tilt_sq, tilt, div_pow, root_sq]
  field_simp

theorem attenuation_limit (k : ℕ) :
    Tendsto (fun n => log (time (D n)) ^ k *
      (attenuation (D n) (a n) * (1 + exactTilt (D n) (a n) ^ 2))) atTop (𝓝 0) := by
  have hh := ((h.log_div_strength (k + 2)).mul
    ((h.log_top.const_div_atTop 1).add h.exact_sublog)).div h.latent_limit one_ne_zero
  rw [add_zero, mul_zero, zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [h.strength_top.eventually (eventually_gt_atTop 0)] with n hn
  have hl := Local.log_pos (D n)
  have hy := latentCost_pos (continuous_likelihood _ (a n)) (likelihood_pos (D n) _)
  rw [Pi.div_apply, attenuation, pow_add]
  field_simp

variable (hf : SublinearFourth D)
include hf

theorem origin_limit (k m : ℕ) :
    Tendsto (fun n => log (time (D n)) ^ k * originRemainder (D n) (a n) m)
      atTop (𝓝 0) := by
  have hh := (((h.log_div_strength (k + m * 2)).add (h.attenuation_limit (k + m))).add
    (h.exact_direct hf k).abs).add (h.exact_factor hf k).abs
  simp only [abs_zero, add_zero] at hh
  refine hh.congr fun n => ?_
  rw [originRemainder, originError, originDirect, abs_mul, abs_of_pos (pow_pos (Local.log_pos _) _),
    abs_mul, abs_of_pos (pow_pos (Local.log_pos _) _), pow_add, pow_mul, pow_add]
  ring

theorem origin_accuracy (k m : ℕ) :
    ∀ᶠ n in atTop,
      let b := strength (D n)
      let s := score (D n) 0 (a n) ^ 2
      let l := log (time (D n))
      let x := originDirect b (directCost (likelihood (D n) (a n)))
      let y := originLatent b (latentCost (likelihood (D n) (a n)))
      let e := originRemainder (D n) (a n) m
      min (l ^ m) s - e ≤ x ∧ x ≤ s + e ∧ min (l ^ m) s - e ≤ y ∧ y ≤ s + e ∧
        l ^ k * e < 1 := by
  have ha := h.attenuation_limit 0
  simp only [pow_zero, one_mul] at ha
  filter_upwards [h.strength_top.eventually (eventually_gt_atTop 0),
    ha.eventually (ge_mem_nhds zero_lt_one),
    (h.origin_limit hf k m).eventually (gt_mem_nhds zero_lt_one)] with n ht hu he
  have hz : score (D n) 0 (a n) ^ 2 = strength (D n) * exactTilt (D n) (a n) ^ 2 := by
    rw [exact_tilt_sq, mul_div_cancel₀ _ ht.ne']
  have hk : 0 ≤ attenuation (D n) (a n) :=
    one_div_nonneg.mpr (mul_nonneg ht.le (latentCost_pos (continuous_likelihood _ _)
      (likelihood_pos _ _)).le)
  have hh := origin_sandwich ht (pow_nonneg (Local.log_pos (D n)).le m) hz hk hu
    (origin_identity ht (a n))
  exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2, he⟩

end SublogScore
end Rati.SLT.DiscountProbe.Local
