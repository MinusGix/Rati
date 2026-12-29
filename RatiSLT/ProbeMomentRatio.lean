/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PowerConcentration
import RatiSLT.ModerateCorrection

/-! # Ratios of even moments for empirical probes

A deterministic condition on the scores suffices for concentration
under every fixed even power of the reward.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open ProductModel Filter Set ScaleIdentity
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ}
  {D : Design} {a : (n : ℕ) → Fin n → Bool} {m : ℕ}
  {g w h v : ℝ → ℝ} {s t u c C q : ℝ}

def likelihoods (D : Design) (a : (n : ℕ) → Fin n → Bool) (n : ℕ) :=
  likelihood (D n) (a n)

theorem even_ratio_bound (hd : ∀ i, |d i| ≤ 1) (u : ι → Bool) (m : ℕ) :
    evenMoment d u (m + 1) / evenMoment d u m ≤ momentBound m (tilt d u) / time d := by
  have hp : 0 < evenMoment d u m :=
    evenMean_pos (continuous_likelihood _ _) (likelihood_pos _ _) _
  have ht := time_pos d
  rw [div_le_div_iff₀ hp ht, momentBound, div_mul_eq_mul_div, le_div_iff₀ (half_pos curvature_pos)]
  linarith only [even_step hd u m]

theorem momentBound_limit (ht : Tendsto (fun n => time (D n)) atTop atTop)
    (hs : Tendsto (fun n => score (D n) 0 (a n) / time (D n)) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n => momentBound m (tilt (D n) (a n)) / time (D n)) atTop (𝓝 0) := by
  have he := (tendsto_const_nhds (x := ((2 * m + 1 : ℕ) : ℝ) + 4 * curvature)).div_atTop ht
  have hu := (he.add ((hs.pow 2).div_const (2 * curvature))).div_const (curvature / 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at hu
  refine hu.congr fun n => ?_
  rw [momentBound, penalty, tilt_sq, div_pow]
  ring

theorem moment_ratio (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => time (D n)) atTop atTop)
    (hs : Tendsto (fun n => score (D n) 0 (a n) / time (D n)) atTop (𝓝 0)) (m : ℕ) :
    MomentRatio (likelihoods D a) m :=
  squeeze_zero (fun _ => div_nonneg (even_nonneg _ _ _) (even_nonneg _ _ _))
    (fun n => even_ratio_bound (hd n) (a n) m) (momentBound_limit ht hs m)

namespace SublogScore
variable (hs : SublogScore D a)
include hs

theorem concentration : DirectConcentration (likelihoods D a) :=
  ⟨fun _ => continuous_likelihood _ _, fun _ => likelihood_pos _ _, hs.direct_zero⟩

theorem small_score :
    Tendsto (fun n => score (D n) 0 (a n) / time (D n)) atTop (𝓝 0) := by
  have hh := hs.limit.mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs.grow)
  rw [mul_zero] at hh
  have he : Tendsto (fun n => (score (D n) 0 (a n) / time (D n)) ^ 2) atTop (𝓝 0) := by
    refine hh.congr fun n => ?_
    simp only [Function.comp_apply, id_eq, tilt_sq, div_pow]
    have := log_pos (D n)
    have := time_pos (D n)
    field_simp
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using he.sqrt

theorem ratios (m : ℕ) : MomentRatio (likelihoods D a) m :=
  moment_ratio hs.bounded hs.grow hs.small_score m

end SublogScore
end Rati.SLT.DiscountProbe.Local
