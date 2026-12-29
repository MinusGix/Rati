/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LikelihoodTransfer
import RatiSLT.ThresholdGeometry

/-! # Transferring a polynomial error to a moving population

When the divergence uses strictly less than the available
power of exposure, its variance costs only an inverse
logarithm. The response can be any randomized event.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics Rati.Learning
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L s t : ℝ} {x : unitInterval}

theorem Geometry.variance_divergence (h : Geometry P B k L) (hk : 0 < k) (hl : 0 < L)
    (hx : x.val ≤ 1 / 2) :
    (P x).expect (fun y => (logRatio (P 0) (P x) y - divergence P x) ^ 2) ≤
      L / k * divergence P x := by
  refine (h.variance x hx).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  linarith only [mul_le_mul_of_nonneg_left (h.bounds hx).1 hl.le]

theorem Geometry.power_transfer (h : Geometry P B k L) (hb : 1 < B)
    (hk : 0 < k) (hl : 0 < L) (hx : x.val ≤ 1 / 2) (ht : s < t)
    (hd : divergence P x / log B ≤ s) {g : A → ℝ} (hg : ∀ y, g y ∈ Icc (0 : ℝ) 1) :
    (P x).expect g ≤ B ^ t * (P 0).expect g + (L / k * s / (t - s) ^ 2) / log B := by
  have ha := log_pos hb
  have hv := (div_le_iff₀ ha).mp hd
  have he := sub_pos.mpr ht
  have hu : klDiv (P x) (P 0) + (t - s) * log B ≤ log B * t := by
    unfold divergence at hv
    linarith only [hv]
  rw [rpow_def_of_pos (zero_lt_one.trans hb)]
  refine (response_transfer (h.positive 0) (h.positive x) hg (mul_pos he ha) hu).trans ?_
  refine add_le_add le_rfl ?_
  refine (div_le_div_of_nonneg_right ((h.variance_divergence hk hl hx).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))) (sq_nonneg _)).trans_eq ?_
  field_simp

end Rati.SLT.Switch
