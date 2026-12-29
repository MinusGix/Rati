/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CrossoverScale

/-! # Width of the transition in price units

The unit of price displacement is smaller than the
reference price by a square-root logarithm. Squared
positive displacements count the loss in the regret rate.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {x y a b c B U D E M k K L A w p r s J T : ℝ}

def centerPrice (B J : ℝ) := √J / √(log B)

def widthPrice (B : ℝ) := √B / log B

theorem centerPrice_mul (hb : 1 < B) (J : ℝ) :
    centerPrice B J * √(log B) = √J :=
  div_mul_cancel₀ _ (sqrt_pos.mpr (log_pos hb)).ne'

theorem widthPrice_eq (hb : 1 < B) : widthPrice B = windowScale B / √(log B) := by
  rw [windowScale, div_div, mul_self_sqrt (log_pos hb).le, widthPrice]

theorem widthPrice_pos (hb : 1 < B) : 0 < widthPrice B :=
  div_pos (sqrt_pos.mpr (zero_lt_one.trans hb)) (log_pos hb)

theorem widthPrice_grows : Tendsto widthPrice atTop atTop := by
  have hh := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have h : Tendsto (fun B : ℝ => log B / √B) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow] using hh.tendsto_div_nhds_zero
  have he : Tendsto (fun B : ℝ => log B / √B) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h, (eventually_gt_atTop 1).mono fun _ hb =>
      div_pos (log_pos hb) (sqrt_pos.mpr (zero_lt_one.trans hb))⟩
  exact (tendsto_inv_nhdsGT_zero.comp he).congr fun _ => inv_div _ _

theorem widthPrice_relative :
    Tendsto (fun B => widthPrice B / windowScale B) atTop (𝓝 0) := by
  refine window_root_log.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with B h
  rw [Pi.inv_apply, widthPrice_eq h, div_right_comm, div_self (windowScale_pos h).ne', one_div]

theorem margin_displacement (hb : 1 < B) (J : ℝ) (hc : 0 < c) :
    (c - centerPrice B J) / widthPrice B =
      c / windowScale B * (√(log B) - √J / c) := by
  have ht := zero_lt_one.trans hb
  have hr := log_pos hb
  rw [widthPrice_eq hb, centerPrice, windowScale]
  field_simp

theorem windowPenalty_mul (ha : 0 < a) (hc : c ∈ Icc a b) (x : ℝ) :
    min 1 (a ^ 2) * windowPenalty x ≤ windowPenalty (c * x) ∧
      windowPenalty (c * x) ≤ max 1 (b ^ 2) * windowPenalty x := by
  have hp := ha.trans_le hc.1
  have he : max (c * x) 0 = c * max x 0 := by
    rw [mul_max_of_nonneg _ _ hp.le, mul_zero]
  have hl := (min_le_right (1 : ℝ) _).trans (pow_le_pow_left₀ ha.le hc.1 2)
  have hu := (pow_le_pow_left₀ hp.le hc.2 2).trans (le_max_right (1 : ℝ) _)
  unfold windowPenalty
  rw [he, mul_pow, mul_add, mul_one, mul_add (max _ _), mul_one]
  exact ⟨add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right hl (sq_nonneg _)),
    add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right hu (sq_nonneg _))⟩

end Rati.SLT.Switch
