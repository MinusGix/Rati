/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogShiftTaylor
import RatiSLT.ReciprocalDecision
import Rati.Learning.OffsetOccupation

/-! # Pricing a displacement of the cutoff in raw score units

Shift the standardized score cutoff from a to a + b/√t. The
first-order price shifts use the derivatives of the two reports.
After transformation both price errors have order b²/t.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}

def directTangent (t a b : ℝ) := 1 + a ^ 2 + 2 * a * b / √t

def latentTangent (t a b : ℝ) := logShift a + 2 * logSlope a * b / √t

def tangentDirectPrice (t a b : ℝ) := directTangent t a b / t

def tangentLatentPrice (t a b : ℝ) := cappedPrice t (latentTangent t a b)

theorem tangent_error (ht : 0 < t) (a b : ℝ) :
    |directTangent t a b - (1 + (a + b / √t) ^ 2)| ≤ 2 * b ^ 2 / t ∧
    |latentTangent t a b - logShift (a + b / √t)| ≤ 2 * b ^ 2 / t := by
  have he : 2 * b ^ 2 / t = 2 * (b / √t) ^ 2 := by
    rw [div_pow, sq_sqrt ht.le, mul_div_assoc]
  rw [he]
  constructor
  · rw [directTangent, show 1 + a ^ 2 + 2 * a * b / √t - (1 + (a + b / √t) ^ 2) =
      -(b / √t) ^ 2 by ring, abs_neg, abs_of_nonneg (sq_nonneg _)]
    linarith only [sq_nonneg (b / √t)]
  have hh := logShift_taylor a (a + b / √t)
  rw [add_sub_cancel_left] at hh
  rw [latentTangent, abs_sub_comm, sub_add_eq_sub_sub, mul_div_assoc]
  exact hh

private theorem scaled (ht : 0 < t) (hb : |b| ≤ B) (hu : 2 * B ^ 2 ≤ t ^ (1 / 4 : ℝ))
    (hx : |x| ≤ 2 * b ^ 2 / t) : |t ^ (3 / 4 : ℝ) * x| ≤ 1 := by
  have hp := rpow_pos_of_pos ht (3 / 4 : ℝ)
  rw [abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hx hp.le).trans ?_
  rw [← mul_div_assoc, div_le_one ht]
  have he := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at he
  refine (mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_left he zero_le_two) hu) hp.le).trans_eq ?_
  rw [← rpow_add ht, show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, rpow_one]

theorem tangent_range (hδ : 0 < δ) (B : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ a ≥ δ, ∀ b : ℝ, |b| ≤ B →
      1 ≤ t ^ (1 / 8 : ℝ) * (a + b / √t) ∧
      |t ^ (3 / 4 : ℝ) * (directTangent t a b - (1 + (a + b / √t) ^ 2))| ≤ 1 ∧
      |t ^ (3 / 4 : ℝ) * (latentTangent t a b - logShift (a + b / √t))| ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually
      (eventually_ge_atTop (2 * B ^ 2)),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).atTop_mul_const (half_pos hδ)).eventually
      (eventually_ge_atTop 1), (tendsto_sqrt_atTop.const_div_atTop B).eventually
      (ge_mem_nhds (half_pos hδ))] with t ht hu hl hh a ha b hb
  refine ⟨hl.trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg ht.le _)),
    scaled ht hb hu (tangent_error ht a b).1, scaled ht hb hu (tangent_error ht a b).2⟩
  have he := (div_le_div_of_nonneg_right hb (sqrt_nonneg t)).trans hh
  rw [← abs_of_pos (sqrt_pos.mpr ht), ← abs_div] at he
  linarith only [ha, (abs_le.mp he).1]

def absoluteOffset (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (i : ℕ) :=
  |H.scorePath 0 X i ω| - a * √(H.timePath X i ω)

theorem absoluteOffset_sub (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a b : ℝ) (i : ℕ) :
    H.absoluteOffset X ω a i - b =
      √(H.timePath X i ω) * (|H.standardized X i ω| - (a + b / √(H.timePath X i ω))) := by
  have ht := sqrt_pos.mpr (zero_lt_two.trans_le (H.time_ge X i ω))
  rw [absoluteOffset, standardized_eq, abs_div, abs_of_pos ht, mul_sub,
    mul_div_cancel₀ _ ht.ne', mul_add, mul_div_cancel₀ _ ht.ne', mul_comm a, sub_add_eq_sub_sub]

def tangentAligned (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a b : ℝ) (i : ℕ) :=
  let t := H.timePath X i ω
  (H.absoluteOffset X ω a i < b ∧ H.directLevel X ω i < directTangent t a b ∧
    H.latentInverse X ω i < latentTangent t a b) ∨
  (b < H.absoluteOffset X ω a i ∧ directTangent t a b < H.directLevel X ω i ∧
    latentTangent t a b < H.latentInverse X ω i)

theorem Typical.tangent_margin (h : H.Typical X ω) (hδ : 0 < δ) (B : ℝ) :
    ∀ᶠ i in atTop, ∀ a ≥ δ, ∀ b : ℝ, |b| ≤ B → ¬H.tangentAligned X ω a b i →
      offsetBand |H.scorePath 0 X i ω| (H.timePath X i ω) a b := by
  have hh := h.margin_half (q := 3 / 4) (r := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hh, h.lil.grow.eventually (tangent_range hδ B)] with i hi hr a ha b hb hn
  have ht := zero_lt_two.trans_le (H.time_ge X i ω)
  have hp := sqrt_pos.mpr ht
  obtain ⟨hl, hu, hv⟩ := hr a ha b hb
  have he := H.absoluteOffset_sub X ω a b i
  rw [offsetBand, ← absoluteOffset, he, abs_mul, abs_of_pos hp, ← mul_assoc]
  apply hi _ hl
  intro hc
  apply hn
  rcases hc.agree (rpow_pos_of_pos ht _) hu hv with h | h
  · exact Or.inl ⟨sub_neg.mp (he.trans_lt
      (mul_neg_of_pos_of_neg hp (sub_neg.mpr h.1))), h.2⟩
  exact Or.inr ⟨sub_pos.mp (he.symm ▸ mul_pos hp (sub_pos.mpr h.1)), h.2⟩

end Rati.SLT.DiscountProbe.ProbePlan
