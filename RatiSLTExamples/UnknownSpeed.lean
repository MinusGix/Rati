/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ShiftMixture
import RatiSLT.BinaryRegression
import RatiSLTExamples.WeakLimits

/-!
# An unknown power in a fresh batch

A single unknown exponent governs all actions in the batch. A change
of magnitude on one side of zero is exactly a translation of this
exponent. As a consequence, no testing or estimation rule can recover
the magnitude even pointwise for every subcritical exponent.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open Rati.Learning MeasureTheory Filter BinaryRegression Set
open scoped Topology

variable {x y α : ℝ} {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Fresh observations, with the decay exponent still fixed. -/
def family (n : ℕ) (x : ℝ) : LawFamily ℝ (Fin n → Bool) where
  law α := probeChannel (batch (decay α) n) x
  measurable a := by
    refine ((continuous_law a).comp (f := fun α i => batch (decay α) n i * x) ?_).measurable
    refine continuous_pi fun i => ?_
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    exact ((Real.continuous_const_rpow hn.ne').comp continuous_neg).mul continuous_const

/-- The exponent is drawn independently of the reward, once per record. -/
def record (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :=
  (family n x).average μ

/-- The three possible reward signs, including the no-signal case. -/
def label (x : ℝ) : Option Bool := if x = 0 then none else some (decide (0 < x))

def reference : Option Bool → ℝ
  | none => 0
  | some true => 1
  | some false => -1

theorem reference_mem (s : Option Bool) : |reference s| ≤ 1 := by
  rcases s with _ | (_ | _) <;> norm_num [reference]

theorem label_reference (s : Option Bool) : label (reference s) = s := by
  rcases s with _ | (_ | _) <;> norm_num [label, reference]

theorem scale_label (x : ℝ) : ∃ k > (0 : ℝ), k * x = reference (label x) := by
  rcases lt_trichotomy x 0 with h | h | h
  · exact ⟨(-x)⁻¹, inv_pos.mpr (neg_pos.mpr h), by
      simp [label, h.ne, h.not_gt, reference]⟩
  · exact ⟨1, one_pos, by simp [h, label, reference]⟩
  · exact ⟨x⁻¹, by positivity, by simp [label, h.ne', h, reference]⟩

def shift (k : ℝ) (n : ℕ) := Real.log k / Real.log n

theorem shift_zero (k : ℝ) : Tendsto (shift k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Equality of the entire experiment at the translated exponent,
before marginalizing. -/
theorem translate {k : ℝ} (hk : 0 < k) (hn : 1 < n) (x α : ℝ) :
    (family n x).law α = (family n (k * x)).law (α + shift k n) := by
  have hp : (1 : ℝ) < n := by exact_mod_cast hn
  have ht := Real.log_pos hp
  have h : decay (α + shift k n) n * k = decay α n := by
    unfold decay shift
    rw [neg_add, Real.rpow_add (by linarith : (0 : ℝ) < n),
      Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n) (-(Real.log k / Real.log n)),
      mul_neg, mul_div_cancel₀ _ ht.ne', Real.exp_neg, Real.exp_log hk, mul_assoc,
      inv_mul_cancel₀ hk.ne', mul_one]
  change law (fun _ : Fin n => decay α n * x) = law (fun _ => decay (α + shift k n) n * (k * x))
  simp only [← mul_assoc, h]

theorem rescale_tv (hμ : μ ≪ volume) (x : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => tvDist (record μ n x) (record μ n (k * x))) atTop (𝓝 0) := by
  apply LawFamily.shift_tv_tendsto (F := fun n => family n x)
    (G := fun n => family n (k * x)) hμ (shift_zero k)
  filter_upwards [eventually_gt_atTop 1] with n hn using translate hk hn x

theorem reference_tv (hμ : μ ≪ volume) (x : ℝ) :
    Tendsto (fun n => tvDist (record μ n x) (record μ n (reference (label x)))) atTop (𝓝 0) := by
  obtain ⟨k, hk, h⟩ := scale_label x
  rw [← h]
  exact rescale_tv hμ x hk

theorem same_sign (hμ : μ ≪ volume) (h : label x = label y) :
    Tendsto (fun n => tvDist (record μ n x) (record μ n y)) atTop (𝓝 0) := by
  have ht := (reference_tv hμ x).add (reference_tv hμ y)
  rw [zero_add, h] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => tvDist_nonneg _ _) fun n => ?_
  rw [tvDist_symm (record μ n y)]
  exact tvDist_triangle _ _ _

end Rati.SLT.DiscountProbe.UnknownSpeed
