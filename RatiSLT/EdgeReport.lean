/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EdgeWeight

/-! # The response of a reward payoff to the boundary fraction

Only four integrals of the prior enter a bounded payoff. They
determine whether the response is constant, strictly increasing
or strictly decreasing on the full range of ranks.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
  {L K : ℕ → ℝ → ℝ} {n : ℕ}
variable {r p q : ℝ}

def outerValue (μ : Measure ℝ) (r : ℝ) (g : ℝ → ℝ) :=
  ∫ x in unitInterval, g x * outerWeight r x ∂μ

def edgeValue (μ : Measure ℝ) (r : ℝ) (g : ℝ → ℝ) :=
  ∫ x in unitInterval, g x * edgeWeight r x ∂μ

def report (μ : Measure ℝ) (r : ℝ) (g : ℝ → ℝ) (p : ℝ) :=
  (outerValue μ r g + p * edgeValue μ r g) / (outerMass μ r + p * edgeMass μ r)

def determinant (μ : Measure ℝ) (r : ℝ) (g : ℝ → ℝ) :=
  edgeValue μ r g * outerMass μ r - outerValue μ r g * edgeMass μ r

theorem report_posterior [IsFiniteMeasure μ] (hr : 0 < r)
    (hg : AEStronglyMeasurable g (μ.restrict unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict unitInterval, |g x| ≤ 1) (p : ℝ) :
    posteriorMean μ unitInterval g (weight r p) = report μ r g p := by
  have hh : ∀ᵐ x ∂μ.restrict unitInterval, ‖g x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hb
  have hi := Integrable.bdd_mul (outer_integrable μ hr) hg hh
  have hj := Integrable.bdd_mul (edge_integrable μ hr) hg hh
  rw [posteriorMean, total _ hr, report, edgeValue, outerValue, ← integral_const_mul,
    ← integral_add hi (hj.const_mul p)]
  simp only [weight, mul_add, mul_left_comm _ p]

theorem report_zero (μ : Measure ℝ) (r : ℝ) (g : ℝ → ℝ) :
    report μ r g 0 = outerValue μ r g / outerMass μ r := by simp [report]

theorem report_one (μ : Measure ℝ) (r : ℝ) (g : ℝ → ℝ) :
    report μ r g 1 =
      (outerValue μ r g + edgeValue μ r g) / (outerMass μ r + edgeMass μ r) := by simp [report]

variable (ho : 0 < outerMass μ r)
include ho

theorem denominator_pos (hp : 0 ≤ p) : 0 < outerMass μ r + p * edgeMass μ r :=
  add_pos_of_pos_of_nonneg ho (mul_nonneg hp (edgeMass_nonneg _ _))

theorem continuous_report (g : ℝ → ℝ) : ContinuousOn (report μ r g) (Icc 0 1) :=
  (continuous_const.add (continuous_id'.mul continuous_const)).continuousOn.div
    (continuous_const.add (continuous_id'.mul continuous_const)).continuousOn
    (fun _ hp => (denominator_pos ho hp.1).ne')

theorem report_sub (hp : 0 ≤ p) (hq : 0 ≤ q) (g : ℝ → ℝ) :
    report μ r g q - report μ r g p = (q - p) * determinant μ r g /
      ((outerMass μ r + q * edgeMass μ r) * (outerMass μ r + p * edgeMass μ r)) := by
  rw [report, report, div_sub_div _ _ (denominator_pos ho hq).ne' (denominator_pos ho hp).ne',
    determinant]
  congr 1
  ring

theorem decreasing (hd : determinant μ r g < 0) : StrictAntiOn (report μ r g) (Icc 0 1) := by
  intro p hp q hq h
  rw [← sub_neg, report_sub ho hp.1 hq.1]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr h) hd)
    (mul_pos (denominator_pos ho hq.1) (denominator_pos ho hp.1))

theorem increasing (hd : 0 < determinant μ r g) : StrictMonoOn (report μ r g) (Icc 0 1) := by
  intro p hp q hq h
  rw [← sub_pos, report_sub ho hp.1 hq.1]
  exact div_pos (mul_pos (sub_pos.mpr h) hd)
    (mul_pos (denominator_pos ho hq.1) (denominator_pos ho hp.1))

theorem constant_iff (g : ℝ → ℝ) (c : ℝ) :
    (∀ p ∈ Icc (0 : ℝ) 1, report μ r g p = c) ↔
      determinant μ r g = 0 ∧ report μ r g 0 = c := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨fun h => ⟨?_, h _ h₀⟩, ?_⟩
  · rcases lt_trichotomy (determinant μ r g) 0 with hd | hd | hd
    · exact ((decreasing ho hd h₀ h₁ zero_lt_one).ne
        ((h _ h₁).trans (h _ h₀).symm)).elim
    · exact hd
    exact ((increasing ho hd h₀ h₁ zero_lt_one).ne ((h _ h₀).trans (h _ h₁).symm)).elim
  rintro ⟨he, hh⟩ p hp
  rw [← hh, ← sub_eq_zero, report_sub ho le_rfl hp.1, he, mul_zero, zero_div]

end Rati.SLT.ProductModel.Edge
