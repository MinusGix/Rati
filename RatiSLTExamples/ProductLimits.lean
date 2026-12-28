/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CalibrationTilt
import RatiSLT.ProductDecision
import RatiSLTExamples.WeakLimits
import RatiSLTExamples.ProductRecovery

/-!
# What a scalar posterior learns about a latent reward

For independent uniform coordinates (x,y), the posterior mean of x²
is exactly the posterior mean of a continuous function of xy. Thus
one contraction theorem applies to the direct and latent learners at
every signal, including the crossing and both extreme products.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open ProbeRates MeasureTheory Filter Set
open scoped Topology ENNReal

theorem product_decision {F : ℝ → ℝ} (hF : Continuous F) :
    posteriorMean volume box (fun w => w 0 ^ 2) (fun w => F (w 0 * w 1)) =
    posteriorMean volume box (fun w => ProductDecision.cost (w 0 * w 1))
      (fun w => F (w 0 * w 1)) := by
  have hc := ProductDecision.continuous_cost
  unfold posteriorMean
  rw [(box_integrals (fun x y => x ^ 2 * F (x * y)) (by unfold Function.uncurry; fun_prop)).1,
    (box_integrals (fun x y => ProductDecision.cost (x * y) * F (x * y))
      (by unfold Function.uncurry; fun_prop)).1, ProductDecision.iterated_integral hF]

namespace Calibration

variable {t : ℝ}

private def segment (z r : ℝ) := Icc (max (-1) (z - r)) (min 1 (z + r))

private theorem segment_pos {z r : ℝ} (hz : |z| ≤ 1) (hr : 0 < r) :
    0 < volume (segment z r) := by
  rw [segment, Real.volume_Icc, ENNReal.ofReal_pos, sub_pos]
  obtain ⟨hl, hh⟩ := abs_le.mp hz
  exact max_lt (lt_min (by norm_num) (by linarith)) (lt_min (by linarith) (by linarith))

private theorem segment_mem {x z r : ℝ} (hx : x ∈ segment z r) :
    |x| ≤ 1 ∧ |x - z| ≤ r := by
  obtain ⟨⟨h, h'⟩, g, g'⟩ := And.intro (max_le_iff.mp hx.1) (le_min_iff.mp hx.2)
  exact ⟨abs_le.mpr ⟨h, g⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem mass (ht : |t| ≤ 1) (f : W → ℝ)
    (h : ∀ w ∈ box, |f w - t| ≤ |w 0 - t| + |w 1 - 1|) :
    HasLocalMass volume box f t := by
  intro r hr
  let c : W := ![t, 1]
  let T := univ.pi (fun i => segment (c i) (r / 2))
  have hs : T ⊆ box := fun w hw i hi => abs_le.mp (segment_mem (hw i hi)).1
  refine ⟨T, hs, MeasurableSet.univ_pi fun _ => measurableSet_Icc, ?_, ?_⟩
  · change 0 < (Measure.pi fun _ : Fin 2 => volume) T
    unfold T
    rw [Measure.pi_pi, Fin.prod_univ_two]
    exact ENNReal.mul_pos (segment_pos ht (half_pos hr)).ne'
      (segment_pos (le_of_eq abs_one) (half_pos hr)).ne'
  · intro w hw
    refine (h w (hs hw)).trans ?_
    exact (add_le_add (segment_mem (hw 0 (mem_univ _))).2
      (segment_mem (hw 1 (mem_univ _))).2).trans_eq (add_halves _)

theorem direct_mass (ht : |t| ≤ 1) : HasLocalMass volume box (fun w => w 0) t :=
  mass ht _ (fun _ _ => le_add_of_nonneg_right (abs_nonneg _))

theorem product_mass (ht : |t| ≤ 1) : HasLocalMass volume box (fun w => w 0 * w 1) t := by
  refine mass ht _ fun w hw => ?_
  rw [show w 0 * w 1 - t = (w 0 - t) + w 0 * (w 1 - 1) by ring]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_coord_le hw 0)

variable {ι : Type*} [Fintype ι]

def direct (d : ι → ℝ) := designCost volume box (fun w => w 0 ^ 2) (fun w => w 0) d

def latent (d : ι → ℝ) :=
  designCost volume box (fun w => w 0 ^ 2) (fun w => w 0 * w 1) d

theorem latent_eq (d : ι → ℝ) (a : ι → Bool) : latent d a =
    designCost volume box (fun w => ProductDecision.cost (w 0 * w 1))
      (fun w => w 0 * w 1) d a :=
  product_decision (continuous_likelihood d a)

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {D : ∀ n, I n → ℝ} {V : ∀ n, I n → ℝ}

private theorem of_continuous {g : ℝ → ℝ} (hg : Continuous g) (f : W → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ w ∈ box, |f w - t| ≤ r → |g (f w) - g t| ≤ ε := by
  obtain ⟨r, hr, he⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := t)) ε hε
  refine ⟨r / 2, half_pos hr, fun w _ hw => ?_⟩
  rw [← Real.dist_eq]
  exact (he (x := f w) (by rw [Real.dist_eq]; linarith)).le

/-- The same observed distribution supports two different decisions
even as the learned scalar uncertainty vanishes. -/
theorem decision_limits (ht : |t| ≤ 1) (hd : ∀ n i, |D n i| ≤ 1)
    (h : Tendsto (fun n => rate (D n) (V n) t) atTop (𝓝 0)) :
    Tendsto (fun n => deviation (V n) (direct (D n)) (t ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => deviation (V n) (latent (D n)) (ProductDecision.cost t)) atTop (𝓝 0) := by
  have hμ : volume box ≠ ⊤ := by simp [box_volume]
  constructor
  · exact decision_limit box_measurable hμ (by fun_prop) square_mem_unit (by fun_prop)
      (fun _ hw => abs_coord_le hw 0) (direct_mass ht)
      ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2⟩
      (of_continuous (continuous_id'.pow 2) _) hd h
  · have he (n : ℕ) : latent (D n) =
        designCost volume box (fun w => ProductDecision.cost (w 0 * w 1))
          (fun w => w 0 * w 1) (D n) := funext (latent_eq _)
    simp_rw [he]
    exact decision_limit box_measurable hμ
      (ProductDecision.continuous_cost.measurable.comp (by fun_prop))
      (fun _ hw => ProductDecision.cost_mem (abs_prod_le hw)) (by fun_prop)
      (fun _ hw => abs_prod_le hw) (product_mass ht) (ProductDecision.cost_mem ht)
      (of_continuous ProductDecision.continuous_cost _) hd h

theorem opposite_actions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Z : ℕ → Ω → ℝ} {a b c : ℝ}
    (h₁ : TendstoInMeasure P Y atTop (fun _ => a))
    (h₂ : TendstoInMeasure P Z atTop (fun _ => b)) (hc : a < c) (hc' : c < b) :
    Tendsto (fun n => P.real {ω | ¬ (Y n ω < c ∧ c < Z n ω)}) atTop (𝓝 0) := by
  have h₃ := tendstoInMeasure_iff_measureReal_norm.mp h₁ _ (sub_pos.mpr hc)
  have h₄ := tendstoInMeasure_iff_measureReal_norm.mp h₂ _ (sub_pos.mpr hc')
  have hu := h₃.add h₄
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => measureReal_nonneg) fun n => ?_
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  simp only [mem_ofPred, mem_union, Real.norm_eq_abs]
  by_cases h' : Y n ω < c
  · have h'' := le_of_not_gt (fun hc' => hω ⟨h', hc'⟩)
    exact Or.inr ((sub_le_sub_left h'' _).trans (by rw [abs_sub_comm]; exact le_abs_self _))
  · exact Or.inl ((sub_le_sub_right (le_of_not_gt h') _).trans (le_abs_self _))

/-- With any fixed safe cost strictly between the two limits, the
direct learner takes the risky action and the latent learner takes
the safe action, with probability tending to one on the same records. -/
theorem separated_actions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → I n → Bool}
    (hX : ∀ n, MeasurePreserving (X n) P (BinaryRegression.law (V n)).toPMF.toMeasure)
    (ht : |t| ≤ 1) (hd : ∀ n i, |D n i| ≤ 1)
    (h : Tendsto (fun n => rate (D n) (V n) t) atTop (𝓝 0))
    {c : ℝ} (hc : t ^ 2 < c) (hc' : c < ProductDecision.cost t) :
    Tendsto (fun n => P.real {ω | ¬ (direct (D n) (X n ω) < c ∧ c < latent (D n) (X n ω))})
      atTop (𝓝 0) := by
  obtain ⟨h₁, h₂⟩ := decision_limits ht hd h
  exact opposite_actions (probability_of_deviation hX h₁) (probability_of_deviation hX h₂) hc hc'

end Calibration
end Rati.SLT.DiscountProbe
