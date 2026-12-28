/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeMean

/-! # Ordinary posteriors with a true prior atom -/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}

open Asymptotics
variable [MeasurableSingletonClass W] {g : W → ℝ} {w₀ : W} {l m u v B : ℝ}

theorem Experiment.posterior_ae (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S)
    (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w) (hz : g w₀ = 0)
    (hu : ∀ᵐ ω ∂P, F ω w₀ = 1) :
    (fun ω => cost μ (weightedPrior μ g) S (F ω)) =ᵐ[P]
      fun ω => posteriorMean (Measure.dirac w₀ + μ) S g (F ω) := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  filter_upwards [hu, (h.total hS Subset.rfl hμ).prod_right_ae] with ω hω hi
  exact cost_eq_posteriorMean hS hw hg hg₀ hz hω hi

theorem posterior_bounds (h : HasLLCExponentsOn μ S K l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S K u v) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hw : w₀ ∈ S) (hg : Measurable g) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B)
    (hz : g w₀ = 0) (hc : 0 < c) (hC : 0 < C) (hp : 0 < p) (hM : 0 ≤ M) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ t in atTop,
      ∀ {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
        (F : X → W → ℝ) (D : X → ℝ), Experiment Q S K t c C p M F D →
        (∀ᵐ ω ∂Q, F ω w₀ = 1) →
      a * laplaceScale u (v + u) t ≤
          (∫ ω, posteriorMean (Measure.dirac w₀ + μ) S g (F ω) ∂Q) ∧
        (∫ ω, posteriorMean (Measure.dirac w₀ + μ) S g (F ω) ∂Q) ≤
          b * laplaceScale u (v + u) t := by
  have hB : 0 ≤ B := (hb w₀ hw).1.trans (hb w₀ hw).2
  obtain ⟨a, ha, b, hb', he⟩ := mean_bounds h h' hl hS hμ
    (weightedPrior_finite hS hμ fun w hw => (hb w hw).2) hK h₀ hc hC hp hM hB
  refine ⟨a, ha, b, hb', ?_⟩
  filter_upwards [he] with t ht
  intro X _ Q _ F D hF hu
  have heq := hF.posterior_ae hS hμ hw hg (fun w hw => (hb w hw).1) hz hu
  rw [← integral_congr_ae heq]
  apply ht Q F D hF
  filter_upwards [heq] with ω hω
  exact hω.trans_le (posteriorMean_bounded hS hB (hF.nonneg ω) hb).2

theorem order_of_bounds {ι : Type*} {f r : ι → ℝ} {L : Filter ι} {a b : ℝ} (ha : 0 < a)
    (hr : ∀ᶠ i in L, 0 < r i) (he : ∀ᶠ i in L, a * r i ≤ f i ∧ f i ≤ b * r i) :
    f =Θ[L] r := by
  have hp : ∀ᶠ i in L, 0 < f i := (hr.and he).mono fun _ hi => (mul_pos ha hi.1).trans_le hi.2.1
  constructor
  · refine IsBigO.of_bound b ?_
    filter_upwards [he, hr, hp] with i hi hri hpi
    simpa only [Real.norm_eq_abs, abs_of_pos hri, abs_of_pos hpi] using hi.2
  · refine IsBigO.of_bound a⁻¹ ?_
    filter_upwards [he, hr, hp] with i hi hri hpi
    rw [Real.norm_eq_abs, abs_of_pos hri, Real.norm_eq_abs, abs_of_pos hpi, le_inv_mul_iff₀ ha]
    exact hi.1

end Rati.SLT.Spike
