/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryVisibility
import RatiSLTExamples.HistoryZero

/-!
# Prior mass above the critical speed

The only finite-energy parameters are zero signal and speeds above
1 / 2. If the signal prior has no atom at zero, positive prior mass on
faster disappearance forces the posterior probability of all slower
or critical speeds to zero under fair observations.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Rati.Learning BinaryEvidence MeasureTheory SingularLearningTheory Set Filter
open scoped Topology ENNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {S : Set U} {f g : U → ℝ}
  {ν : Measure ℝ} {n : ℕ}

def joint (μ : Measure U) (S : Set U) (ν : Measure ℝ) :=
  (μ.restrict S).prod ν

def jointCost (μ : Measure U) (S : Set U) (g f : U → ℝ) (ν : Measure ℝ) :=
  cost (joint μ S ν) (fun w => f w.1) Prod.snd (fun w => g w.1)

/-- Posterior probability of an exponent at most 1 / 2. -/
def learnableMass (μ : Measure U) (S : Set U) (f : U → ℝ) (ν : Measure ℝ) :=
  cost (joint μ S ν) (fun w => f w.1) Prod.snd
    (fun w => if w.2 ≤ 1 / 2 then 1 else 0)

theorem jointCost_full [IsFiniteMeasure ν] (hμ : μ S ≠ ⊤)
    (hf : Measurable f) (hg : IntegrableOn g S μ) (a : Row n) :
    jointCost μ S g f ν n a = posteriorMean μ S g (fun w => fullLikelihood ν a (f w)) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  let v := sequence (fun w : U × ℝ => f w.1) Prod.snd
  have hv : Measurable v := sequence_measurable (hf.comp measurable_fst) measurable_snd
  have hj : Integrable (fun w => g w.1 * model v n w a)
      ((μ.restrict S).prod ν) :=
    weighted_integrable hv ((show Integrable g (μ.restrict S) from hg).comp_fst _) n a
  have hi : Integrable (fun w => model v n w a) ((μ.restrict S).prod ν) := by
    simpa only [one_mul] using weighted_integrable hv
      (integrable_const (μ := (μ.restrict S).prod ν) (1 : ℝ)) n a
  rw [jointCost, cost, posteriorMean, posteriorMean, setIntegral_univ, setIntegral_univ,
    joint, integral_prod _ hi, integral_prod _ hj]
  simp_rw [integral_const_mul]
  rfl

/-- The cost from the joint law agrees with the earlier mixture of
likelihoods when the speed prior is supported on [0, 1 / 2]. -/
theorem jointCost_eq [IsFiniteMeasure ν] (hν : ∀ᵐ α ∂ν, α ∈ speeds)
    (hμ : μ S ≠ ⊤) (hf : Measurable f) (hg : IntegrableOn g S μ) (a : Row n) :
    jointCost μ S g f ν n a = mixedCost μ S g f ν a := by
  rw [jointCost_full hμ hf hg, fullLikelihood_eq hν]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)

include hiid

/-- A positive amount of mass above 1 / 2 is enough, however small.
The reward cost and the posterior probability of a learnable speed
converge on the very same history. -/
theorem selection [IsFiniteMeasure ν] (ha : ∀ᵐ α ∂ν, 0 ≤ α)
    (hs : 0 < ν (Ioi (1 / 2))) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hf : Measurable f) (hb : ∀ᵐ w ∂μ.restrict S, |f w| ≤ 1)
    (hx : ∀ᵐ w ∂μ.restrict S, f w ≠ 0)
    (hg : IntegrableOn g S μ) (h₀ : 0 ≤ g) (hg' : ∀ᵐ w ∂μ.restrict S, 0 < g w) :
    ∀ᵐ ω ∂P, (∃ c > (0 : ℝ),
      Tendsto (fun n => jointCost μ S g f ν n (history X n ω)) atTop (𝓝 c)) ∧
      Tendsto (fun n => learnableMass μ S f ν n (history X n ω)) atTop (𝓝 0) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  let ρ := (μ.restrict S).prod ν
  let u (w : U × ℝ) := f w.1
  have hm : Measurable u := hf.comp measurable_fst
  have hu : ∀ᵐ w ∂ρ, |u w| ≤ 1 ∧ 0 ≤ w.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hb).and (Measure.quasiMeasurePreserving_snd.ae ha)
  have hv : 0 < ρ (visible u Prod.snd) := by
    have h : 0 < ρ (univ ×ˢ Ioi (1 / 2)) := by
      rw [show ρ = _ from rfl, Measure.prod_prod, Measure.restrict_apply_univ]
      exact ENNReal.mul_pos hp.ne' hs.ne'
    exact h.trans_le (measure_mono fun w hw => Or.inr hw.2)
  have hr : 0 < ρ {w | 0 < g w.1 ∧ w ∈ visible u Prod.snd} := by
    refine hv.trans_eq (measure_congr ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hg'] with w hw
    exact ⟨fun h => ⟨hw, h⟩, And.right⟩
  let G (w : U × ℝ) : ℝ := if w.2 ≤ 1 / 2 then 1 else 0
  have h₁ : 0 ≤ G := fun w => by unfold G; split <;> norm_num
  have hi : Integrable G ρ := by
    have he : Measurable G := Measurable.ite (measurableSet_le measurable_snd measurable_const)
      measurable_const measurable_const
    refine (integrable_const (1 : ℝ)).mono' he.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    unfold G
    split <;> simp
  have hz : ρ {w | 0 < G w ∧ w ∈ visible u Prod.snd} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx] with w hw
    rintro ⟨hpos, hfin⟩
    rcases hfin with h | h
    · exact hw h
    · simp only [G, ite_eq_right (not_le.mpr h), lt_self_iff_false] at hpos
  have hj := (show Integrable g (μ.restrict S) from hg).comp_fst ν
  filter_upwards [cost_limit hiid hm measurable_snd hu hv hj (fun w => h₀ w.1),
    cost_limit hiid hm measurable_snd hu hv hi h₁] with ω h h'
  obtain ⟨c, _, hc, he⟩ := h
  obtain ⟨d, hd, hd', he'⟩ := h'
  have hdz : d = 0 := le_antisymm (le_of_not_gt fun hpos => (he'.mp hpos).ne' hz) hd
  exact ⟨⟨c, he.mpr hr, hc⟩, hdz ▸ hd'⟩

end Rati.SLT.DiscountProbe.Ages
