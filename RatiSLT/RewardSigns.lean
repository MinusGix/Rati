/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InitialCost

/-! # Changing the sign of a sampled reward

A rule assigns probability p(x) to the positive sign at reward x.
This includes both forgetting the old sign and leaving it intact.
The magnitude distribution, the marginal likelihood for every record,
and the posterior for every even payoff are preserved.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {g F : ℝ → ℝ} {x r a b : ℝ}

structure SignRule where
  chance : ℝ → ℝ
  measurable : Measurable chance
  unit : ∀ x, chance x ∈ Icc (0 : ℝ) 1

namespace SignRule

variable (P : SignRule)

def complement : SignRule where
  chance x := 1 - P.chance x
  measurable := measurable_const.sub P.measurable
  unit x := ⟨sub_nonneg.mpr (P.unit x).2, sub_le_self _ (P.unit x).1⟩

def prior (μ : Measure ℝ) : Measure ℝ :=
  (weightedPrior μ P.chance).map (fun x => |x|) +
    (weightedPrior μ P.complement.chance).map (fun x => -|x|)

theorem split (μ : Measure ℝ) :
    weightedPrior μ P.chance + weightedPrior μ P.complement.chance = μ := by
  unfold weightedPrior
  rw [← withDensity_add_left P.measurable.ennreal_ofReal]
  refine Eq.trans ?_ (withDensity_one (μ := μ))
  congr 1
  ext x
  rw [Pi.add_apply, ← ENNReal.ofReal_add (P.unit x).1 (P.complement.unit x).1]
  simp [complement]

theorem dominated (μ : Measure ℝ) : weightedPrior μ P.chance ≤ μ :=
  (Measure.le_add_right le_rfl).trans_eq (P.split μ)

instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (weightedPrior μ P.chance) :=
  isFiniteMeasure_of_le μ (P.dominated μ)

instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (P.prior μ) :=
  by unfold prior; infer_instance

theorem abs_map (μ : Measure ℝ) :
    (P.prior μ).map (fun x => |x|) = μ.map (fun x => |x|) := by
  rw [prior, Measure.map_add _ _ measurable_id'.abs,
    Measure.map_map measurable_id'.abs measurable_id'.abs,
    Measure.map_map measurable_id'.abs (show Measurable (fun x : ℝ => -|x|) by fun_prop)]
  simp only [Function.comp_def, abs_neg, abs_abs]
  rw [← Measure.map_add _ _ measurable_id'.abs, split]

theorem total (μ : Measure ℝ) : P.prior μ univ = μ univ := by
  have hh := congrArg (fun ρ : Measure ℝ => ρ univ) (P.abs_map μ)
  simpa only [Measure.map_apply measurable_id'.abs MeasurableSet.univ, preimage_univ] using hh

instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (P.prior μ) :=
  ⟨(P.total μ).trans measure_univ⟩

theorem abs_preimage : (fun x : ℝ => |x|) ⁻¹' unitInterval = unitInterval := by
  ext x
  exact (abs_le (a := |x|)).symm.trans (by rw [abs_abs, abs_le]; rfl)

theorem neg_preimage : (fun x : ℝ => -|x|) ⁻¹' unitInterval = unitInterval := by
  ext x
  change -|x| ∈ Icc (-1 : ℝ) 1 ↔ _
  rw [mem_Icc, ← abs_le, abs_neg, abs_abs, abs_le]
  rfl

theorem magnitude (μ : Measure ℝ) : magnitudeLaw (P.prior μ) = magnitudeLaw μ := by
  have eq (ρ : Measure ℝ) : magnitudeLaw ρ =
      (ρ.map (fun x => |x|)).restrict unitInterval := by
    rw [Measure.restrict_map measurable_id'.abs measurableSet_Icc, abs_preimage]
    rfl
  rw [eq, eq, P.abs_map]

theorem normalized (μ : Measure ℝ) : P.prior μ unitInterval = μ unitInterval := by
  rw [← magnitudeLaw_total, magnitude, magnitudeLaw_total]

theorem radius (hμ : μ unitInterval ≠ 0) : priorRadius (P.prior μ) = priorRadius μ := by
  have hn := (P.normalized μ).trans_ne hμ
  have he (r : ℝ) : r < priorRadius (P.prior μ) ↔ r < priorRadius μ := by
    rw [lt_priorRadius hn, lt_priorRadius hμ, ← magnitudeTail_total, ← magnitudeTail_total μ,
      magnitudeTail, P.magnitude]
    rfl
  exact le_antisymm (not_lt.mp fun h => (lt_irrefl _) ((he _).mp h))
    (not_lt.mp fun h => (lt_irrefl _) ((he _).mpr h))

theorem mass_edge (μ : Measure ℝ) (r : ℝ) : P.prior μ (edge r) = μ (edge r) := by
  have h := congrArg (fun ρ : Measure ℝ => ρ {r}) (P.abs_map μ)
  simp only [Measure.map_apply measurable_id'.abs (measurableSet_singleton _)] at h
  exact h

instance (μ : Measure ℝ) [NullSingletonClass μ] : NullSingletonClass (P.prior μ) := by
  refine ⟨fun x => measure_mono_null (t := edge |x|)
    (singleton_subset_iff.mpr (show |x| = |x| from rfl)) ?_⟩
  rw [P.mass_edge]
  have h : edge |x| ⊆ {|x|, -|x|} := by
    intro y hy
    rcases le_total 0 y with hl | hl
    · exact Or.inl ((abs_of_nonneg hl).symm.trans hy)
    exact Or.inr (show y = -|x| by rw [← (show |y| = |x| from hy), abs_of_nonpos hl, neg_neg])
  exact measure_mono_null h ((Set.finite_singleton _).insert _ |>.measure_zero μ)

theorem integrable_mul {ρ : Measure ℝ} (h : Integrable F ρ) :
    Integrable (fun x => P.chance x * F x) ρ :=
  h.bdd_mul P.measurable.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (P.unit x).1]
      using (P.unit x).2)

theorem integral_part (μ : Measure ℝ) (g : ℝ → ℝ) :
    (∫ x in unitInterval, g x ∂weightedPrior μ P.chance) =
      ∫ x in unitInterval, P.chance x * g x ∂μ := by
  rw [weightedPrior, setIntegral_withDensity_eq_setIntegral_toReal_smul
    P.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Icc]
  simp only [ENNReal.toReal_ofReal (P.unit _).1, smul_eq_mul]

def mix (p a b : ℝ) := p * a + (1 - p) * b

def average (g : ℝ → ℝ) (x : ℝ) := mix (P.chance x) (g |x|) (g (-|x|))

theorem integral (μ : Measure ℝ) [IsFiniteMeasure μ] (hg : Continuous g) :
    (∫ x in unitInterval, g x ∂P.prior μ) = ∫ x in unitInterval, P.average g x ∂μ := by
  have hm : Measurable (fun x : ℝ => -|x|) := by fun_prop
  rw [prior, Measure.restrict_add, integral_add_measure hg.integrableOn_Icc hg.integrableOn_Icc,
    setIntegral_map measurableSet_Icc hg.aestronglyMeasurable measurable_id'.abs.aemeasurable,
    setIntegral_map measurableSet_Icc hg.aestronglyMeasurable hm.aemeasurable, abs_preimage,
    neg_preimage, P.integral_part, P.complement.integral_part]
  exact (integral_add (P.integrable_mul (hg.comp continuous_abs).integrableOn_Icc)
    (P.complement.integrable_mul (hg.comp continuous_abs.neg).integrableOn_Icc)).symm

theorem evidence_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (hc : Continuous F) :
    (∫ x in unitInterval, slice F x ∂P.prior μ) = ∫ x in unitInterval, slice F x ∂μ := by
  rw [P.integral μ (continuous_slice hc)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [average, slice_even, abs_slice_eq, mix]
  ring

theorem report (μ : Measure ℝ) [IsFiniteMeasure μ] (hc : Continuous F) (hg : Continuous g) :
    posteriorMean (P.prior μ) unitInterval g (slice F) =
      posteriorMean μ unitInterval (P.average g) (slice F) := by
  rw [posteriorMean, posteriorMean, P.evidence_eq μ hc,
    P.integral μ (g := fun x => g x * slice F x) (hg.mul (continuous_slice hc))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [average, mix, slice_even, abs_slice_eq]
  ring

theorem even (μ : Measure ℝ) [IsFiniteMeasure μ] (hc : Continuous F) (hg : Continuous g)
    (he : Function.Even g) :
    posteriorMean (P.prior μ) unitInterval g (slice F) =
      posteriorMean μ unitInterval g (slice F) := by
  rw [P.report μ hc hg]
  have hh : P.average g = g := by
    ext x
    have hx : g |x| = g x := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h, he x]
    rw [average, he, hx, mix]
    ring
  rw [hh]

end SignRule
end Rati.SLT.ProductModel
