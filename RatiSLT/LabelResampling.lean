/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ResidualValue

/-! # Comparing two draws that share the same label

Resample the parameter from the prior conditional on its label.
Each marginal has the original law. Differences between paired draws
isolate the variation which the label leaves unresolved.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : W → T} {b : W → ℝ}
variable [StandardBorelSpace W] [Nonempty W] (hL : Measurable L)

def labelPair (ν : Measure W) [IsProbabilityMeasure ν] (hL : Measurable L) : Measure (W × W) :=
  ν ⊗ₘ (condDistrib id L ν).comap L hL

instance : IsProbabilityMeasure (labelPair ν hL) := by
  unfold labelPair
  infer_instance

theorem labelPair_map :
    (labelPair ν hL).map (fun p => (L p.1, p.2)) = ν.map (fun w => (L w, w)) := by
  have h := compProd_map_condDistrib (μ := ν) hL.aemeasurable aemeasurable_id
  refine Eq.trans ?_ h
  ext A hA
  have hm : Measurable fun p : W × W => (L p.1, p.2) := by fun_prop
  rw [Measure.map_apply hm hA, labelPair, Measure.compProd_apply (hm hA),
    Measure.compProd_apply hA, lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hL]
  rfl

theorem labelPair_left : MeasurePreserving Prod.fst (labelPair ν hL) ν :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

theorem labelPair_right : MeasurePreserving Prod.snd (labelPair ν hL) ν := by
  refine ⟨measurable_snd, ?_⟩
  have he := congrArg (Measure.map Prod.snd) (labelPair_map (ν := ν) hL)
  have hm : Measurable fun p : W × W => (L p.1, p.2) := by fun_prop
  have ht : Measurable fun w => (L w, w) := by fun_prop
  rw [Measure.map_map measurable_snd hm, Measure.map_map measurable_snd ht] at he
  exact he.trans Measure.map_id

theorem labelPair_same [MeasurableEq T] :
    ∀ᵐ p ∂labelPair ν hL, L p.1 = L p.2 := by
  have hm : Measurable fun p : W × W => (L p.1, p.2) := by fun_prop
  apply ae_of_ae_map (p := fun p => p.1 = L p.2) hm.aemeasurable
  rw [labelPair_map]
  exact (ae_map_iff (hL.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun measurable_fst (hL.comp measurable_snd))).mpr (.of_forall fun _ => rfl)

theorem labelPair_ae {A : W → Prop} (h : ∀ᵐ w ∂ν, A w) :
    ∀ᵐ p ∂labelPair ν hL, A p.1 ∧ A p.2 :=
  ((labelPair_left hL).quasiMeasurePreserving.ae h).and
    ((labelPair_right hL).quasiMeasurePreserving.ae h)

theorem pair_left_unit (hg : UnitCost ν g) :
    UnitCost (labelPair ν hL) (g ∘ Prod.fst) :=
  ⟨hg.measurable.comp measurable_fst, (labelPair_left hL).quasiMeasurePreserving.ae hg.mem⟩

theorem pair_right_unit (hg : UnitCost ν g) :
    UnitCost (labelPair ν hL) (g ∘ Prod.snd) :=
  ⟨hg.measurable.comp measurable_snd, (labelPair_right hL).quasiMeasurePreserving.ae hg.mem⟩

theorem pair_cross (hb : UnitCost ν b) (hg : UnitCost ν g) :
    (∫ p, b p.1 * g p.2 ∂labelPair ν hL) =
      ∫ w, b w * labelMean ν L g w ∂ν := by
  have hi := (pair_left_unit hL hb).int_mul (pair_right_unit hL hg).integrable
  simp only [Function.comp_apply] at hi
  rw [labelPair, Measure.integral_compProd hi]
  apply integral_congr_ae
  filter_upwards [condExp_ae_eq_integral_condDistrib (μ := ν) hL aemeasurable_id
    hg.measurable.stronglyMeasurable hg.integrable] with w hw
  rw [integral_const_mul, Kernel.comap_apply]
  exact congrArg (b w * ·) hw.symm

omit [StandardBorelSpace W] [Nonempty W] in
theorem label_product (hL : Measurable L) (hb : UnitCost ν b) (hg : UnitCost ν g)
    (hf : Factors ν L b) :
    (∫ w, b w * g w ∂ν) = ∫ w, b w * labelMean ν L g w ∂ν := by
  have h := label_orthogonal hL hg hb hf
  simp_rw [mul_sub] at h
  rwa [integral_sub (hb.int_mul hg.integrable)
    (hb.int_mul (labelMean_unit hL hg).integrable), sub_eq_zero] at h

theorem pair_cross_eq (hb : UnitCost ν b) (hg : UnitCost ν g) :
    (∫ p, b p.1 * g p.2 ∂labelPair ν hL) = ∫ p, b p.2 * g p.1 ∂labelPair ν hL := by
  simp_rw [mul_comm (b (Prod.snd _))]
  rw [pair_cross hL hb hg, pair_cross hL hg hb]
  simp_rw [mul_comm (b _), mul_comm (g _)]
  rw [label_product hL (labelMean_unit hL hb) hg (labelMean_factors ν L b),
    label_product hL (labelMean_unit hL hg) hb (labelMean_factors ν L g)]
  simp only [mul_comm]

/-- Twice the residual covariance is the expected product of differences
between two draws given the same label. -/
theorem pair_difference (hb : UnitCost ν b) (hg : UnitCost ν g) :
    (∫ p, (b p.1 - b p.2) * (g p.1 - g p.2) ∂labelPair ν hL) =
      2 * ∫ w, b w * (g w - labelMean ν L g w) ∂ν := by
  have hb₁ := pair_left_unit hL hb
  have hb₂ := pair_right_unit hL hb
  have hg₁ := pair_left_unit hL hg
  have hg₂ := pair_right_unit hL hg
  have i₁₁ := hb₁.int_mul hg₁.integrable
  have i₂₁ := hb₂.int_mul hg₁.integrable
  have i₁₂ := hb₁.int_mul hg₂.integrable
  have i₂₂ := hb₂.int_mul hg₂.integrable
  simp only [Function.comp_apply] at i₁₁ i₂₁ i₁₂ i₂₂
  have hm : Measurable fun w => b w * g w := hb.measurable.mul hg.measurable
  have hl : (∫ p, b p.1 * g p.1 ∂labelPair ν hL) = ∫ w, b w * g w ∂ν := by
    rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
      (labelPair_left hL).map_eq]
  have hr : (∫ p, b p.2 * g p.2 ∂labelPair ν hL) = ∫ w, b w * g w ∂ν := by
    rw [← integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
      (labelPair_right hL).map_eq]
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub _ _, integral_sub i₁₁ i₁₂, integral_sub i₂₁ i₂₂, hl, hr,
    ← pair_cross_eq hL hb hg, pair_cross hL hb hg, integral_sub (hb.int_mul hg.integrable)
      (hb.int_mul (labelMean_unit hL hg).integrable)]
  · ring
  · exact i₁₁.sub i₁₂
  · exact i₂₁.sub i₂₂

end Rati.SLT.BinaryEvidence.HistoryModel
