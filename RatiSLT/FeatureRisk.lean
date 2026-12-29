/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordMoments

/-! # The decision value of a latent feature

Suppose the complete feature determines the sampling law and its
distribution can be distinguished by the prefix tests. A coarser
revealed label preserves prediction value exactly when coarsening
does not change the conditional mean of the target. The target
itself need not be determined by the sampling law.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : W → T} {b : W → ℝ}
variable {E : Type*}
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {V : W → E} {K : Set E}

variable {M} {h f : W → ℝ}

omit [IsProbabilityMeasure ν] in
theorem ZeroMoments.sub (hh : M.ZeroMoments ν h) (hf : M.ZeroMoments ν f) :
    M.ZeroMoments ν (fun w => h w - f w) := by
  simpa only [mul_neg_one, sub_eq_add_neg] using hh.add (hf.scale (-1))

variable (M)

/-- Lack of any additional sampling information after conditioning
on a feature. The feature itself need not be observable. -/
def LawFactors (ν : Measure W) (L : W → T) : Prop :=
  ∀ n (a : Row n), Factors ν L (fun w => (M.rows n).law w a)

variable {M}

theorem LawFactors.residual (h : M.LawFactors ν L) (hL : Measurable L) (hg : UnitCost ν g) :
    M.ZeroMoments ν (fun w => g w - labelMean ν L g w) := by
  refine ⟨hg.integrable.sub (labelMean_unit hL hg).integrable, fun n a => ?_⟩
  simp_rw [mul_comm (g _ - _)]
  exact label_orthogonal hL hg (M.unit_row ν a) (h n a)

theorem LawFactors.posterior (h : M.LawFactors ν L) (hL : Measurable L) (hg : UnitCost ν g)
    (a : Row n) : (M.rows n).posterior ν g a = (M.rows n).posterior ν (labelMean ν L g) a :=
  M.posterior_eq_of_moment hL hg (label_orthogonal hL hg (M.unit_row ν a) (h n a))

theorem LawFactors.risk_eq_iff (h : M.LawFactors ν V)
    (hr : M.Reveals ν L) (hL : Measurable L) (hg : UnitCost ν g)
    (hV : Measurable V) (hK : IsCompact K) (hs : ∀ᵐ w ∂ν, V w ∈ K)
    (hsep : (M.multipliers ν V).SeparatesPoints) (hl : Factors ν V L) :
    M.fullRisk ν g = labelRisk ν L g ↔ labelMean ν V g =ᵐ[ν] labelMean ν L g := by
  rw [M.sameRisk_iff_zeroMoments hr hL hg]
  have hv := h.residual hV hg
  constructor
  · intro hz
    have hq := hz.sub hv
    simp only [sub_sub_sub_cancel_left] at hq
    have h0 := hq.ae_zero ((labelMean_unit hV hg).abs_le (labelMean_unit hL hg))
      hV hK hs hsep ((labelMean_factors ν V g).sub (hl.trans (labelMean_factors ν L g)))
    exact h0.mono fun _ ht => sub_eq_zero.mp ht
  intro he
  refine ⟨hg.integrable.sub (labelMean_unit hL hg).integrable, fun n a => ?_⟩
  refine (integral_congr_ae ?_).trans (hv.zero n a)
  filter_upwards [he] with w hw
  rw [hw]

theorem LawFactors.prediction_eq (h : M.LawFactors ν L) (hL : Measurable L) (hg : UnitCost ν g) :
    M.prediction ν g = M.prediction ν (labelMean ν L g) := by
  funext s
  unfold prediction predict
  simp_rw [h.posterior hL hg]

theorem labelRisk_second (hL : Measurable L) (hg : UnitCost ν g) :
    labelRisk ν L g + (∫ w, (labelMean ν L g w) ^ 2 ∂ν) = ∫ w, (g w) ^ 2 ∂ν := by
  have hz : UnitCost ν (fun _ => 0) :=
    ⟨measurable_const, .of_forall fun _ => ⟨le_rfl, zero_le_one⟩⟩
  simpa only [labelRisk, labelMean, mse, sub_zero] using
    (hg.mse_split hL.comap_le hz aestronglyMeasurable_const).symm

/-- Even an infinite sequence cannot distinguish variation beyond the
sampling features. The remaining error is exactly the risk of predicting
the mean given those features. -/
theorem LawFactors.risk_split (h : M.LawFactors ν L) (hL : Measurable L)
    (hg : UnitCost ν g) :
    M.fullRisk ν g = labelRisk ν L g + M.fullRisk ν (labelMean ν L g) := by
  have hb := labelMean_unit hL hg
  have hp := M.prediction_label hg
  rw [h.prediction_eq hL hg] at hp
  have he := hp.symm.trans (M.prediction_label hb)
  have hi {f : W → ℝ} (hf : UnitCost ν f) :
      M.fullRisk ν f +
        (∫ p, (labelMean (M.joint ν) Prod.snd (f ∘ Prod.fst) p) ^ 2 ∂M.joint ν) =
          ∫ w, (f w) ^ 2 ∂ν := by
    refine (labelRisk_second measurable_snd (M.unit_fst hf)).trans ?_
    exact M.integral_fst (g := fun w => (f w) ^ 2) (hf.measurable.pow_const (2 : ℕ))
  have heq := hi hg
  have he' := integral_congr_ae (he.fun_comp (fun x => x ^ 2))
  simp only [Function.comp_apply] at he'
  rw [he'] at heq
  linarith [hi hb, labelRisk_second hL hg]

end Rati.SLT.BinaryEvidence.HistoryModel
