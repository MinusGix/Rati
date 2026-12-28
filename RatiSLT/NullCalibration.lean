/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScaleCurve
import RatiSLT.PosteriorOrder
import RatiSLT.NormalSelection
import RatiSLT.LocalLimit
import RatiSLT.ScoreMoments

/-! # Recovering the prior odds of the null model

Scale the prior odds against the direct model by √t. The ratio of
mean baseline risk to mean posterior mass, multiplied by t, is a
monotone function of the scaled odds. Its limit is strictly increasing
from two to infinity.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}

def evidenceSample (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) (ω : Ω) :=
  scaledEvidence (D n) (fun i => Y n i ω)

def riskSample (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) (ω : Ω) :=
  scaledRisk (D n) (fun i => Y n i ω)

def selected (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) :=
  Selection.mean P (evidenceSample D Y n) (riskSample D Y n)

theorem selected_eq (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (hr : 0 ≤ r) :
    selected P D Y n (root (D n) * r) =
      time (D n) * (∫ ω, withNull r 0 (likelihood (D n) (fun i => Y n i ω)) ∂P) /
        (∫ ω, slab r (likelihood (D n) (fun i => Y n i ω)) ∂P) := by
  simp only [selected, Selection.mean, weightedMean, riskSample, evidenceSample, share_eq_slab,
    scaledRisk, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [without_latent (continuous_likelihood _ _) (likelihood_pos _ _) hr]
  ring

theorem sampled_joint (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    TendstoInDistribution (fun n ω => (evidenceSample D Y n ω, riskSample D Y n ω))
      atTop (fun z => (normalEvidence z, normalRisk z)) (fun _ => P) (gaussianReal 0 1) := by
  have hc : Continuous normalRisk := by unfold normalRisk; fun_prop
  refine (tight hx).limit (clt hx hd ht) ?_ (normalEvidence_continuous.prodMk hc) fun z => ?_
  · intro n
    exact ((measurable_of_finite fun a => (scaledEvidence (D n) a, scaledRisk (D n) a)).comp
      (hx n).joint_law.measurable).aemeasurable
  have hz := atStatistic.stat P atTop (statistic D Y) z
  have ht' := ht.comp (atStatistic.fst P atTop (statistic D Y) z)
  have he := (evidence_tendsto hd (n := Prod.fst) ht' hz).div_const 2
  have hu := square_tendsto hd (n := Prod.fst) (a := fun i j => Y i.1 j i.2) ht' hz
  exact (he.congr fun _ => (scaledEvidence_eq _ _).symm).prodMk_nhds hu

omit [IsProbabilityMeasure P] in
private theorem risk_integrable (hx : IsProbeSample P (D n) 0 (Y n)) :
    Integrable (riskSample D Y n) P :=
  hx.joint_law.integrable_comp_of_integrable (g := scaledRisk (D n)) Integrable.of_finite

theorem selected_mono (hx : IsProbeSample P (D n) 0 (Y n)) :
    MonotoneOn (selected P D Y n) (Ici 0) :=
  Selection.mean_mono ((measurable_of_finite (scaledEvidence (D n))).comp hx.joint_law.measurable)
    (fun _ => scaledEvidence_pos _ _) (risk_integrable hx)
    (fun _ _ => evidence_order _ _ _)

theorem selected_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : 0 ≤ r) : Tendsto (fun n => selected P D Y n r) atTop (𝓝 (normalSelected r)) := by
  obtain ⟨C, hc, he⟩ := direct_powers 2
  refine Selection.mean_limit (sampled_joint hx hd ht) normalEvidence_pos
    (fun _ _ => scaledEvidence_pos _ _) hc.le (Eventually.of_forall fun n => ?_) hr
  let f := fun a => scaledRisk (D n) a ^ 2
  exact ⟨(hx n).joint_law.integrable_comp_of_integrable (g := f) Integrable.of_finite,
    ((hx n).integral_joint f).trans_le (he _ (hd n))⟩

theorem selected_curve (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    ScaleCurve atTop (selected P D Y) normalSelected := by
  refine ⟨fun n => selected_mono (hx n), ?_, fun _ hr => selected_limit hx hd ht hr,
    normalSelected_strict, normalSelected_zero.symm ▸ zero_lt_two,
    normalSelected_continuous, normalSelected_top⟩
  intro n
  have hp (ω) : 0 < evidenceSample D Y n ω := scaledEvidence_pos _ _
  have hr (ω) : 0 < riskSample D Y n ω := scaledRisk_pos _ _
  rw [selected, Selection.mean_zero _ hp, integral_pos_iff_support_of_nonneg
    (fun ω => (hr ω).le) (risk_integrable (hx n)),
    show Function.support (riskSample D Y n) = univ from
      eq_univ_of_forall fun ω => (hr ω).ne', measure_univ]
  exact zero_lt_one

end Rati.SLT.DiscountProbe.Local
