/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.NullCalibration
import RatiSLT.AdaptiveCurve
import RatiSLT.DirectLimit

/-! # Optimal conditional risk with a finite budget for the null odds -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
open Selection

def minimumRisk (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) :=
  lowerMean P (evidenceSample D Y n) (riskSample D Y n)

omit [IsProbabilityMeasure P] in
theorem sampleModel (hx : IsProbeSample P (D n) 0 (Y n)) :
    Model P (evidenceSample D Y n) (riskSample D Y n) :=
  ⟨(measurable_of_finite (scaledEvidence (D n))).comp hx.joint_law.measurable,
    fun _ => scaledEvidence_pos _ _,
    (measurable_of_finite (scaledRisk (D n))).comp hx.joint_law.measurable,
    hx.joint_law.integrable_comp_of_integrable (g := scaledRisk (D n)) Integrable.of_finite⟩

/-- The finite-record optimum cannot get substantially below one,
regardless of how rare the selected records are. -/
theorem risk_floor {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, |d i| ≤ 1)
    (a : ι → Bool) : 1 - 4 * errorCoeff / time d ≤ scaledRisk d a := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ
    (fun b => |score d 0 b|) Finset.univ_nonempty
  refine le_trans ?_ (risk_mono (hb a (Finset.mem_univ a)))
  have hm : tilt d b ^ 2 ≤ 1 := calc
    _ = (probeChannel d 0).expect (fun _ => tilt d b ^ 2) := (ProbDist.expect_const _ _).symm
    _ ≤ (probeChannel d 0).expect (fun c => tilt d c ^ 2) := by
      refine ProbDist.expect_mono _ fun c => sq_le_sq.mpr ?_
      rw [tilt, tilt, abs_div, abs_div]
      exact div_le_div_of_nonneg_right (hb c (Finset.mem_univ _)) (abs_nonneg _)
    _ ≤ 1 := by
      rw [tilt_moment, div_le_one (time_pos d)]
      exact le_add_of_nonneg_left zero_le_two
  have hl : (1 + tilt d b ^ 2) ^ 2 ≤ 4 := by
    nlinarith only [hm, sq_nonneg (tilt d b)]
  have hu := (square_error hd b).trans ((polynomial_le _).trans
    (mul_le_mul_of_nonneg_left hl errorCoeff_pos.le))
  rw [mul_comm (time d), ← le_div_iff₀ (time_pos _)] at hu
  unfold scaledRisk
  rw [mul_comm errorCoeff] at hu
  linarith only [(abs_le.mp hu).1, sq_nonneg (tilt d b)]

theorem minimumRisk_bounds (hx : IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ i, |D n i| ≤ 1) (hr : 0 ≤ r) :
    minimumRisk P D Y n r ∈ Icc (1 - 4 * errorCoeff / time (D n))
      (2 + meanConstant / time (D n)) := by
  have h := (sampleModel hx).problem hr
  refine ⟨h.bound (fun _ => risk_floor hd _), h.minimum_le_mean.trans ?_⟩
  unfold riskSample
  rw [hx.integral_joint (scaledRisk (D n))]
  unfold scaledRisk
  rw [ProbDist.expect_const_mul]
  exact sub_le_iff_le_add'.mp (abs_le.mp (direct_mean_error hd)).2

theorem sampled_share (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {a : ℝ} (ha : 0 ≤ a) :
    TendstoInDistribution (fun n ω =>
      (floorShare (evidenceSample D Y n) a ω, riskSample D Y n ω))
      atTop (fun z => (floorShare normalEvidence a z, normalRisk z))
      (fun _ => P) (gaussianReal 0 1) := by
  have hc : Continuous (floorShare normalEvidence a) := normalEvidence_continuous.div
    (continuous_const.add normalEvidence_continuous)
    (fun z => (add_pos_of_nonneg_of_pos ha (normalEvidence_pos z)).ne')
  have hv : Continuous normalRisk := by unfold normalRisk; fun_prop
  refine (tight hx).limit (clt hx hd ht) ?_ (hc.prodMk hv) fun z => ?_
  · intro n
    exact (((sampleModel (hx n)).problem ha).floor_meas.prodMk
      (sampleModel (hx n)).loss_meas).aemeasurable
  have hz := atStatistic.stat P atTop (statistic D Y) z
  have ht' := ht.comp (atStatistic.fst P atTop (statistic D Y) z)
  have h := (evidence_tendsto hd (n := Prod.fst) ht' hz).div_const 2
  have he : Tendsto (fun i => evidenceSample D Y i.1 i.2) (atStatistic P atTop (statistic D Y) z)
      (𝓝 (normalEvidence z)) := h.congr fun _ => (scaledEvidence_eq _ _).symm
  have hu := square_tendsto hd (n := Prod.fst) (a := fun i j => Y i.1 j i.2) ht' hz
  have hp := add_pos_of_nonneg_of_pos ha (normalEvidence_pos z)
  exact (he.div (he.const_add a) hp.ne').prodMk_nhds hu

theorem minimumRisk_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : 0 ≤ r) :
    Tendsto (fun n => minimumRisk P D Y n r) atTop (𝓝 (adaptiveScale r)) := by
  obtain ⟨C, hc, he⟩ := direct_powers 2
  have hs (n) := (sampleModel (hx n)).problem hr
  refine minimum_limit (normalModel.problem hr) (Eventually.of_forall hs)
    (balance_limit (sampled_share hx hd ht hr)
      (Eventually.of_forall fun n ω => Ioc_subset_Icc_self ((hs n).floor_mem ω))
      hc.le (Eventually.of_forall fun n => ?_))
  let f := fun a => scaledRisk (D n) a ^ 2
  exact ⟨(hx n).joint_law.integrable_comp_of_integrable (g := f) Integrable.of_finite,
    ((hx n).integral_joint f).trans_le (he _ (hd n))⟩

end Rati.SLT.DiscountProbe.Local
