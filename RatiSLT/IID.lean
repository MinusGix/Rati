/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Empirical
import RatiSLT.Finite
import Mathlib.Probability.Moments.Variance

/-!
# Posterior decision rates from IID observations

First handle a finite family of centered random features, with no finiteness
assumption on the observation space. For a finite alphabet the centered cell
counts give such features automatically under relative finite variance.
-/

namespace Rati.SLT

open Rati.Learning SingularLearningTheory MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {Ω X W ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {q : Measure X}
  {Xs : ℕ → Ω → X} [Fintype ι]

private theorem sum_sq_moment (hiid : IsIIDSample q Xs P)
    {z : X → ℝ} (hz : Measurable z) (hz₂ : MemLp z 2 q) (hz₀ : ∫ x, z x ∂q = 0)
    (n : ℕ) :
    Integrable (fun ω => (∑ i ∈ Finset.range n, z (Xs i ω)) ^ 2) P ∧
    (∫ ω, (∑ i ∈ Finset.range n, z (Xs i ω)) ^ 2 ∂P) = n * variance z q := by
  let Y (i : ℕ) (ω : Ω) := z (Xs i ω)
  have hm (i : ℕ) : MemLp (Y i) 2 P := hz₂.comp_measurePreserving (hiid.measurePreserving i)
  have hs := memLp_finsetSum' (Finset.range n) (fun i _ => hm i)
  have he (i : ℕ) : ∫ ω, Y i ω ∂P = 0 := by
    have h := hiid.measurePreserving i
    unfold Y
    rw [← integral_map h.measurable.aemeasurable hz.aestronglyMeasurable, h.map_eq, hz₀]
  have hs₀ : ∫ ω, (∑ i ∈ Finset.range n, Y i) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hm i).integrable one_le_two)]
    simp [he]
  have hv := IndepFun.variance_sum (s := Finset.range n) (fun i _ => hm i)
    (fun i _ j _ hij => (hiid.indep.indepFun hij).comp hz hz)
  rw [variance_of_integral_eq_zero hs.aemeasurable hs₀] at hv
  have hy (i : ℕ) : variance (Y i) P = variance z q :=
    (hiid.measurePreserving i).variance_fun_comp hz.aemeasurable
  constructor
  · simpa only [Finset.sum_apply, Y] using hs.integrable_sq
  · simp only [hy, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hv
    simpa only [Finset.sum_apply, Y, Pi.pow_apply] using hv

private theorem score_tail (hiid : IsIIDSample q Xs P)
    {z : ι → X → ℝ} (hz : ∀ i, Measurable (z i)) (hz₂ : ∀ i, MemLp (z i) 2 q)
    (hz₀ : ∀ i, ∫ x, z i x ∂q = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0 : ℝ), ∀ n : ℕ, 0 < n →
      P {ω | A * n ≤ ∑ i, (∑ j ∈ Finset.range n, z i (Xs j ω)) ^ 2} ≤ ENNReal.ofReal ε := by
  let V := ∑ i, variance (z i) q
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => variance_nonneg _ _
  let A := (V + 1) / ε
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, hA, fun n hn => ?_⟩
  have h (i : ι) := sum_sq_moment hiid (hz i) (hz₂ i) (hz₀ i) n
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _))
    (integrable_finsetSum Finset.univ (fun i _ => (h i).1)) (A * n)
  rw [integral_finsetSum _ (fun i _ => (h i).1)] at ht
  simp_rw [fun i => (h i).2, ← Finset.mul_sum] at ht
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le]
  refine (mul_le_mul_iff_right₀ (show 0 < A * (n : ℝ) by positivity)).mp (ht.trans ?_)
  change (n : ℝ) * V ≤ A * n * ε
  have he : A * ε = V + 1 := div_mul_cancel₀ _ hε.ne'
  rw [mul_comm A, mul_assoc, he]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A finite-dimensional centered feature expansion suffices, even on
continuous observation spaces. Features need only be square integrable.
The coefficient bound allows the same score event to control *all* w. -/
theorem relativeFluctuations_of_features (hiid : IsIIDSample q Xs P)
    {S : Set W} {K : W → ℝ} {f : X → W → ℝ} {C : ℝ} (hC : 0 < C)
    (z : ι → X → ℝ) (a : W → ι → ℝ)
    (hz : ∀ i, Measurable (z i)) (hz₂ : ∀ i, MemLp (z i) 2 q)
    (hz₀ : ∀ i, ∫ x, z i x ∂q = 0)
    (ha : ∀ w ∈ S, ∑ i, a w i ^ 2 ≤ C * K w)
    (hrep : ∀ᵐ x ∂q, ∀ w ∈ S, f x w - K w = ∑ i, z i x * a w i) :
    HasRelativeFluctuations P S K
      (fun n ω w => (∑ j ∈ Finset.range n, f (Xs j ω) w) / n) := by
  intro ε hε
  obtain ⟨A, hA, ht⟩ := score_tail hiid hz hz₂ hz₀ hε
  have he : ∀ᵐ ω ∂P, ∀ j, ∀ w ∈ S, f (Xs j ω) w - K w = ∑ i, z i (Xs j ω) * a w i :=
    ae_all_iff.mpr fun j => (hiid.measurePreserving j).quasiMeasurePreserving.ae hrep
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine le_trans (measure_mono_ae ?_) (ht n hn)
  filter_upwards [he] with ω hω
  intro hbad
  by_contra hsmall
  apply hbad
  intro w hw
  have hsum : (n : ℝ) * ((∑ j ∈ Finset.range n, f (Xs j ω) w) / n) - n * K w =
      ∑ i, (∑ j ∈ Finset.range n, z i (Xs j ω)) * a w i := by
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [← fun j => hω j w hw, Finset.sum_sub_distrib]
    simp
  rw [hsum]
  simp only [not_le] at hsmall
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  exact (mul_le_mul hsmall.le (ha w hw) (by positivity) (by positivity)).trans_eq (by ring)

/-- RFV also bounds the population loss, since its square is at most
the second moment of the log ratio. No finiteness assumption on X. -/
theorem rfv_loss_bounds [IsProbabilityMeasure q] {d : ℕ} {p : (Fin d → ℝ) → X → ℝ}
    {w₀ : Fin d → ℝ} {S : Set (Fin d → ℝ)} (h : RelativelyFiniteVariance q p w₀ S) :
    ∃ B > (0 : ℝ), ∀ w ∈ S, 0 ≤ excessLoss q p w₀ w ∧ excessLoss q p w₀ w ≤ B := by
  obtain ⟨C, hC, he⟩ := h
  refine ⟨C⁻¹, by positivity, fun w hw => ?_⟩
  obtain ⟨hi, hu⟩ := he w hw
  have hn := (mul_nonneg hC.le (integral_nonneg fun _ => sq_nonneg _)).trans hu
  refine ⟨hn, ?_⟩
  have hv := variance_nonneg (fun x => logDensityRatio p w₀ x w) q
  rw [variance_eq_sub hi, sub_nonneg] at hv
  simp only [Pi.pow_apply] at hv
  have hl := (mul_le_mul_of_nonneg_left hv hC.le).trans hu
  rw [← one_div, le_div_iff₀ hC]
  by_cases hz : excessLoss q p w₀ w = 0
  · simp [hz]
  have hpos := lt_of_le_of_ne hn (Ne.symm hz)
  change C * excessLoss q p w₀ w ^ 2 ≤ _ at hl
  exact (mul_le_mul_iff_left₀ hpos).mp (by linarith)

variable [Fintype X] [MeasurableSingletonClass X] {d : ℕ}
  {Q : ProbDist X ℝ} {p : (Fin d → ℝ) → X → ℝ} {w₀ : Fin d → ℝ}
  {S : Set (Fin d → ℝ)}

theorem ae_support (Q : ProbDist X ℝ) :
    ∀ᵐ x ∂Q.toPMF.toMeasure, Q x ≠ 0 := by
  have hs : ∀ᵐ x ∂Q.toPMF.toMeasure, x ∈ Q.toPMF.support := by
    simpa only [PMF.restrict_toMeasure_support] using
      (ae_restrict_mem (μ := Q.toPMF.toMeasure) Q.toPMF.support_countable.measurableSet)
  exact hs.mono fun x hx he => (Q.toPMF.mem_support_iff x).mp hx
    (by rw [ProbDist.toPMF_apply, he, ENNReal.ofReal_zero])

/-- Standardized indicators realize a finite feature expansion under RFV.
The identity is only needed on the data support. -/
theorem finite_features (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure p w₀ S) :
    ∃ C > (0 : ℝ), ∃ (z : X → X → ℝ) (a : (Fin d → ℝ) → X → ℝ),
      (∀ i, ∫ x, z i x ∂Q.toPMF.toMeasure = 0) ∧
      (∀ w ∈ S, ∑ i, a w i ^ 2 ≤ C * excessLoss Q.toPMF.toMeasure p w₀ w) ∧
      (∀ᵐ x ∂Q.toPMF.toMeasure, ∀ w ∈ S,
        logDensityRatio p w₀ x w - excessLoss Q.toPMF.toMeasure p w₀ w =
          ∑ i, z i x * a w i) := by
  classical
  obtain ⟨C, hC, h⟩ := hrfv
  let z (i x : X) := ((if i = x then 1 else 0) - Q i) / Real.sqrt (Q i)
  let a (w : Fin d → ℝ) (i : X) := Real.sqrt (Q i) * logDensityRatio p w₀ i w
  refine ⟨C⁻¹, inv_pos.mpr hC, z, a, ?_, ?_, ?_⟩
  · intro i
    rw [ProbDist.integral_toPMF, ProbDist.expect]
    simp only [z, ← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Q.sum_eq_one, mul_ite, mul_one, mul_zero]
    simp
  · intro w hw
    have hv := (le_inv_mul_iff₀ hC).mpr (h w hw).2
    rw [ProbDist.integral_toPMF, ProbDist.expect] at hv
    simpa only [a, mul_pow, Real.sq_sqrt (Q.nonneg _)] using hv
  · filter_upwards [ae_support Q] with x hx'
    intro w _
    have he (i : X) : z i x * a w i =
        ((if i = x then 1 else 0) - Q i) * logDensityRatio p w₀ i w := by
      by_cases hi : Q i = 0
      · have hne : i ≠ x := fun hix => hx' (hix ▸ hi)
        simp [z, a, hi, hne]
      · unfold z a
        rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr
          (lt_of_le_of_ne (Q.nonneg i) (Ne.symm hi))).ne']
    simp_rw [he, sub_mul, Finset.sum_sub_distrib]
    rw [excessLoss, ProbDist.integral_toPMF, ProbDist.expect]
    simp [ite_mul]

/-- Every finite-alphabet model with relatively finite variance admits
the uniform control. Zero-probability cells are allowed in the data law. -/
theorem relativeFluctuations_finite (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure p w₀ S) :
    HasRelativeFluctuations P S (excessLoss Q.toPMF.toMeasure p w₀)
      (empiricalExcessLoss p w₀ Xs) := by
  obtain ⟨_, hC, z, a, hz, ha, hrep⟩ := finite_features hrfv
  exact relativeFluctuations_of_features (f := logDensityRatio p w₀)
    hiid hC z a (fun _ => measurable_of_finite _) (fun _ => MemLp.of_discrete) hz ha hrep

variable {μ : Measure (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
    {M : (Fin d → ℝ) → ProbDist X ℝ}

theorem measurable_excessLoss_finite (Q : ProbDist X ℝ) (w₀ : Fin d → ℝ)
    (hM : ∀ x, Measurable fun w => M w x) :
    Measurable (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) := by
  unfold excessLoss
  simp_rw [ProbDist.integral_toPMF, ProbDist.expect]
  exact Finset.measurable_fun_sum _ fun x _ =>
    measurable_const.mul (Real.measurable_log.comp (measurable_const.div (hM x)))

omit [IsProbabilityMeasure P] in
theorem measurable_empirical_finite (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (w₀ : Fin d → ℝ) (hM : ∀ x, Measurable fun w => M w x) (n : ℕ) :
    Measurable (Function.uncurry (empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n)) := by
  have hs (x : X) : Measurable (logDensityRatio (fun v => (M v).prob) w₀ x) :=
    Real.measurable_log.comp (measurable_const.div (hM x))
  have hr : Measurable (Function.uncurry (logDensityRatio (fun v => (M v).prob) w₀)) :=
    measurable_from_prod_countable_right hs
  exact (Finset.measurable_fun_sum (Finset.range n) fun i _ =>
    hr.comp (((hiid.measurePreserving i).measurable.comp measurable_fst).prodMk
      measurable_snd)).div_const _

/-- Expected cost for the ordinary sample posterior. The likelihood is
the product of model probabilities of the observations, with no reference
parameter, empirical centering or inverse-temperature adjustment. -/
noncomputable def samplePosteriorCost (μ : Measure (Fin d → ℝ)) (S : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → ℝ) (M : (Fin d → ℝ) → ProbDist X ℝ)
    (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) : ℝ :=
  (∫ w in S, g w * ∏ i ∈ Finset.range n, M w (Xs i ω) ∂μ) /
    (∫ w in S, ∏ i ∈ Finset.range n, M w (Xs i ω) ∂μ)

omit [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- The reference likelihood cancels sample by sample on the data support. -/
theorem samplePosteriorCost_eq_gibbsCost (hS : MeasurableSet S)
    (h₀ : AbsCont Q (M w₀)) (h : ∀ w ∈ S, AbsCont Q (M w))
    {n : ℕ} (hn : 0 < n) {ω : Ω} (hx : ∀ i, Q (Xs i ω) ≠ 0) :
    samplePosteriorCost μ S g M Xs n ω =
      gibbsCost μ S g (empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n ω) n := by
  let B (w : Fin d → ℝ) := ∏ i ∈ Finset.range n, M w (Xs i ω)
  let L := empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n ω
  have hb : B w₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h₀ _ (hx i)
  have he (w : Fin d → ℝ) (hw : w ∈ S) :
      Real.exp (-(n * L w)) = B w / B w₀ := by
    unfold L empiricalExcessLoss
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Real.exp_neg, Real.exp_sum]
    have hr (i : ℕ) : Real.exp (logDensityRatio (fun v => (M v).prob) w₀ (Xs i ω) w) =
        M w₀ (Xs i ω) / M w (Xs i ω) :=
      Real.exp_log (div_pos (h₀.pos_of_pos (lt_of_le_of_ne (Q.nonneg _) (hx i).symm))
        ((h w hw).pos_of_pos (lt_of_le_of_ne (Q.nonneg _) (hx i).symm)))
    simp_rw [hr, Finset.prod_div_distrib, inv_div]
    rfl
  have hnum : (∫ w in S, g w * Real.exp (-(n * L w)) ∂μ) =
      (∫ w in S, g w * B w ∂μ) / B w₀ := by
    rw [← integral_div]
    exact setIntegral_congr_fun hS fun w hw => by simp only [he w hw, mul_div_assoc]
  have hden : laplaceIntegral μ S L n = (∫ w in S, B w ∂μ) / B w₀ := by
    rw [← integral_div]
    exact setIntegral_congr_fun hS he
  unfold gibbsCost
  rw [hnum, hden, div_div_div_cancel_right₀ hb]
  rfl

/-- A decision rate for the actual IID posterior of a finite observation
model. The parameter and prior may be continuous and the data law need not
belong to the model. RFV supplies the required stochastic control. -/
theorem samplePosteriorCost_rate {l m l' m' : ℝ}
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (h : HasLLCExponentsOn μ S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hf : μ S ≠ ⊤) (hf' : weightedPrior μ g S ≠ ⊤) :
    HasRateInProbability P (samplePosteriorCost μ S g M Xs)
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) := by
  have hk := measurable_excessLoss_finite Q w₀ hM
  obtain ⟨_, _, hn⟩ := rfv_loss_bounds hrfv
  have hr (x : X) : Measurable (logDensityRatio (fun v => (M v).prob) w₀ x) :=
    Real.measurable_log.comp (measurable_const.div (hM x))
  have hl (n : ℕ) (ω : Ω) :
      Measurable (empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n ω) :=
    (Finset.measurable_fun_sum _ fun i _ => hr (Xs i ω)).div_const _
  have he := empiricalCost_rate h h' hS hg hg₀ hk (fun w hw => (hn w hw).1) hf hf' hl
    (relativeFluctuations_finite hiid hrfv)
  have hx : ∀ᵐ ω ∂P, ∀ i, Q (Xs i ω) ≠ 0 := by
    exact ae_all_iff.mpr fun i =>
      (hiid.measurePreserving i).quasiMeasurePreserving.ae (ae_support Q)
  intro ε hε
  obtain ⟨a, ha, b, hb, hab⟩ := he ε hε
  refine ⟨a, ha, b, hb, ?_⟩
  filter_upwards [hab, eventually_gt_atTop (0 : ℕ)] with n hh hn'
  refine le_trans (measure_mono_ae ?_) hh
  filter_upwards [hx] with ω hω
  simp only [samplePosteriorCost_eq_gibbsCost hS h₀ hsupp hn' hω]
  exact fun hbad => hbad

end Rati.SLT
