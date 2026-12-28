/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionScale
import RatiSLT.InterventionBayes
import RatiSLT.ProbeExpectation

/-!
# Singular posterior at zero reward with two probe schedules

Each finite row has its own known adjustment and loading. At zero reward
all choices are fair. The score can fluctuate in two directions, possibly
correlated. The likelihood comparison and the two-scale Laplace theorem
give a sharp rate in probability. No stabilization of the schedules,
their correlation or the limiting geometry is assumed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Rati.Learning BinaryRegression ShiftedQuadratic MeasureTheory Set Filter
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Intervention ι)

/-- Conditional squared reward cost with the raw probability of the record. -/
def cost (a : ι → Bool) :=
  posteriorMean volume square (fun z => z.1 ^ 2) (fun z => D.experiment z a)

theorem cost_mem (a : ι → Bool) : D.cost a ∈ Icc (0 : ℝ) 1 := by
  have h := D.moments a
  have hn := integral_nonneg (μ := volume.restrict square) h.nonneg
  have hi := integral_nonneg (μ := volume.restrict square) (fun z =>
    mul_nonneg (sq_nonneg z.1) (h.nonneg z))
  refine ⟨div_nonneg hi hn, ?_⟩
  by_cases hz : (∫ z in square, D.experiment z a) = 0
  · simp [cost, posteriorMean, hz]
  exact (div_le_one (hn.lt_of_ne (Ne.symm hz))).mpr
    (setIntegral_mono_on h.second h.mass compact_square.measurableSet fun z hz =>
      mul_le_of_le_one_left (h.nonneg z)
        (by simpa using pow_le_pow_left₀ (abs_nonneg _) (square_mem.mp hz).1 2))

omit [DecidableEq ι] in
theorem noise_nonneg (a : ι → Bool) : 0 ≤ D.diagonal.noise 0 a :=
  Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (D.diagonal.pos j).le

theorem noise_mean : (law 0).expect (D.diagonal.noise 0) ≤ 2 := by
  simpa using D.diagonal.noise_mean_le 0

omit [DecidableEq ι] in
private theorem gap_at_zero {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    D.diagonal.gap (D.coeff x y) ≤ 4 := by
  have he := D.gap_coeff x y 0 0
  have hz : D.coeff 0 0 = 0 := by ext j; fin_cases j <;> simp [coeff]
  rw [hz, sub_zero, sub_zero, zero_mul, sub_zero] at he
  have hp : |x * y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx
  rw [he]
  linarith only [show x ^ 2 ≤ 1 by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2,
    show (x * y) ^ 2 ≤ 1 by simpa using pow_le_pow_left₀ (abs_nonneg _) hp 2]

theorem likelihood_bounds {a : ι → Bool} {M : ℝ} (hm : D.diagonal.noise 0 a ≤ M) :
    Bounds D.rewardScale D.biasScale D.slope (curvature / 2) ((1 + curvature) / 2)
      (4 * curvature + M / (2 * curvature))
      (fun z => (law 0 a)⁻¹ * D.experiment z a) := by
  intro x y hx hy
  have hz : predict D.columns 0 = 0 := by ext; simp [predict]
  have he := D.diagonal.log_ratio_bounds (z := 0) (w := D.coeff x y)
    (by simp [hz]) (by rw [predict_coeff]; exact D.logits_bound hx hy) a
  dsimp only at he
  rw [hz, predict_coeff, sub_zero, D.distanceSq_coeff] at he
  have hk := curvature_pos
  have hd := add_le_add (mul_le_mul_of_nonneg_left (D.gap_at_zero hx hy) hk.le)
    (div_le_div_of_nonneg_right hm (show 0 ≤ 2 * curvature by positivity))
  have hpos := law_pos (D.logits x y) a
  have hpos' := law_pos (0 : ι → ℝ) a
  change _ ≤ (law 0 a)⁻¹ * law (D.logits x y) a ∧ (law 0 a)⁻¹ * law (D.logits x y) a ≤ _
  rw [← div_eq_inv_mul, ← Real.log_le_log_iff (Real.exp_pos _) (div_pos hpos hpos'),
    ← Real.log_le_log_iff (div_pos hpos hpos') (Real.exp_pos _), Real.log_div hpos.ne' hpos'.ne',
    Real.log_exp, Real.log_exp]
  unfold quad
  constructor <;> linarith only [he.1, he.2, hd]

/-- One pair of constants works across all finite experiments on a
bounded score event. -/
theorem cost_bounds (M : ℝ) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (D : Intervention ι) (x : ι → Bool), D.diagonal.noise 0 x ≤ M →
      a * D.zeroRate ≤ D.cost x ∧ D.cost x ≤ b * D.zeroRate := by
  have hk := curvature_pos
  obtain ⟨a, ha, b, hb, he⟩ := posterior_bounds (half_pos hk)
    (show 0 < (1 + curvature) / 2 by positivity) (4 * curvature + M / (2 * curvature))
  refine ⟨a, ha, b, hb, fun D x hx => ?_⟩
  have h := he _ D.rewardScale_ge _ D.biasScale_pos.le _
    (fun z => (law 0 x)⁻¹ * D.experiment z x)
    (continuous_const.mul (D.continuous_experiment x)) (D.likelihood_bounds hx)
  rw [posteriorMean_scale (inv_ne_zero (law_pos _ _).ne')] at h
  exact h

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, I n → Ω → Bool}

/-- The two columns see the same actions. Bounding the mean of their
joint normalized score avoids assuming independence between columns. -/
theorem cost_rate (Q : ∀ n, Intervention (I n))
    (h : ∀ n, IsProbeSample P 0 0 (X n)) :
    HasRateInProbability P (fun n ω => (Q n).cost (fun i => X n i ω))
      (fun n => (Q n).zeroRate) := by
  intro ε hε
  let M := 2 / ε
  have hp : 0 < M := by unfold M; positivity
  obtain ⟨a, ha, b, hb, he⟩ := cost_bounds M
  refine ⟨a, ha, b, hb, Eventually.of_forall fun n => ?_⟩
  let f := (Q n).diagonal.noise 0
  let G (ω : Ω) := f (fun i => X n i ω)
  have hi : Integrable G P :=
    (h n).joint_law.integrable_comp_of_integrable (g := f) Integrable.of_finite
  have hl : (∫ ω, G ω ∂P) ≤ 2 := by
    have heq : probeChannel (0 : I n → ℝ) 0 = law 0 := by
      ext x; simp [probeChannel_apply, likelihood, law]
    unfold G
    rw [(h n).integral_joint f, heq]
    exact (Q n).noise_mean
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le]
  refine (measureReal_mono (s₂ := {ω | M ≤ G ω}) ?_).trans ?_
  · exact fun ω hω => le_of_not_ge (fun hx => hω (he _ _ hx))
  have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
    (fun ω => (Q n).noise_nonneg (fun i => X n i ω))) hi M
  apply (mul_le_mul_iff_right₀ hp).mp
  exact (hm.trans hl).trans_eq (div_mul_cancel₀ _ hε.ne').symm

theorem cost_consistent_iff (Q : ∀ n, Intervention (I n))
    (h : ∀ n, IsProbeSample P 0 0 (X n)) :
    TendstoInMeasure P (fun n ω => (Q n).cost (fun i => X n i ω)) atTop (fun _ => 0) ↔
      Tendsto (fun n => (Q n).totalStrength) atTop atTop :=
  ((cost_rate Q h).tendstoInMeasure_zero_iff
    (Eventually.of_forall fun n => (Q n).zeroRate_pos.le)).trans (zeroRate_tendsto_iff Q)

/-- Average over the action sample at zero reward. In contrast,
`posteriorError` also averages over the true parameters. -/
def expectedCost := (law 0).expect D.cost

theorem expectedCost_nonneg : 0 ≤ D.expectedCost :=
  Finset.sum_nonneg fun a _ => mul_nonneg ((law _).nonneg a) (D.cost_mem a).1

/-- The exceptional records in the rate theorem have small probability,
but a matching upper bound for the expectation would require more. -/
theorem expectedCost_bounds {M : ℝ} (hM : 0 < M) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (D : Intervention ι), a * D.zeroRate ≤ D.expectedCost ∧
        D.expectedCost ≤ b * D.zeroRate + 2 / M := by
  obtain ⟨a, ha, _, _, hlo⟩ := cost_bounds 4
  obtain ⟨_, _, b, hb, hup⟩ := cost_bounds M
  refine ⟨a / 2, by positivity, b, hb, fun D => ?_⟩
  have hn := D.zeroRate_pos
  constructor
  · have h (x) : a * D.zeroRate - D.diagonal.noise 0 x * (a * D.zeroRate / 4) ≤ D.cost x := by
      rcases le_total (D.diagonal.noise 0 x) 4 with hx | hx
      · exact (sub_le_self _ (mul_nonneg (D.noise_nonneg _) (by positivity))).trans
          (hlo D x hx).1
      · have he := mul_le_mul_of_nonneg_right hx (show 0 ≤ a * D.zeroRate / 4 by positivity)
        linarith only [he, (D.cost_mem x).1]
    have ht := (law 0).expect_mono h
    rw [ProbDist.expect_sub, ProbDist.expect_const, ProbDist.expect_mul_const] at ht
    refine le_trans ?_ ht
    linarith only [mul_le_mul_of_nonneg_right D.noise_mean
      (show 0 ≤ a * D.zeroRate / 4 by positivity)]
  · have h (x) : D.cost x ≤ b * D.zeroRate + D.diagonal.noise 0 x * M⁻¹ := by
      rcases le_total (D.diagonal.noise 0 x) M with hx | hx
      · exact (hup D x hx).2.trans
          (le_add_of_nonneg_right (mul_nonneg (D.noise_nonneg _) (by positivity)))
      · refine (D.cost_mem x).2.trans (le_add_of_nonneg_of_le (by positivity) ?_)
        rw [← div_eq_mul_inv, one_le_div hM]
        exact hx
    have ht := (law 0).expect_mono h
    rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_mul_const] at ht
    exact ht.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right D.noise_mean (inv_nonneg.mpr hM.le)) _)

theorem expectedCost_iff (Q : ∀ n, Intervention (I n)) :
    Tendsto (fun n => (Q n).expectedCost) atTop (𝓝 0) ↔
    Tendsto (fun n => (Q n).totalStrength) atTop atTop := by
  rw [← zeroRate_tendsto_iff Q]
  constructor
  · intro h
    obtain ⟨a, ha, _, _, he⟩ := expectedCost_bounds zero_lt_one
    have ht := h.div_const a
    rw [zero_div] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (Q n).zeroRate_pos.le) (fun n => (le_div_iff₀' ha).mpr (he (Q n)).1)
  · intro h
    refine tendsto_order.mpr ⟨fun _ hu => Eventually.of_forall fun n =>
      hu.trans_le (Q n).expectedCost_nonneg, fun ε hε => ?_⟩
    obtain ⟨_, _, b, _, he⟩ := expectedCost_bounds (by positivity : 0 < 4 / ε)
    have ht := h.const_mul b
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with n hn
    refine (he (Q n)).2.trans_lt ?_
    rw [show 2 / (4 / ε) = ε / 2 by field_simp; ring]
    linarith

end Rati.SLT.DiscountProbe.Intervention
