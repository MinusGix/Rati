/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryOdds

/-!
# Model selection and model averaging prescribe opposite decisions

Suppose ρ is the latent model's prior odds against the direct one.
If ρ log B tends to zero and ρ B tends to infinity, the learner puts
probability tending to one on the direct model. With high probability
the selected model recommends deploying and the averaged model chooses
safety, at the very same price ρ/4.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory BinaryEvidence Rati.Learning
open ProductModel (price share)
open scoped Topology

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {b p q : ℝ} {ρ : ℕ → ℝ}

private def discrepancy (ν : Measure ℝ) (b ρ : ℝ) (n : ℕ) (a : Row n) :=
  let u := price ρ (logInfo b n)
  u⁻¹ * (fullDirect ν n a + |averaged ν ρ n a - u|) +
    |modelProb ν ρ n a - share ρ (logInfo b n)|

private theorem selected {x y z T r ε : ℝ} (hT : 1 ≤ T) (hr : 0 < r) (ht : r * T ≤ 1)
    (hp : 1 - ε / 2 ≤ share r T) (hx : 0 ≤ x)
    (h : (price r T)⁻¹ * (x + |y - price r T|) + |z - share r T| < min (1 / 4) (ε / 2)) :
    1 - ε < z ∧ x < r / 4 ∧ r / 4 < y := by
  have h₀ := zero_lt_one.trans_le hT
  have hu : 0 < price r T := by unfold price; positivity
  have hl := (lt_min_iff.mp h).1
  have hh := (lt_min_iff.mp h).2
  have hc : x + |y - price r T| < price r T * (1/4) := by
    rw [← inv_mul_lt_iff₀ hu]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans_lt hl
  have h₁ : 2 * price r T ≤ r := by
    rw [price, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [(by positivity : 0 ≤ r ^ 2 * T)]
  have h₂ : r ≤ 3 * price r T := by
    rw [price, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ht hr.le]
  have hn : 0 ≤ (price r T)⁻¹ * (x + |y - price r T|) := by positivity
  exact ⟨by linarith only [hh, hn, hp, neg_le_abs (z - share r T)],
    by linarith only [hc, h₁, hu, abs_nonneg (y - price r T)],
    by linarith only [hx, hc, h₂, neg_le_abs (y - price r T)]⟩

theorem price_limit (hb : b ≤ 1 / 2) (hρ : ∀ᶠ n in atTop, 0 < ρ n) :
    Tendsto (fun n => price (ρ n) (logInfo b n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (logInfo_atTop hb).inv_tendsto_atTop ?_ ?_
  · filter_upwards [hρ, (logInfo_atTop hb).eventually (eventually_ge_atTop 1)] with n hr ht
    exact (ProductModel.price_mem hr.le ht).1
  filter_upwards [hρ, (logInfo_atTop hb).eventually (eventually_gt_atTop 0)] with n hr ht
  change price _ _ ≤ (logInfo b n)⁻¹
  rw [price, ← one_div, div_le_div_iff₀ (by positivity) ht, one_mul]
  linarith

theorem share_limit (hs : Tendsto (fun n => ρ n * logInfo b n) atTop (𝓝 0)) :
    Tendsto (fun n => share (ρ n) (logInfo b n)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div (hs.const_add 2) (by norm_num)
  simpa only [add_zero, div_self (by norm_num : (2 : ℝ) ≠ 0), share] using! h

variable (hν : HasLLCExponentsOn ν univ (UnknownSpeed.speedGap b) p q)
  (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)
  (hρ : ∀ᶠ n in atTop, 0 < ρ n)
  (hs : Tendsto (fun n => ρ n * logInfo b n) atTop (𝓝 0))
  (hl : Tendsto (fun n => endpointStrength b n * ρ n) atTop atTop)

include hν hb ha hρ hs hl

private theorem discrepancy_zero :
    Tendsto (fun n => (reference n).expect (discrepancy ν b (ρ n) n)) atTop (𝓝 0) := by
  obtain ⟨C, hC, ht⟩ := uniform_mixture_error hν hb ha
  have hlim := ((((hs.const_add 2).div_atTop hl).const_mul (2*C)).add
    ((tendsto_const_nhds (x := C)).div_atTop (logInfo_atTop hb))).add
      ((price_limit hb hρ).const_mul C)
  simp only [mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hρ, (logInfo_atTop hb).eventually (eventually_ge_atTop 1)] with n hr he
    rw [← (reference n).expect_const 0]
    refine (reference n).expect_mono fun a => ?_
    have h₁ := (normal_costs (support_speeds hb ha) a).2.1.1
    have h₂ := (ProductModel.price_mem hr.le he).1
    unfold discrepancy
    dsimp only
    positivity
  filter_upwards [ht, hρ, (logInfo_atTop hb).eventually (eventually_gt_atTop 0),
    (endpoint_atTop hb).eventually (eventually_gt_atTop 0)] with n hn hr he hB
  obtain ⟨h₁, h₂, h₃⟩ := hn _ hr.le
  unfold discrepancy
  simp only [ProbDist.expect_add, ProbDist.expect_const_mul]
  have hu : 0 < price (ρ n) (logInfo b n) := by unfold price; positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₃)
    (inv_pos.mpr hu).le) h₂).trans_eq ?_
  unfold price
  field_simp
  ring

/-- For ε below 1/2, the first event selects the direct model by a
strict majority. Both decisions compare the same reward loss with ρ/4. -/
theorem selection_reversal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P.real {ω | ¬ (
      1 - ε < modelProb ν (ρ n) n (history X n ω) ∧
      fullDirect ν n (history X n ω) < ρ n / 4 ∧
      ρ n / 4 < averaged ν (ρ n) n (history X n ω))}) atTop (𝓝 0) := by
  let δ := min (1/4) (ε/2)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hu := (discrepancy_zero hν hb ha hρ hs hl).div_const δ
  rw [zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hρ, (logInfo_atTop hb).eventually (eventually_ge_atTop 1),
    hs.eventually (gt_mem_nhds zero_lt_one),
    (share_limit hs).eventually (lt_mem_nhds (by linarith : 1 - ε/2 < 1))]
      with n hr he ht hp
  let Y := discrepancy ν b (ρ n) n
  have hn (a : Row n) : 0 ≤ Y a := by
    have h₁ := (normal_costs (support_speeds hb ha) a).2.1.1
    have h₂ := (ProductModel.price_mem hr.le he).1
    unfold Y discrepancy
    dsimp only
    positivity
  have hm : MeasurePreserving (history X n) P (reference n).toPMF.toMeasure :=
    (fair_prefix hiid n).joint_law
  have hi : Integrable (Y ∘ history X n) P :=
    hm.integrable_comp_of_integrable (g := Y) Integrable.of_finite
  have hi' : (∫ ω, Y (history X n ω) ∂P) = (reference n).expect Y := by
    rw [← integral_map hm.measurable.aemeasurable
      (measurable_of_finite Y).aestronglyMeasurable, hm.map_eq, ProbDist.integral_toPMF]
  refine (measureReal_mono (s₂ := {ω | δ ≤ Y (history X n ω)}) ?_).trans ?_
  · intro ω hw
    exact le_of_not_gt fun h => hw (selected he hr ht.le hp.le
      (normal_costs (support_speeds hb ha) _).2.1.1 h)
  rw [le_div_iff₀ hd, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => hn _) hi δ).trans_eq hi'

/-- A concrete vanishing prior. At the critical endpoint take
ρ = 1/√Hₙ, where Hₙ is the harmonic number. -/
def smallOdds (b : ℝ) (n : ℕ) := (Real.sqrt (endpointStrength b n))⁻¹

omit hρ hs hl in
theorem small_odds_reversal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool} (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P.real {ω | ¬ (
      1 - ε < modelProb ν (smallOdds b n) n (history X n ω) ∧
      fullDirect ν n (history X n ω) < smallOdds b n / 4 ∧
      smallOdds b n / 4 < averaged ν (smallOdds b n) n (history X n ω))}) atTop (𝓝 0) := by
  have hp := (endpoint_atTop hb).eventually (eventually_gt_atTop 0)
  refine selection_reversal hν hb ha ?_ ?_ ?_ hiid hε
  · filter_upwards [hp] with n hn using inv_pos.mpr (Real.sqrt_pos_of_pos hn)
  · have ht := (isLittleO_log_rpow_atTop
      (show (0 : ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp (endpoint_atTop hb)
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, smallOdds, logInfo,
      Real.sqrt_eq_rpow, div_eq_inv_mul]
  · refine (Real.tendsto_sqrt_atTop.comp (endpoint_atTop hb)).congr' ?_
    filter_upwards [hp] with n hn
    rw [Function.comp_apply, smallOdds, ← div_eq_mul_inv, eq_div_iff (Real.sqrt_pos_of_pos hn).ne',
      ← sq, Real.sq_sqrt hn.le]

end Rati.SLT.DiscountProbe.Ages
