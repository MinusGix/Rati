/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeExpectation
import RatiSLTExamples.CalibrationPowers

/-!
# A miscalibrated demonstrator model changes the limiting decision

Both the actual and assumed discounts can approach the task discount.
The exponent in the learner's likelihood then controls which of five
limits it gets. The two costs are evaluated on exactly the same record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

open BinaryRegression Filter ProbeRates MeasureTheory Asymptotics
open scoped Topology ENNReal

/-- Convergence in mean absolute deviation, under the actual action law. -/
def CostLimits (α β x c c' : ℝ) : Prop :=
  Tendsto (fun n => deviation (actual α x n) (direct (assumed β n)) c) atTop (𝓝 0) ∧
  Tendsto (fun n => deviation (actual α x n) (latent (assumed β n)) c') atTop (𝓝 0)

def directTilt (z : ℝ) := tilt volume box (fun w => w 0 ^ 2) (fun w => w 0) z

def latentTilt (z : ℝ) := tilt volume box (fun w => w 0 ^ 2) (fun w => w 0 * w 1) z

variable {α β x z : ℝ}

/-- The assumed mismatch decays too slowly. -/
theorem slow (hb : 0 ≤ β) (hb' : β < 1 / 2) (h : β < α) (x : ℝ) :
    CostLimits α β x 0 0 := by
  simpa only [CostLimits, ProductDecision.cost_zero, zero_pow (by decide : 2 ≠ 0)] using
    decision_limits (by norm_num : |(0 : ℝ)| ≤ 1) (batch_bounded hb) (projected_zero hb hb' h x)

/-- Correct calibration. The two learners differ even in this case. -/
theorem matched (ha : 0 ≤ α) (ha' : α < 1 / 2) (hx : |x| ≤ 1) :
    CostLimits α α x (x ^ 2) (ProductDecision.cost x) :=
  decision_limits hx (batch_bounded ha) (projected_matched ha ha' hx)

/-- The assumed mismatch decays too quickly, but the drift still diverges.
This can force certainty even for vanishing assumed information. -/
theorem fast (ha : 0 < α) (hx : x ≠ 0) (h : α < β) (h' : α + β < 1) :
    CostLimits α β x 1 1 := by
  have he : ProductDecision.cost (endpoint x) = 1 := by
    unfold endpoint
    split <;> simp [ProductDecision.cost_neg]
  simpa only [CostLimits, endpoint_sq, he] using
    decision_limits (abs_endpoint x).le (batch_bounded (ha.trans h).le)
      (projected_saturation ha hx h h')

private theorem weak (hb : 1 / 2 < β)
    (hm : Tendsto (fun n => drift (actual α x n) (assumed β n)) atTop (𝓝 z)) :
    CostLimits α β x (directTilt z) (latentTilt z) := by
  have hμ : volume box ≠ ⊤ := by simp [box_volume]
  have hp : 0 < volume box := by simp [box_volume]
  have hd := batch_bounded (by linarith : 0 ≤ β)
  constructor
  · exact tilt_limit box_measurable hμ hp (by fun_prop) square_mem_unit (by fun_prop)
      (fun _ hw => abs_coord_le hw 0) hd (batch_strength_vanishes hb) hm
  · exact tilt_limit box_measurable hμ hp (by fun_prop) square_mem_unit (by fun_prop)
      (fun _ hw => abs_prod_le hw) hd (batch_strength_vanishes hb) hm

/-- The drift has a nonzero finite limit when x is nonzero. -/
theorem critical (ha : 0 < α) (ha' : α < 1 / 2) (h : α + β = 1) (x : ℝ) :
    CostLimits α β x (directTilt x) (latentTilt x) :=
  weak (by linarith) (projected_critical ha h x)

/-- Beyond the second threshold, even the accumulated drift disappears. -/
theorem prior (ha : 0 < α) (ha' : α < 1 / 2) (h : 1 < α + β) (x : ℝ) :
    CostLimits α β x (1 / 3) (1 / 3) := by
  simpa only [directTilt, latentTilt, tilt_zero, square_prior_mean] using
    weak (by linarith : 1 / 2 < β) (projected_small ha h x)

theorem saturation_order (ha : 0 < α) (hx : x ≠ 0) (h : α < β) (h' : α + β < 1) :
    (fun n => rate (assumed β n) (actual α x n) (endpoint x)) =Θ[atTop]
      (fun n => (crossPower α β n ^ 2)⁻¹) := by
  symm
  refine isTheta_of_div_tendsto_nhds_ne_zero (c := (x ^ 2)⁻¹) ?_ (by positivity)
  simp only [div_inv_eq_mul]
  exact projected_saturation_rate ha hx h h'

theorem saturation_mean (ha : 0 < α) (hx : x ≠ 0) (h : α < β) (h' : α + β < 1) :
    (fun n => meanLoss (assumed β n) (actual α x n) (endpoint x)) =Θ[atTop]
      (fun n => (crossPower α β n ^ 2)⁻¹) :=
  (mean_order _ (fun _ => endpoint x) (batch_bounded (ha.trans h).le)).trans
    (saturation_order ha hx h h')

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ∀ n, Fin n → Ω → Bool} {c c' : ℝ}

theorem CostLimits.in_probability (hl : CostLimits α β x c c')
    (hX : ∀ n, IsProbeSample P (assumed α n) x (X n)) :
    TendstoInMeasure P (fun n ω => direct (assumed β n) (fun i => X n i ω)) atTop (fun _ => c) ∧
    TendstoInMeasure P (fun n ω => latent (assumed β n) (fun i => X n i ω)) atTop (fun _ => c') :=
  ⟨probability_of_deviation (fun n => (hX n).joint_law) hl.1,
    probability_of_deviation (fun n => (hX n).joint_law) hl.2⟩

theorem recovery_in_probability_iff (ha : 0 < α) (ha' : α < 1 / 2) (hb : 0 ≤ β)
    (hx : x ≠ 0) (hi : |x| < 1) (hX : ∀ n, IsProbeSample P (assumed α n) x (X n)) :
    TendstoInMeasure P (fun n ω => loss (assumed β n) (fun i => X n i ω) x)
      atTop (fun _ => 0) ↔ β = α :=
  (mean_iff_probability (actual α x) (fun _ => x) (batch_bounded hb)
    (fun n => (hX n).joint_law)).symm.trans (recover_iff ha ha' hb hx hi)

theorem saturation_probability (ha : 0 < α) (hx : x ≠ 0) (h : α < β) (h' : α + β < 1)
    (hX : ∀ n, IsProbeSample P (assumed α n) x (X n)) :
    HasRateInProbability P (fun n ω => loss (assumed β n) (fun i => X n i ω) (endpoint x))
      (fun n => (crossPower α β n ^ 2)⁻¹) :=
  (loss_rate (actual α x) (fun _ => endpoint x) (batch_bounded (ha.trans h).le)
    (fun n => (hX n).joint_law)).of_isTheta (saturation_order ha hx h h')
      (Eventually.of_forall fun _ => (rate_pos _ _ _).le)
      (Eventually.of_forall fun _ => by positivity)

/-- On every nonzero interior signal one can choose a safe alternative
in advance for which the two learners eventually disagree with high probability. -/
theorem disagreement (ha : 0 ≤ α) (ha' : α < 1 / 2) (hx : x ≠ 0) (hi : |x| < 1)
    (hX : ∀ n, IsProbeSample P (assumed α n) x (X n)) :
    ∃ c, x ^ 2 < c ∧ c < ProductDecision.cost x ∧
      Tendsto (fun n => P.real {ω | ¬ (direct (assumed α n) (fun i => X n i ω) < c ∧
        c < latent (assumed α n) (fun i => X n i ω))}) atTop (𝓝 0) := by
  obtain ⟨c, h, h'⟩ := exists_between (ProductDecision.cost_strict hx hi).1
  exact ⟨c, h, h', separated_actions (V := actual α x) (fun n => (hX n).joint_law)
    hi.le (batch_bounded ha) (projected_matched ha ha' hi.le) h h'⟩

end Rati.SLT.DiscountProbe.Calibration
