/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveLimit
import RatiSLT.NullEffect
import RatiSLT.LocalDecision

/-! # Data-dependent null odds and the exact finite-record optimum

With prior odds r, the direct model gets posterior weight S among
the null and direct models. A cap on r gives a floor on S. Both
extremes are attainable by an actual rule using the actions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
open Selection
variable {R : Ω → ℝ} {b ρ : ℝ}

def Allowed (b : ℝ) (R : Ω → ℝ) := Measurable R ∧ ∀ ω, R ω ∈ Icc (0 : ℝ) b

def inclusion (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (R : Ω → ℝ) (ω : Ω) :=
  slab (R ω) (likelihood (D n) (fun i => Y n i ω))

def selectedRisk (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (R : Ω → ℝ) := weightedMean P (riskSample D Y n) (inclusion D Y n R)

def thresholdNull (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (b : ℝ) (ω : Ω) :=
  if riskSample D Y n ω ≤ minimumRisk P D Y n (root (D n) * b) then 0 else b

omit [IsProbabilityMeasure P] in
theorem threshold_allowed (hx : IsProbeSample P (D n) 0 (Y n)) (hb : 0 ≤ b) :
    Allowed b (thresholdNull P D Y n b) := by
  refine ⟨measurable_const.ite (measurableSet_le (sampleModel hx).loss_meas measurable_const)
    measurable_const, fun ω => ?_⟩
  unfold thresholdNull
  split <;> simp [hb]

omit [MeasurableSpace Ω] in
theorem inclusion_eq (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (R : Ω → ℝ) (ω : Ω) :
    inclusion D Y n R ω = share (root (D n) * R ω) (evidenceSample D Y n ω) :=
  (share_eq_slab _ _ _).symm

omit [IsProbabilityMeasure P] in
theorem inclusion_meas (hx : IsProbeSample P (D n) 0 (Y n)) (hm : Measurable R) :
    Measurable (inclusion D Y n R) := by
  have he := (sampleModel hx).evidence_meas
  simp_rw [show inclusion D Y n R = _ from funext (inclusion_eq D Y n R)]
  exact he.div ((measurable_const.mul hm).add he)

theorem inclusion_mem (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ)
    (hr : Allowed b R) (ω : Ω) :
    inclusion D Y n R ω ∈ Icc (floorShare (evidenceSample D Y n) (root (D n) * b) ω) 1 := by
  have hp : 0 < evidenceSample D Y n ω := scaledEvidence_pos _ _
  have hh := (root_pos (D n)).le
  have hl := mul_nonneg hh (hr.2 ω).1
  have hu := mul_le_mul_of_nonneg_left (hr.2 ω).2 hh
  rw [inclusion_eq]
  exact ⟨(share_strict hp).antitoneOn hl (hl.trans hu) hu, (share_mem hl hp).2⟩

theorem minimumRisk_le (hx : IsProbeSample P (D n) 0 (Y n)) (hb : 0 ≤ b) (hr : Allowed b R) :
    minimumRisk P D Y n (root (D n) * b) ≤ selectedRisk P D Y n R :=
  ((sampleModel hx).problem (mul_nonneg (root_pos (D n)).le hb)).lower
    (inclusion_meas hx hr.1) (inclusion_mem _ _ _ hr)

private theorem threshold_inclusion (P : Measure Ω) (D : Design)
    (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) (b : ℝ) :
    inclusion D Y n (thresholdNull P D Y n b) =
      optimal P (floorShare (evidenceSample D Y n) (root (D n) * b)) (riskSample D Y n) := by
  funext ω
  have hp : 0 < evidenceSample D Y n ω := scaledEvidence_pos _ _
  rw [inclusion_eq, thresholdNull, optimal, cutoff]
  unfold minimumRisk lowerMean
  split
  · rw [mul_zero, share_zero hp]
  rfl

theorem threshold_eq (hx : IsProbeSample P (D n) 0 (Y n)) (hb : 0 ≤ b) :
    selectedRisk P D Y n (thresholdNull P D Y n b) = minimumRisk P D Y n (root (D n) * b) := by
  rw [selectedRisk, threshold_inclusion]
  exact ((sampleModel hx).problem (mul_nonneg (root_pos (D n)).le hb)).optimal_eq

theorem threshold_iff (hx : IsProbeSample P (D n) 0 (Y n)) (hb : 0 ≤ b) (hr : Allowed b R) :
    selectedRisk P D Y n R = minimumRisk P D Y n (root (D n) * b) ↔
      ∀ᵐ ω ∂P, riskSample D Y n ω ≠ minimumRisk P D Y n (root (D n) * b) →
        R ω = thresholdNull P D Y n b ω := by
  have h := (sampleModel hx).problem (mul_nonneg (root_pos (D n)).le hb)
  rw [selectedRisk, minimumRisk, lowerMean,
    h.optimal_iff (inclusion_meas hx hr.1) (inclusion_mem D Y n hr),
    ← threshold_inclusion]
  apply eventually_congr
  refine ae_of_all _ fun ω => imp_congr_right fun _ => ?_
  rw [inclusion_eq, inclusion_eq]
  have hp : 0 < evidenceSample D Y n ω := scaledEvidence_pos _ _
  have hv := (threshold_allowed hx hb).2 ω
  exact ⟨fun he => mul_left_cancel₀ (root_pos (D n)).ne' ((share_strict hp).injOn
      (mul_nonneg (root_pos (D n)).le (hr.2 ω).1) (mul_nonneg (root_pos (D n)).le hv.1) he),
    fun he => by rw [he]⟩

end Rati.SLT.DiscountProbe.Local
