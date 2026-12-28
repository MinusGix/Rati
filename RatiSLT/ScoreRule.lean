/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveOptimum
import Rati.Learning.SelectionError

/-! # Implementing the optimal rule with the score alone

At a fixed scaled cap, compare 1 + squared standardized score with
a single Gaussian threshold. No finite-sample posterior integral
is needed to set the weight.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
open Selection
variable {B S : ℕ → ℝ} {R : ℕ → Ω → ℝ} {a b ρ : ℝ}
open ScaleIdentity

theorem evidence_floor {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, |d i| ≤ 1)
    (w : ι → Bool) : (Real.exp (1 / 2))⁻¹ ≤ scaledEvidence d w := by
  have ht : 1 ≤ time d := by unfold time; linarith only [strength_nonneg d]
  have hr := root_pos d
  have hδ := inv_pos.mpr hr
  have hu : (root d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr ht)
  have hB : strength d * (root d)⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow, root_sq, ← div_eq_mul_inv, div_le_one (time_pos d)]
    exact le_add_of_nonneg_left zero_le_two
  have hs := (slice_near hd w hu hB (show (0 : ℝ) ∈ Icc 0 (root d)⁻¹ from
    ⟨le_rfl, hδ.le⟩)).trans (mul_le_mul_of_nonneg_left
      (slice_upper (continuous_likelihood _ _) (fun _ => (likelihood_pos _ _ _).le) hδ hu)
      (Real.exp_pos _).le)
  have he : slice (likelihood d w) 0 = 2 * likelihood d w 0 := by
    norm_num [slice, Real.volume_real_Icc, smul_eq_mul]
  rw [he, inv_inv] at hs
  have hp := likelihood_pos d w 0
  simp only [scaledEvidence, direct, Pi.one_apply, one_mul]
  field_simp
  linarith only [hs]

def scoreRule (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (a b : ℝ) (ω : Ω) :=
  if normalRisk (statistic D Y n ω) ≤ adaptiveScale a then 0 else b

omit [IsProbabilityMeasure P] in
private theorem score_meas (hx : IsProbeSample P (D n) 0 (Y n)) :
    Measurable (fun ω => normalRisk (statistic D Y n ω)) :=
  (measurable_of_finite fun z => normalRisk (tilt (D n) z)).comp hx.joint_law.measurable

omit [IsProbabilityMeasure P] in
theorem score_allowed (hx : IsProbeSample P (D n) 0 (Y n)) (a : ℝ) (hb : 0 ≤ b) :
    Allowed b (scoreRule D Y n a b) := by
  refine ⟨measurable_const.ite (measurableSet_le (score_meas hx) measurable_const)
    measurable_const, fun ω => ?_⟩
  unfold scoreRule
  split <;> simp [hb]

omit [MeasurableSpace Ω] in
theorem score_inclusion (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) (a b : ℝ) :
    inclusion D Y n (scoreRule D Y n a b) =
      fun ω => cutoff (adaptiveScale a) (floorShare (evidenceSample D Y n) (root (D n) * b) ω)
        (normalRisk (statistic D Y n ω)) := by
  funext ω
  have hp : 0 < evidenceSample D Y n ω := scaledEvidence_pos _ _
  rw [inclusion_eq, scoreRule, cutoff]
  split
  · rw [mul_zero, share_zero hp]
  rfl

theorem share_lower (hh : (Real.exp (1 / 2))⁻¹ ≤ r) (ha : 0 ≤ a) (hu : a ≤ b) :
    1 / (b * Real.exp (1 / 2) + 1) ≤ share a r := by
  have h := Real.exp_pos (1/2)
  have hr := (inv_pos.mpr h).trans_le hh
  have hb := ha.trans hu
  rw [share, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hu, mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ h).mp hh) hb]


theorem score_error (hx : IsProbeSample P (D n) 0 (Y n)) (hd : ∀ i, |D n i| ≤ 1)
    (a : ℝ) (hb : 0 ≤ b) (hu : root (D n) * b ≤ r) :
    (selectedRisk P D Y n (scoreRule D Y n a b) - minimumRisk P D Y n (root (D n) * b)) *
        (1 / (r * Real.exp (1 / 2) + 1)) ≤
      64 * errorCoeff * Real.sqrt 2 / time (D n) +
        |minimumRisk P D Y n (root (D n) * b) - adaptiveScale a| := by
  have hr := score_allowed hx a hb
  have hp := mul_nonneg (root_pos (D n)).le hb
  have h := (sampleModel hx).problem hp
  have hl : 1 / (r * Real.exp (1 / 2) + 1) ≤
      ∫ ω, floorShare (evidenceSample D Y n) (root (D n) * b) ω ∂P := by
    have he := integral_mono (integrable_const (μ := P) (1 / (r * Real.exp (1 / 2) + 1)))
      h.floor.weight (fun ω => share_lower (evidence_floor hd _) hp hu)
    rwa [integral_const, probReal_univ, one_smul] at he
  refine (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (minimumRisk_le hx hb hr))).trans ?_
  let f := fun w => |scaledRisk (D n) w - normalRisk (tilt (D n) w)|
  have hi : Integrable (fun ω => |riskSample D Y n ω - normalRisk (statistic D Y n ω)|) P :=
    hx.joint_law.integrable_comp_of_integrable (g := f) Integrable.of_finite
  have he := h.approximate (score_meas hx) hi (adaptiveScale a)
  rw [selectedRisk, score_inclusion]
  refine he.trans (add_le_add_left ?_ _)
  exact (hx.integral_joint f).trans_le ((le_div_iff₀ (time_pos (D n))).mpr
    (by rw [mul_comm]; exact mean_absolute hd))

end Rati.SLT.DiscountProbe.Local
