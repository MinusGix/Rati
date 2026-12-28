/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionPowers
import RatiSLTExamples.PairedSchedules

/-!
# Rare records under vanishing discount mismatch

Within each pair the common loading is n^(-α)/2 and the adjustment
switches sign with magnitude n^(-β)/2. The two sources of mismatch
are both vanishing when α, β are positive. A gap appears precisely
when 0 ≤ α < β < 1/2.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Filter Asymptotics SingularLearningTheory MeasureTheory ShiftedQuadratic
open scoped Topology

variable {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)

def freshPair (n : ℕ) := paired true (batch_bounded ha n) (batch_bounded hb n)

theorem freshPair_vanishes (hα : 0 < α) (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y : ℝ, |y| ≤ 1 → ∀ j, |(freshPair hα.le hβ.le n).mismatch y j| ≤ ε := by
  have ht {p : ℝ} (hp : 0 < p) : Tendsto (decay p) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  have h := ((ht hα).abs.add (ht hβ).abs).div_const 2
  simp only [abs_zero, add_zero, zero_div] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn y hy j
  exact (paired_mismatch true _ _ hy j).trans hn.le

theorem freshPair_slope (n : ℕ) : (freshPair ha hb n).slope = 0 := by
  rw [freshPair, slope, reversed_cross, zero_div]

theorem freshPair_zeroScale (n : ℕ) :
    (freshPair ha hb n).zeroScale = 2 + strength (batch (decay β) n) / 2 := by
  rw [zeroScale_feasible _ (by rw [freshPair_slope]; norm_num), freshPair, reversed_scale]

theorem freshPair_biasScale (n : ℕ) :
    (freshPair ha hb n).biasScale = 2 + strength (batch (decay α) n) / 2 := by
  rw [freshPair, biasScale, (paired_strengths true _ _).1]

private theorem half_power {p : ℝ} (hp : p < 1 / 2) :
    (fun n => 2 + strength (batch (decay p) n) / 2) ~[atTop]
      (fun n => 1 / 2 * (n : ℝ) ^ (1 - 2 * p)) := by
  let f (n : ℕ) := 1 / 2 * (n : ℝ) ^ (1 - 2 * p)
  have ht : Tendsto f atTop atTop :=
    ((tendsto_rpow_atTop (show 0 < 1 - 2 * p by linarith)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hn : Tendsto (norm ∘ f) atTop atTop :=
    tendsto_atTop_mono (fun n => Real.le_norm_self (f n)) ht
  refine (IsEquivalent.refl.const_add_of_norm_tendsto_atTop (c := 2) hn).congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with n hn'
  rw [strength_batch_decay _ hn']
  unfold f
  ring

theorem freshPair_base (hβ : β < 1 / 2) :
    (fun n => (freshPair ha hb n).zeroScale) ~[atTop]
      (fun n => 1 / 2 * (n : ℝ) ^ (1 - 2 * β)) := by
  simp_rw [freshPair_zeroScale]
  exact half_power hβ

theorem freshPair_ratio (h : α < β) (hβ : β < 1 / 2) :
    (fun n => (freshPair ha hb n).biasScale / (freshPair ha hb n).zeroScale) ~[atTop]
      (fun n => 1 * (n : ℝ) ^ (2 * (β - α))) := by
  have h₁ := half_power (h.trans hβ)
  simp_rw [freshPair_biasScale]
  refine (h₁.div (freshPair_base ha hb hβ)).congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0), one_mul,
    ← Real.rpow_sub (by positivity)]
  congr 1
  ring

theorem freshPair_gap_iff : Gap (freshPair ha hb) ↔ α < β ∧ β < 1 / 2 := by
  constructor
  · rintro ⟨ht, hs⟩
    constructor
    · by_contra! h
      obtain ⟨n, hn, hx⟩ := ((eventually_ge_atTop (1 : ℕ)).and
        (ht.eventually (eventually_gt_atTop 1))).exists
      rw [one_lt_div (freshPair ha hb n).zeroScale_pos, freshPair_zeroScale, freshPair_biasScale,
        strength_batch_decay _ hn, strength_batch_decay _ hn] at hx
      exact hx.not_ge (add_le_add_right (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n)
          (by linarith only [h])) (by norm_num)) _)
    · by_contra! h
      obtain ⟨n, hn, hx⟩ := ((eventually_ge_atTop (1 : ℕ)).and
        (hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
      have hp := (freshPair ha hb n).zeroScale_pos
      rw [boundaryShare, div_lt_iff₀ hp, freshPair_zeroScale, strength_batch_decay _ hn,
        freshPair_slope] at hx
      norm_num [excess] at hx
      linarith only [hx, Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast hn : (1 : ℝ) ≤ n) (by linarith only [h] : 1 - 2 * β ≤ 0)]
  · rintro ⟨h, hβ⟩
    exact power_gap (freshPair ha hb) (by norm_num) (by linarith) zero_lt_one
      (by linarith) (freshPair_base ha hb hβ) (freshPair_ratio ha hb h hβ)
      (Eventually.of_forall fun n => by rw [freshPair_slope]; norm_num)

theorem freshPair_mean_gap_iff :
    Tendsto (fun n => (freshPair ha hb n).expectedCost / (freshPair ha hb n).zeroRate)
      atTop atTop ↔ α < β ∧ β < 1 / 2 :=
  (mean_gap_iff _).trans (freshPair_gap_iff ha hb)

/-- Prior-averaged error only sees the adjustment strength. -/
theorem freshPair_prior_error (hβ : β < 1 / 2) :
    (fun n => (freshPair ha hb n).posteriorError) =Θ[atTop]
      (fun n => ((n : ℝ) ^ (1 - 2 * β))⁻¹) := by
  have hd := (isTheta_const_mul_right (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp
    (freshPair_base ha hb hβ).isTheta
  have hz (n) : (freshPair ha hb n).zeroScale = (freshPair ha hb n).rewardScale :=
    (freshPair ha hb n).zeroScale_feasible (by rw [freshPair_slope]; norm_num)
  simp_rw [hz] at hd
  refine IsTheta.trans ?_ hd.inv
  have hp (n) : 0 < (freshPair ha hb n).posteriorError := by
    have := (freshPair ha hb n).rewardScale_pos
    exact lt_of_lt_of_le (by positivity) (freshPair ha hb n).posteriorError_bounds.1
  constructor
  · refine isBigO_iff.mpr ⟨64 + 4 / curvature ^ 2, Eventually.of_forall fun n => ?_⟩
    have h := (freshPair ha hb n).rewardScale_pos
    rw [Real.norm_eq_abs, abs_of_pos (hp n), Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
      ← div_eq_mul_inv]
    exact (freshPair ha hb n).posteriorError_bounds.2
  · refine isBigO_iff.mpr ⟨2048, Eventually.of_forall fun n => ?_⟩
    have h := (freshPair ha hb n).rewardScale_pos
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), Real.norm_eq_abs, abs_of_pos (hp n)]
    have he := (freshPair ha hb n).posteriorError_bounds.1
    rw [one_div, mul_inv] at he
    exact (inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2048)).mp he

/-- At zero, averaging over records produces one extra iterated log. -/
theorem freshPair_mean (h : α < β) (hβ : β < 1 / 2) :
    (fun n => (freshPair ha hb n).expectedCost) =Θ[atTop]
      fun n => Real.log (Real.log n) / ((n : ℝ) ^ (1 - 2 * β) * Real.log n) :=
  (power_orders (freshPair ha hb) (by norm_num) (by linarith) zero_lt_one
    (by linarith) (freshPair_base ha hb hβ) (freshPair_ratio ha hb h hβ)
    (Eventually.of_forall fun n => by rw [freshPair_slope]; norm_num)).2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xs : ℕ → Ω → Bool}

def freshPairCost (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  (freshPair ha hb n).cost fun i => Xs (pairIndex i) ω

theorem freshPair_typical (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (h : α < β) (hβ : β < 1 / 2) :
    HasRateInProbability P (freshPairCost ha hb Xs)
      (fun n => ((n : ℝ) ^ (1 - 2 * β) * Real.log n)⁻¹) :=
  power_cost_rate (freshPair ha hb) (paired_sample hiid)
    (by norm_num) (by linarith) zero_lt_one (by linarith) (freshPair_base ha hb hβ)
    (freshPair_ratio ha hb h hβ) (Eventually.of_forall fun n => by rw [freshPair_slope]; norm_num)

theorem freshPair_relative_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) :
    TendstoInMeasure P (fun n ω => freshPairCost ha hb Xs n ω / (freshPair ha hb n).expectedCost)
      atTop (fun _ => 0) ↔ α < β ∧ β < 1 / 2 :=
  (cost_div_expectedCost_iff _ (paired_sample hiid)).trans (freshPair_gap_iff ha hb)

theorem freshPair_rare_records (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (h : α < β) (hβ : β < 1 / 2) :
    let Q := freshPair ha hb
    let X := freshPairCost ha hb Xs
    let E := fun n => {ω | Real.sqrt ((Q n).zeroRate * (Q n).expectedCost) ≤ X n ω}
    Tendsto (fun n => P.real (E n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (∫ ω in E n, X n ω ∂P) / (Q n).expectedCost) atTop (𝓝 1) :=
  rare_records (freshPair ha hb) (paired_sample hiid) ((freshPair_gap_iff ha hb).mpr ⟨h, hβ⟩)

end Rati.SLT.DiscountProbe.Intervention
