/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LineCrossing

/-! # A time-uniform bound on the iterated logarithm scale

Cover the information axis by geometric epochs and spend a
summable error budget on the epoch index. Taking the ratio and
summability exponent close to one gives every leading constant
strictly above two for the squared score.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {S T : ℕ → Ω → ℝ} {a b c r t v : ℝ}

namespace HasLineBound

def overhead (a : ℝ) := Real.log ((Real.log a)⁻¹ + (Real.log 2)⁻¹)

def series (r : ℝ) := ∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ r

theorem series_summable (hr : 1 < r) :
    Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ r) := by
  have hs := (Real.summable_one_div_nat_add_rpow 1 r).mpr hr
  have he (j : ℕ) : |(j : ℝ) + 1| = (j : ℝ) + 1 := abs_of_pos (by positivity)
  simpa only [he] using hs

theorem log_index (ha : 1 < a) (ht : 2 ≤ t) {j : ℕ} (hj : a ^ j ≤ t) :
    Real.log ((j : ℝ) + 1) ≤ overhead a + Real.log (Real.log t) := by
  have h₀ := Real.log_pos ha
  have h₁ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h₂ := Real.log_pos (lt_of_lt_of_le (by norm_num) ht)
  have hh := Real.log_le_log (pow_pos (zero_lt_one.trans ha) j) hj
  rw [Real.log_pow] at hh
  rw [overhead, ← Real.log_mul (by positivity) h₂.ne']
  apply Real.log_le_log (by positivity)
  rw [add_mul, inv_mul_eq_div, inv_mul_eq_div]
  exact add_le_add ((le_div_iff₀ h₀).mpr hh)
    ((one_le_div h₁).mpr (Real.log_le_log zero_lt_two ht))

theorem epoch_inclusion (ha : 1 < a) (hr : 1 < r) (hb : 0 ≤ b) (ht : 2 ≤ t)
    (he : t * (2 * a * (b + r * (overhead a + Real.log (Real.log t)))) ≤ v) :
    ∃ j : ℕ, t ≤ a ^ (j + 1) ∧
      2 * a ^ (j + 1) * (b + r * Real.log ((j : ℝ) + 1)) ≤ v := by
  obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near (le_trans (by norm_num) ht) ha
  have ha' := zero_lt_one.trans ha
  have hr' := zero_lt_one.trans hr
  have hj := log_index ha ht h₁
  have h₀ : 0 ≤ Real.log ((j : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine ⟨j, h₂.le, le_trans ?_ he⟩
  rw [pow_succ, show 2 * (a ^ j * a) = a ^ j * (2 * a) by ring, mul_assoc (a ^ j)]
  exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj hr'.le)) (by positivity)) (by positivity)
    (zero_le_two.trans ht)

theorem real_union_le {E : ℕ → Set Ω} {f : ℕ → ℝ} (hf : Summable f)
    (hne : ∀ j, 0 ≤ f j) (h : ∀ j, P.real (E j) ≤ f j) :
    P.real (⋃ j, E j) ≤ ∑' j, f j := by
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hne)
  rw [ENNReal.ofReal_tsum_of_nonneg hne hf]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => ?_)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (E j))]
  exact ENNReal.ofReal_le_ofReal (h j)

/-- A single risk bound valid simultaneously over all observation times. -/
theorem time_uniform (h : HasLineBound P S T) (ht : ∀ n ω, 2 ≤ T n ω)
    (ha : 1 < a) (hr : 1 < r) (hb : 0 ≤ b) :
    P.real {ω | ∃ n, T n ω * (2 * a * (b + r * (overhead a + Real.log (Real.log (T n ω))))) ≤
      S n ω ^ 2} ≤ 2 * Real.exp (-b) * series r := by
  let v := fun j : ℕ => b + r * Real.log ((j : ℝ) + 1)
  let E := fun j : ℕ => {ω | ∃ n, T n ω ≤ a ^ (j + 1) ∧ 2 * a ^ (j + 1) * v j ≤ S n ω ^ 2}
  have ha' := zero_lt_one.trans ha
  have hr' := zero_lt_one.trans hr
  refine le_trans (measureReal_mono (s₂ := ⋃ j, E j) ?_ (measure_ne_top _ _)) ?_
  · rintro ω ⟨n, he⟩
    obtain ⟨j, hj⟩ := epoch_inclusion ha hr hb (ht n ω) he
    exact mem_iUnion.mpr ⟨j, n, hj⟩
  rw [series, ← tsum_mul_left]
  apply real_union_le ((series_summable hr).mul_left _) (fun j => by positivity)
  intro j
  have hj := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j))
  have hv : 0 ≤ v j := add_nonneg hb (mul_nonneg hr'.le hj)
  refine le_trans (h.epoch (pow_pos ha' (j + 1)) hv) (le_of_eq ?_)
  rw [show -v j = -b + -(r * Real.log ((j : ℝ) + 1)) by unfold v; ring, Real.exp_add,
    Real.exp_neg (r * _), Real.rpow_def_of_pos (by positivity), one_div, mul_comm r, mul_assoc]

theorem uniform (h : HasLineBound P S T) (ht : ∀ n ω, 2 ≤ T n ω)
    (hc : 2 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ P.real {ω | ∃ n, T n ω * (C + c * Real.log (Real.log (T n ω))) ≤
      S n ω ^ 2} < δ := by
  obtain ⟨a, ha, ha'⟩ := exists_between (show 1 < c / 2 by linarith only [hc])
  have hp : 0 < 2 * a := by linarith only [ha]
  let r := c / (2 * a)
  have hr : 1 < r := (one_lt_div hp).mpr (by linarith only [ha'])
  have he : 2 * a * r = c := mul_div_cancel₀ _ hp.ne'
  have hl : Tendsto (fun b : ℝ => 2 * Real.exp (-b) * series r) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, Function.comp_apply] using
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2).mul_const (series r)
  obtain ⟨b, hb, hb'⟩ := ((eventually_ge_atTop 0).and (hl.eventually (gt_mem_nhds hδ))).exists
  refine ⟨max 0 (2 * a * b + c * overhead a), le_max_left _ _,
    lt_of_le_of_lt (le_trans (measureReal_mono ?_ (measure_ne_top _ _))
      (h.time_uniform ht ha hr hb)) hb'⟩
  rintro ω ⟨n, hn⟩
  refine ⟨n, le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_two.trans (ht n ω))) hn⟩
  rw [mul_add, ← mul_assoc, he, mul_add, ← add_assoc]
  exact add_le_add (le_max_right _ _) le_rfl

/-- An almost sure bound with a path-dependent additive constant. -/
theorem ae_bound (h : HasLineBound P S T) (ht : ∀ n ω, 2 ≤ T n ω) (hc : 2 < c) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n, S n ω ^ 2 ≤ T n ω * (C + c * Real.log (Real.log (T n ω))) := by
  rw [ae_iff, ← measureReal_eq_zero_iff (measure_ne_top _ _)]
  refine le_antisymm (le_of_not_gt fun hpos => ?_) measureReal_nonneg
  obtain ⟨C, hC, hδ⟩ := h.uniform ht hc hpos
  refine hδ.not_ge (measureReal_mono ?_ (measure_ne_top _ _))
  intro ω hω
  by_contra he
  exact hω ⟨C, hC, fun n => le_of_not_gt fun hn => he ⟨n, hn.le⟩⟩

/-- Every path with diverging clock outside one null set obeys the upper
law of the iterated logarithm. No deterministic clock rate is required. -/
theorem ae_lil_upper (h : HasLineBound P S T) (ht : ∀ n ω, 2 ≤ T n ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n => T n ω) atTop atTop → ∀ c : ℝ, 2 < c →
      ∀ᶠ n in atTop, S n ω ^ 2 ≤ c * T n ω * Real.log (Real.log (T n ω)) := by
  have hh : ∀ᵐ ω ∂P, ∀ r : {r : ℚ // 2 < (r : ℝ)}, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n, S n ω ^ 2 ≤ T n ω * (C + (r.val : ℝ) * Real.log (Real.log (T n ω))) :=
    ae_all_iff.mpr (fun r => h.ae_bound ht r.property)
  filter_upwards [hh] with ω hω hw c hc
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hc
  obtain ⟨C, _, hC⟩ := hω ⟨r, hr⟩
  have hl := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hw)
  filter_upwards [hl.eventually (eventually_ge_atTop (C / (c - r)))] with n hn
  have hb := (div_le_iff₀ (sub_pos.mpr hr')).mp hn
  refine (hC n).trans ?_
  change C ≤ Real.log (Real.log (T n ω)) * (c - (r : ℝ)) at hb
  rw [mul_comm c, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hb]) (zero_le_two.trans (ht n ω))

end HasLineBound
end Rati.Learning
