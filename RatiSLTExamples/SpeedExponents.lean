/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ZeroMixture

/-!
# Learning coefficients of the speed prior

For the clipped upper endpoint b ≤ 1/2 the loss is (b - α)₊.
Both moment integrals have the same logarithmic correction, determined
by the sublevel exponents at b. These corrections cancel exactly at
the level of two-sided rates, including for b = 1/2.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open MeasureTheory Set Filter SingularLearningTheory
open scoped Topology

def speedGap (b α : ℝ) := max (b - α) 0

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n k : ℕ} {b l m : ℝ}

omit [IsProbabilityMeasure μ] in
theorem moment_split (hb : b ≤ 1 / 2) (hs : ∀ᵐ α ∂μ, min α (1 / 2) ≤ b)
    (hn : 1 ≤ n) (k : ℕ) :
    moment μ k n = width n b ^ k *
      laplaceIntegral μ univ (fun α => k * speedGap b α) (Real.log n) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [moment, laplaceIntegral, setIntegral_univ, ← integral_const_mul]
  refine integral_congr_ae (hs.mono fun α ha => ?_)
  have he : max (1 / 2 - α) 0 = (1 / 2 - b) + speedGap b α := by
    unfold speedGap
    rcases le_total α b with h | h
    · rw [max_eq_left (sub_nonneg.mpr (h.trans hb)), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rcases min_le_iff.mp ha with h' | h'
      · rw [le_antisymm h' h, max_eq_left (sub_nonneg.mpr hb), sub_self, max_self, add_zero]
      · rw [le_antisymm hb h', sub_self, zero_add]
  dsimp only
  rw [width_strong hb, width, he, ← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_mul_natCast hp.le, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp,
    ← Real.exp_add]
  congr 1
  ring

theorem moment_bounds (hb : b ≤ 1 / 2) (hs : ∀ᵐ α ∂μ, min α (1 / 2) ≤ b)
    (h : HasLLCExponentsOn μ univ (speedGap b) l m) (hk : 0 < k) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      c * (width n b ^ k * laplaceScale l m (Real.log n)) ≤ moment μ k n ∧
      moment μ k n ≤ C * (width n b ^ k * laplaceScale l m (Real.log n)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hp (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : 0 ≤ speedGap b x := le_max_right _ _
  have hh := h.mul_unit (u := fun _ => (k : ℝ)) hp hk' hk' (fun _ _ => ⟨le_rfl, le_rfl⟩)
  obtain ⟨c, hc, C, hC, ht⟩ := uniform_laplace_bounds hh MeasurableSet.univ
    (measure_ne_top _ _) (by unfold speedGap; fun_prop)
    (fun x hx => mul_nonneg hk'.le (hp x hx))
  refine ⟨c, hc, C, hC, ?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hl.eventually (eventually_ge_atTop 2)] with n hn hn'
  obtain ⟨hl', hu'⟩ := ht _ hn'
  have hw := (pow_pos (width_pos hn b) k).le
  rw [moment_split hb hs hn, mul_left_comm c, mul_left_comm C]
  exact ⟨mul_le_mul_of_nonneg_left hl' hw, mul_le_mul_of_nonneg_left hu' hw⟩

theorem zeroRate_bounds (hb : b ≤ 1 / 2) (hs : ∀ᵐ α ∂μ, min α (1 / 2) ≤ b)
    (h : HasLLCExponentsOn μ univ (speedGap b) l m) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      c * width n b ^ 2 ≤ zeroRate μ n ∧ zeroRate μ n ≤ C * width n b ^ 2 := by
  obtain ⟨c, hc, C, hC, ht⟩ := moment_bounds hb hs h (by decide : 0 < 3)
  obtain ⟨d, hd, B, hB, ht'⟩ := moment_bounds hb hs h (by decide : 0 < 1)
  refine ⟨c / B, by positivity, C / d, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, ht, ht'] with n hn h₃ h₁
  rw [zeroRate, le_div_iff₀ (moment_pos μ hn 1), div_le_iff₀ (moment_pos μ hn 1)]
  constructor
  · refine (mul_le_mul_of_nonneg_left h₁.2 (by positivity : 0 ≤ c / B * width n b ^ 2)).trans ?_
    refine le_trans (le_of_eq ?_) h₃.1
    field_simp
  · refine h₃.2.trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁.1
      (by positivity : 0 ≤ C / d * width n b ^ 2))
    field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ∀ n, Fin n → Ω → Bool}

theorem endpoint_rate (ha : ∀ᵐ α ∂μ, 0 ≤ α)
    (hb : b ≤ 1 / 2) (hs : ∀ᵐ α ∂μ, min α (1 / 2) ≤ b)
    (h : HasLLCExponentsOn μ univ (speedGap b) l m)
    (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) :
    HasRateInProbability P (fun n ω => squareCost μ n (fun i => X n i ω))
      (fun n => width n b ^ 2) := by
  obtain ⟨_, hc, _, hC, ht⟩ := zeroRate_bounds hb hs h
  exact (zero_rate ha hX).of_comparable hc hC ht

theorem critical_obstruction (ha : ∀ᵐ α ∂μ, 0 ≤ α)
    (h : HasLLCExponentsOn μ univ (speedGap (1 / 2)) l m)
    (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) :
    ¬ TendstoInMeasure P (fun n ω => squareCost μ n (fun i => X n i ω)) atTop (fun _ => 0) := by
  have hr := endpoint_rate ha le_rfl (Eventually.of_forall fun _ => min_le_right _ _) h hX
  rw [hr.tendstoInMeasure_zero_iff (Eventually.of_forall fun _ => sq_nonneg _)]
  simp_rw [width_weak le_rfl, one_pow]
  exact fun ht => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

end Rati.SLT.DiscountProbe.UnknownSpeed
