/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceLearning
import RatiSLT.PowerFloor

/-! # One confident rule for every fixed prior

The deterministic test uses only the experiment and confidence
target. A bounded price relative to the new resolution suffices
for it to learn under every fixed prior, including at equality.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SingularLearningTheory

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
variable {d : ∀ n, Y n → ProbDist Bool ℝ}
namespace PricedChoice
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] (D : PricedChoice W)
    {C : ℕ → ℝ} {r L s : ℝ}
open Real (rpow_nonneg rpow_pos_of_pos zero_rpow div_rpow exp_le_one_iff)

omit [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] [MeasurableSingletonClass W] in
theorem half_damping {a b t k : ℝ} (hr : 0 < r) (hL : 0 < L)
    (ht : 0 < t) (hk : 0 ≤ k) (hb : b ≤ L * k ^ r) (ha : 0 ≤ a) :
    a * b * exp (-(t * k)) ≤ a / t ^ r * (L * (2 * r) ^ r) * exp (-(t / 2 * k)) := by
  have h := power_damping hr hL.le (by positivity : 0 < t / (2 * r)) hk hb
  rw [mul_div_cancel₀ _ (by positivity : 2 * r ≠ 0),
    show r * (t / (2 * r)) = t / 2 by field_simp, div_rpow ht.le (by positivity)] at h
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h ha).trans_eq ?_
  rw [div_div_eq_mul_div]
  ring

theorem universal_confident_rule (h : ConfidenceScale P D.endpoint K U R) :
    ∃ f : ∀ n, Y n → Bool, Confident P D.endpoint U (fun n y => ProbDist.dirac (f n y)) ∧
      ∀ (C : ℕ → ℝ) (r L : ℝ), 0 < r → 0 < L → (∀ w, D.costly w ≤ L * K w ^ r) →
        Tendsto C atTop atTop → IsBoundedUnder (· ≤ ·) atTop (fun n => C n / R n ^ r) →
        D.UniversalRule P (fun n y => ProbDist.dirac (f n y)) C := by
  obtain ⟨f, M, hM, hu⟩ := h.attainable
  let e (n) (y : Y n) : ProbDist Bool ℝ := ProbDist.dirac (f n y)
  have hd : Confident P D.endpoint U e := hu.mono fun _ hn => hn.1
  refine ⟨f, hd, ?_⟩
  rintro C r L hr hL hD hc ⟨a, ha⟩
  change ∀ᶠ n in atTop, C n / R n ^ r ≤ a at ha
  let b := M * (max a 1 * (L * (2 * r) ^ r))
  have hb : 0 < b := by unfold b; positivity
  have hh : ∀ᶠ n in atTop, ∀ w,
      D.expense (P n) (e n) (C n) w ≤ b * exp (-(R n / 2 * K w)) := by
    filter_upwards [hu, h.precision.eventually (eventually_gt_atTop 0),
      hc.eventually (eventually_ge_atTop 0), ha] with n hn ht hp h₁ w
    rw [expense, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hn.2 w)
      (mul_nonneg hp (D.costly_nonneg w))).trans ?_
    unfold b
    rw [mul_left_comm _ M, mul_assoc M]
    refine mul_le_mul_of_nonneg_left ?_ hM.le
    exact (half_damping hr hL ht (h.nonneg w) (hD w) hp).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (h₁.trans (le_max_left a 1)) (by positivity)) (exp_pos _).le)
  refine D.universal_of_expense hc (hd.reliable h.confidence) ?_ ⟨b, hb, ?_⟩
  · intro w
    rcases (h.nonneg w).eq_or_lt with hw|hw
    · have hw' := hD w
      rw [← hw, zero_rpow hr.ne', mul_zero] at hw'
      simp only [expense, le_antisymm hw' (D.costly_nonneg w), zero_mul, mul_zero]
      exact tendsto_const_nhds
    have ht := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((h.precision.atTop_div_const zero_lt_two).atTop_mul_const hw))).const_mul b
    rw [mul_zero] at ht
    exact squeeze_zero' ((hc.eventually (eventually_ge_atTop 0)).mono fun n hn =>
      D.expense_nonneg _ _ hn w) (hh.mono fun _ hn => hn w) ht
  filter_upwards [hh, h.precision.eventually (eventually_ge_atTop 0)] with n hn ht w
  exact (hn w).trans (mul_le_of_le_one_right hb.le (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (div_nonneg ht zero_le_two) (h.nonneg w)))))

end PricedChoice

end Rati.SLT.LawFamily
