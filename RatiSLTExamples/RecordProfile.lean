/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.NullTransition
import RatiSLT.ReversalCurve
import RatiSLT.GaussianCost

/-! # Calibrating disagreement in the null reward example

The supremum is taken outside the probability, over ordinary prices
in the same units as posterior cost. A price may change from horizon
to horizon but is fixed before the record is observed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {r p : ℝ}
open ProbabilityTheory
variable {R : ℕ → ℝ} {c : ℝ}

def disagreement (P : Measure Ω) (r : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ρ s : ℝ) :=
  P.real {ω | baseCost r D Xs n ω < s ∧ s < assessment r D Xs n ρ ω}

def bestDisagreement (P : Measure Ω) (r : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ρ : ℝ) :=
  ⨆ s, disagreement P r D Xs n ρ s

theorem best_eq (P : Measure Ω) (r : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) (R : ℕ → ℝ) (n : ℕ) :
    bestDisagreement P r D Xs n (R n) =
      ⨆ s, Local.chance P D (fun _ i => Xs i) r R n s := by
  have hp := mul_pos (Local.time_pos (D n)) (Local.root_pos (D n))
  have hu : Function.Surjective (fun s => s / (Local.time (D n) * Local.root (D n))) :=
    fun y => ⟨_, mul_div_cancel_right₀ y hp.ne'⟩
  exact (hu.iSup_comp (disagreement P r D Xs n (R n))).symm

theorem disagreement_calibration (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n) :
    let V := fun n => bestDisagreement P r D Xs n (R n)
    let q := fun n => scale D n * R n
    (∀ c ≥ 0, Tendsto V atTop (𝓝 (Local.peak r c)) ↔ Tendsto q atTop (𝓝 c)) ∧
      (Tendsto V atTop (𝓝 1) ↔ Tendsto q atTop atTop) := by
  dsimp only
  simp_rw [best_eq P r D Xs R]
  exact Local.optimal_calibration (fair_sample hiid D) hd ht hr hR

theorem disagreement_price_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n) (hc : 0 < c)
    (h₁ : Tendsto (fun n => scale D n * R n) atTop (𝓝 c)) (s : ℕ → ℝ) :
    Tendsto (fun n => disagreement P r D Xs n (R n) (s n)) atTop (𝓝 (Local.peak r c)) ↔
      Tendsto (fun n => s n * (scale D n * Real.sqrt (scale D n))) atTop
        (𝓝 (Local.critical r c 0)) := by
  have he := Local.best_limit_iff (fair_sample hiid D) hd ht hr hc hR h₁
    (fun n => s n * (Local.time (D n) * Local.root (D n)))
  simp only [Local.chance, Local.reversed,
    mul_div_cancel_right₀ _ (mul_pos (Local.time_pos _) (Local.root_pos _)).ne'] at he
  exact he

theorem effect_law (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n) (hc : 0 < c)
    (h₁ : Tendsto (fun n => scale D n * R n) atTop (𝓝 c)) :
    TendstoInDistribution (fun n => effect r D Xs n (R n)) atTop
      (fun z => c / (2 * (1 + z ^ 2) + c)) (fun _ => P) (gaussianReal 0 1) :=
  (Local.joint_limit_fixed (fair_sample hiid D) hd ht hr hc.le hR h₁).continuous_comp
    (g := fun w : ℝ × ℝ × ℝ × ℝ => w.2.2.2) (by fun_prop)

theorem effect_random (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n) (hc : 0 < c)
    (h₁ : Tendsto (fun n => scale D n * R n) atTop (𝓝 c)) (x : ℝ) :
    ¬ TendstoInMeasure P (fun n => effect r D Xs n (R n)) atTop (fun _ => x) := by
  refine no_constant_limit_of_tail (r := 0) ?_ ?_ ?_ one_ne_zero
    (effect_law hiid hr hd ht hR hc h₁) x
  · have hg : Continuous (fun z : ℝ => 2 * (1 + z ^ 2) + c) := by fun_prop
    exact (continuous_const (y := c)).div hg (fun _ => by positivity)
  · exact ne_of_gt (by positivity)
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ c
    ((tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_mul_atTop
      zero_lt_two))

theorem critical_odds (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n)
    (h₁ : Tendsto (fun n => scale D n * R n) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Fin n → Bool,
      R n * ProductModel.factor (likelihood (D n) a) < ε := by
  have hs := scale_atTop_iff.mpr ht
  have he := h₁.mul (ceiling_negligible.1.comp hs)
  rw [mul_zero] at he
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    he.eventually (gt_mem_nhds hε), hR] with n hn hi hr a
  have hp : 0 < scale D n := Local.time_pos _
  have hf := factor_ceiling (hd n) hn a
  have hk := ProductModel.factor_pos (continuous_likelihood (D n) a) (likelihood_pos (D n) a)
  have hm := mul_le_mul_of_nonneg_left (show ProductModel.factor (likelihood (D n) a) ≤
    1 + 2 * ceiling (scale D n) by linarith only [hf, hk]) hr
  refine hm.trans_lt (lt_of_eq_of_lt ?_ hi)
  rw [Function.comp_apply]
  field_simp

theorem critical_mean (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n)
    (h₁ : Tendsto (fun n => scale D n * R n) atTop (𝓝 c)) :
    Tendsto (fun n => meanEffect P r D Xs n (R n)) atTop (𝓝 0) := by
  apply (mean_transition hiid hr hd ht hR).zero.mpr
  refine (h₁.div_atTop (Real.tendsto_log_atTop.comp (scale_atTop_iff.mpr ht))).congr fun i => ?_
  rw [Function.comp_apply, mul_comm]

end Rati.SLT.DiscountProbe.Atom
