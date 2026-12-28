/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OptimalPrice
import Rati.Learning.UniformPrice
import Rati.Learning.UniformOptimum

/-! # Optimizing the finite-record reversal probability

Allow a different deterministic price at every horizon, including
choices made to maximize the exact finite-experiment probability.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}
variable {r k s x y b : ℝ} {p : ℝ → ℝ}

def chance (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (r : ℝ) (S : ℕ → ℝ) (n : ℕ) (s : ℝ) :=
  P.real {ω | reversed (D n) (fun i => Y n i ω) r (S n) s}

theorem uniform_reversal (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {S : ℕ → ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (h₁ : Tendsto (fun n => time (D n) * S n) atTop (𝓝 k)) :
    TendstoUniformly (chance P D Y r S) (reversal r k) atTop := by
  have he := uniform_straddle (joint_limit_fixed hx hd ht hr hk hs h₁)
    (f := fun w => w.2.1) (g := fun w => w.2.2.1)
    (by fun_prop) (by fun_prop) (critical_tie hr le_rfl) (critical_tie hr hk)
  have hu : (fun n => straddle P
      (fun ω => decisions (D n) (fun i => Y n i ω) r (S n)) (fun w => w.2.1)
      (fun w => w.2.2.1)) = chance P D Y r S := by
    funext n s
    unfold straddle chance
    congr 1
    ext ω
    have ht' := mul_pos (time_pos (D n)) (root_pos (D n))
    simp only [mem_ofPred_eq, decisions, reversed, lt_div_iff₀ ht', div_lt_iff₀ ht',
      mul_comm (time (D n) * root (D n))]
  rw [← hu]
  exact he

theorem continuous_reversal (hr : 0 < r) (hk : 0 ≤ k) : Continuous (reversal r k) :=
  continuous_straddle (X := id) aemeasurable_id
    (f := critical r 0) (g := critical r k) (continuous_critical _ continuous_const)
    (continuous_critical _ continuous_const) (critical_tie hr le_rfl) (critical_tie hr hk)

private theorem bounded_above (hr : 0 < r) (hk : 0 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℝ, ∀ s, ε < reversal r k s → s ∈ Icc 0 u := by
  obtain ⟨b, hb⟩ := (NormalBand.tends_one.eventually (lt_mem_nhds
    (show 1 - ε < 1 by linarith))).exists
  refine ⟨critical r k b, fun s hs => ?_⟩
  have hl := ((reversal_pos_iff hr hk).mp (hε.trans hs)).2
  refine ⟨(critical_pos hr le_rfl).le.trans hl.le, le_of_not_gt fun h => ?_⟩
  let B := {z : ℝ | |z| < b}
  have he : reversal r k s ≤ (gaussianReal 0 1).real Bᶜ := by
    refine measureReal_mono ?_
    intro z hz hzb
    have hx := (critical_lt_iff hr hk).mpr (show |z| < |b| from
      lt_of_lt_of_le hzb (le_abs_self _))
    exact hz.2.not_ge (hx.trans h).le
  rw [NormalBand.centered] at hb
  rw [measureReal_compl (measurableSet_lt measurable_id'.abs measurable_const), probReal_univ]
    at he
  linarith only [he, hb, hs]

/-- Even optimizing separately at each sample size gives the same
limit as the fixed scaled price chosen at score zero. -/
theorem best_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {S : ℕ → ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (h₁ : Tendsto (fun n => time (D n) * S n) atTop (𝓝 k)) :
    Tendsto (fun n => ⨆ s, chance P D Y r S n s) atTop
      (𝓝 (reversal r k (critical r k 0))) := by
  refine optimum_value (uniform_reversal hx hd ht hr hk hs h₁) fun s => ?_
  rcases hk.eq_or_lt with he | hp
  · subst k
    exact (le_of_not_gt fun h => lt_irrefl _ ((reversal_pos_iff hr le_rfl).mp h).1).trans
      measureReal_nonneg
  by_cases he : s = critical r k 0
  · exact le_of_eq (congrArg _ he)
  exact (best_price hr hp he).le

theorem best_limit_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {S : ℕ → ℝ} (hr : 0 < r) (hk : 0 < k) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (h₁ : Tendsto (fun n => time (D n) * S n) atTop (𝓝 k)) (p : ℕ → ℝ) :
    Tendsto (fun n => chance P D Y r S n (p n)) atTop
      (𝓝 (reversal r k (critical r k 0))) ↔ Tendsto p atTop (𝓝 (critical r k 0)) := by
  have hp := (best_mem hr hk).1
  obtain ⟨u, hu⟩ := bounded_above hr hk.le (half_pos hp)
  exact optimum_limit_iff (uniform_reversal hx hd ht hr hk.le hs h₁)
    (continuous_reversal hr hk.le) (fun _ => best_price hr hk)
    isCompact_Icc (half_lt_self hp) hu p

end Rati.SLT.DiscountProbe.Local
