/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCalculus
import RatiSLTExamples.PowerIdentity

/-!
# Equal predictions with different Bayes decisions

The learner must choose between deployment (cost x²) and a safe action
(cost c). Under an informative design, swapping the prior weights can
reverse the choice with probability tending to one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open SingularLearningTheory MeasureTheory Filter ProbeRates
open scoped Topology

variable {p q : ℝ} {Ω : Type*}
  {Xs : ℕ → Ω → Bool} {D : Design}

theorem powerCost_error (hq : 0 ≤ q) (h : q ≤ p)
    (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    |powerCost p q D Xs n ω - (p - q) / (p - q + 2)| ≤ powerCost q p D Xs n ω := by
  let a (i : Fin n) := Xs i ω
  exact productMean_error hq h (hasDerivAt_likelihood (D n) a)
    ((continuous_likelihood (D n) a).fun_mul (continuous_score (D n) a)) (likelihood_pos (D n) a)

/-- For a prior proportional to x², even the most favorable data cannot
drive the posterior cost below one half. The excess is exactly half the
posterior second moment of the *observable* signal. -/
theorem powerCost_two (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    powerCost 2 0 D Xs n ω =
      (1 + designCost (powerPrior 2 0) box base (fun w => w 0 * w 1)
        (D n) (fun i => Xs i ω)) / 2 := by
  let a (i : Fin n) := Xs i ω
  have h := productMean_identity (p := 2) (q := 0) (by norm_num) le_rfl
    (hasDerivAt_likelihood (D n) a)
    ((continuous_likelihood (D n) a).fun_mul (continuous_score (D n) a)) (likelihood_pos (D n) a)
  change productMean 2 0 (likelihood (D n) a) (fun w => w 0 ^ 2) =
    (1 + productMean 2 0 (likelihood (D n) a) base) / 2
  linarith only [h]

theorem powerCost_two_floor (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    1/2 ≤ powerCost 2 0 D Xs n ω := by
  rw [powerCost_two]
  have hm := (productMean_base_bounds (p := 2) (q := 0) (by norm_num) le_rfl
    (continuous_likelihood (D n) (fun i => Xs i ω)) (likelihood_pos _ _)).1
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hm) (by norm_num)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The full limiting cost at the crossing. This holds for any deterministic
triangular design with diverging strength. -/
theorem powerCost_limit (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (hd : ∀ n i, |D n i| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop) :
    TendstoInMeasure P (powerCost p q D Xs) atTop
      (fun _ => max (p-q) 0 / (max (p-q) 0 + 2)) := by
  rcases le_total p q with h | h
  · simp only [max_eq_right (sub_nonpos.mpr h), zero_div]
    exact (powerCost_consistent_iff hp hq hiid hd).mpr ⟨h, hB⟩
  rw [max_eq_left (sub_nonneg.mpr h)]
  have ht := (powerCost_consistent_iff hq hp hiid hd).mpr ⟨h, hB⟩
  rw [tendstoInMeasure_iff_measureReal_norm] at ht ⊢
  simp only [sub_zero, Real.norm_eq_abs] at ht ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht ε hε)
    (fun _ => measureReal_nonneg) fun n => measureReal_mono ?_
  exact fun ω hω => le_trans hω ((powerCost_error hq h D Xs n ω).trans (le_abs_self _))

/-- For p>q, the prior (q,p) recommends deployment and (p,q) recommends the
safe action for any intermediate cost, with probability tending to one.
The event compares the two decisions on the very same record. -/
theorem powerCost_decisions (hq : 0 ≤ q) (h : q < p)
    (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (hd : ∀ n i, |D n i| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop)
    {c : ℝ} (hc : 0 < c) (hc' : c < (p - q) / (p - q + 2)) :
    Tendsto (fun n => P.real
      {ω | ¬ (powerCost q p D Xs n ω < c ∧ c < powerCost p q D Xs n ω)})
      atTop (𝓝 0) := by
  have ht := (powerCost_consistent_iff hq (hq.trans h.le) hiid hd).mpr ⟨h.le, hB⟩
  rw [tendstoInMeasure_iff_measureReal_norm] at ht
  simp only [sub_zero, Real.norm_eq_abs] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ht _ (lt_min hc (sub_pos.mpr hc'))) (fun _ => measureReal_nonneg) fun n =>
      measureReal_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  apply le_of_not_gt
  intro hsmall
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hsmall
  have h₃ := (le_abs_self _).trans_lt h₂
  refine hω ⟨(le_abs_self _).trans_lt h₁, ?_⟩
  linarith only [h₃, (abs_le.mp (powerCost_error hq h.le D Xs n ω)).1]

end Rati.SLT.DiscountProbe
