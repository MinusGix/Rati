/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Recursion
import Rati.Condensation.PointSeparation

/-! # Compatible hierarchies and latent cuts

See docs/PARITY_LATENT.md. The atomless section argument concerns two
independent conditional laws. The score and triangle tests concern the
unconditional decision law.
-/

noncomputable section
namespace Rati.Condensation.Latent
open Finset Real

/-- A clipped chosen score can lose its lead only to unchosen volume.
The parameter r can be the maximum rival score or any upper bound. -/
theorem gap_bound {s r total : ℝ} (waste : s + r ≤ total) :
    2 * s - total ≤ max (s - r) 0 :=
  le_trans (by linarith : 2 * s - total ≤ s - r) (le_max_left _ _)

/-- Score gaps on all three unions of independent parts. The hypothesis
on density is the integrated gap bound divided by the central budget. -/
theorem three_decoders {V : Type} [Fintype V] (H : V → V → ℝ)
    (sym : ∀ x y, H x y = H y x)
    (pos : ∀ x y, 0 ≤ H x y) (cap : ∀ x y, H x y ≤ 1)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (mass : ∑ x, w x = 1)
    {a : ℝ} (dense : 0.82 < a) (gap : 2 * a - 1 ≤ Coverage.cliques H 2 w) :
    0.179 < Coverage.cliques H 3 w := by
  have unit : Coverage.cliques H 1 w = 1 := by simp [Coverage.cliques, mass]
  have h := Coverage.clique_step H sym pos cap w hw mass 1 (by decide)
    0.64 0.28 (by norm_num) (by norm_num) (by rw [unit]; linarith)
  linarith

/-- A uniform cap on twice selected coverage minus volume forces the
second part of the ranking to consume twice the usual budget. -/
theorem step_weight {f v r : ℝ} (vol : f ≤ v) (gap : 2 * f - v ≤ r) :
    f + max (f - r) 0 ≤ v := by
  rw [add_max]
  exact max_le (by linarith) (by linarith)

/-- Convert the rank penalty into a single threshold with many unique
selected decisions. -/
theorem rank_floor {b s r : ℝ} (hb : 0.95 < b) (bs : b ≤ s) (hs : s ≤ 1)
    (gain : s / 2 ≤ b * log (2 * b) + (1 - b) * log (1 - b) - (b - r) * log 2 + 0.0024)
    (ln : log 2 ≤ 0.6932) : 0.71 < r := by
  have lb := log_le_log (show 0 < 2 * b by linarith) (show 2*b ≤ 2 by linarith)
  have h : (1 - b) * log (1 - b) ≤ -(1 - b) := by
    rcases lt_or_eq_of_le (bs.trans hs) with h | h
    · have l := log_le_sub_one_of_pos (show 0 < (1 - b)*2 by linarith)
      rw [log_mul (by linarith) (by norm_num)] at l
      have p : 0.1 ≤ log 2 := by
        have a := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
        rw [log_inv] at a
        norm_num at a
        linarith
      nlinarith [mul_le_mul_of_nonneg_left (show log (1 - b) ≤ -1 by linarith)
        (show 0 ≤ 1 - b by linarith)]
    simp [h]
  by_contra! e
  linarith only [gain, h, mul_le_mul_of_nonneg_left lb (by linarith : 0 ≤ b),
    mul_le_mul_of_nonneg_right e (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)), ln, hs, bs]

/-- Keep only roots whose unique-selection probability conditional on
hitting is at least 1 - f + 0.02. Their total selected unique mass g
admits an affine bound, so it survives count averaging. -/
theorem responsive_mass {f v g : ℝ} (vol : f ≤ v) (cap : f ≤ 1) (pos : 0 ≤ g)
    (loss : (v - g) * (f - 0.02) ≤ 2 * (v - f)) :
    1.6 * (2 * f - v) - 0.6 ≤ g := by
  let r := 2 * f - v
  change 1.6 * r - 0.6 ≤ g
  have rf : r ≤ f := by unfold r; linarith
  rcases le_total r 0.375 with small | large
  · linarith
  have aux : (v - (1.6 * r - 0.6)) * (f - 0.02) ≥ 2 * (v - f) := by
    have eq : v = 2 * f - r := by unfold r; ring
    rw [eq]
    rcases le_total 0 (2 - 2.6 * (f - 0.02)) with h | h
    · linarith only [mul_nonneg (sub_nonneg.mpr large) h, sq_nonneg (f - 0.60375)]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr rf) h,
        mul_nonneg (sub_nonneg.mpr cap) (show 0 ≤ f - 0.02 by linarith)]
  apply le_of_mul_le_mul_right _ (show 0 < f - 0.02 by linarith)
  linarith only [loss, aux]

/-- A spatial sign test cancels the third part. The two union sums
cannot both be typical if at most one percent of points disagree. -/
theorem cut_deviation {x y z m n θ : ℝ} (hθ : 0 < θ)
    (enough : 0.7 * θ ≤ n) (separated : 0.98 * n ≤ |x - y|) :
    0.34 * θ < |x + z - m| ∨ 0.34 * θ < |y + z - m| := by
  by_contra! h
  obtain ⟨hx, hy⟩ := h
  rw [abs_le] at hx hy
  rcases le_total 0 (x - y) with pos | neg
  · rw [abs_of_nonneg pos] at separated
    linarith
  · rw [abs_of_nonpos neg] at separated
    linarith

/-- Local states are independent before testing the triangle. For
each possible shared state, success is also bounded by the probability
of a fixed cut working on a triangle. Sum the geometric mean by AM-GM. -/
theorem local_agreement {ι : Type} (s : Finset ι) (p q hit : ι → ℝ) {δ : ℝ}
    (hd : 0 ≤ δ) (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (pMass : ∑ i ∈ s, p i ≤ 1) (qMass : ∑ i ∈ s, q i ≤ 1)
    (indep : ∀ i ∈ s, hit i ≤ p i * q i) (fixed : ∀ i ∈ s, hit i ≤ δ ^ 2) :
    ∑ i ∈ s, hit i ≤ δ := by
  have step (i : ι) (hi : i ∈ s) : hit i ≤ δ * (p i + q i) / 2 := by
    rcases le_total (p i + q i) (2 * δ) with h | h
    · linarith only [indep i hi, sq_nonneg (p i - q i),
        mul_le_mul_of_nonneg_left h (add_nonneg (hp i hi) (hq i hi))]
    · linarith only [fixed i hi, mul_le_mul_of_nonneg_left h hd]
  have total := sum_le_sum step
  rw [← sum_div, ← mul_sum, sum_add_distrib] at total
  linarith only [total, mul_le_mul_of_nonneg_left (add_le_add pMass qMass) hd]

/-- Average over a prior on cuts before paying the inverse threshold.
Here t is the triangle weight at a triple, and b is the part marked
by the prior chance of successful separation. -/
theorem prior_bound {ι : Type} [Fintype ι] (w t b : ι → ℝ) {δ cap : ℝ}
    (pos : ∀ i, 0 ≤ t i) (mark : ∀ i, δ * b i ≤ w i)
    (budget : ∑ i, t i * w i ≤ cap) :
    δ * (∑ i, t i * b i) ≤ cap := by
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i _ => ?_) budget
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mark i) (pos i)

/-- KL to a prior w costs at least minus the log prior mass m of
the allowable states. Zero posterior weights need no support condition. -/
theorem support_cost {ι : Type} (s : Finset ι) (p w : ι → ℝ) {m : ℝ}
    (hm : 0 < m) (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ac : ∀ i ∈ s, 0 < p i → 0 < w i)
    (norm : ∑ i ∈ s, p i = 1) (weight : ∑ i ∈ s, w i ≤ m) :
    -log m ≤ ∑ i ∈ s, p i * (log (p i) - log (w i)) := by
  have step (i : ι) (hi : i ∈ s) :
      p i * (-log m) + p i - w i / m ≤ p i * (log (p i) - log (w i)) := by
    rcases (hp i hi).eq_or_lt with h | h
    · simp [← h, div_nonneg (hw i hi) hm.le]
    have a := ac i hi h
    have v := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < w i / m / p i by positivity)) h.le
    rw [log_div (by positivity) h.ne', log_div a.ne' hm.ne', mul_sub _ (_ / _ / _),
      mul_div_cancel₀ _ h.ne'] at v
    linarith
  have total := sum_le_sum step
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_div, norm, one_mul] at total
  linarith only [total, (div_le_one hm).mpr weight]

/-- The marked triangle bound forces expensive cuts, including on a
positive mass of actual responsive roots at one common threshold. -/
theorem latent_floor {easy info τ θ cost roots : ℝ}
    (nonneg : 0 ≤ easy) (small : info < 0.219)
    (marked : easy * log 2 ≤ info + 2 * τ + 1 / 1000)
    (tiny : τ ≤ 0.0001) (ln : 0.693 ≤ log 2)
    (hθ : 0 < θ) (charge : (1 - easy) * (0.04 * θ) ≤ cost)
    (many : 0.516 < roots) :
    0.68 < 1 - easy ∧ 0.0272 * θ < cost ∧ 0.196 < roots - easy := by
  have h : easy < 0.32 := by
    linarith only [small, marked, tiny, mul_le_mul_of_nonneg_left ln nonneg]
  exact ⟨by linarith, by linarith only [charge, mul_lt_mul_of_pos_right h hθ], by linarith⟩

end Rati.Condensation.Latent
