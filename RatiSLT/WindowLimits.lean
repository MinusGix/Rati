/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CubicRange

/-! # Likelihood and endpoint errors on a growing experiment

The observation type can change with the horizon.
K is a single bound for the likelihood budget per unit
of information.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {G m w U b : ℕ → ℝ} {K M d r s L : ℝ}
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {P : ∀ n, unitInterval → ProbDist (A n) ℝ}
    {Z : ∀ n, A n → ℝ} {f : ∀ n, A n → Bool}

structure ScoredFamily (P : ∀ n, unitInterval → ProbDist (A n) ℝ)
    (Z : ∀ n, A n → ℝ) (K : ℝ) (G : ℕ → ℝ) : Prop where
  budget : 0 ≤ K
  score : ∀ᶠ n in atTop, QuadraticScore (P n) (Z n) (G n ^ 2) (K * G n ^ 2)
  continuous : ∀ᶠ n in atTop, ∀ y, Continuous fun v => P n v y

theorem ScoredFamily.window (h : ScoredFamily P Z K G) (hm : CubicRange G m) (hM : 1 ≤ M) :
    ∀ᶠ n in atTop, ScoreWindow (P n) (Z n) K (G n) (m n) M := by
  filter_upwards [h.score, h.continuous, hm.info.eventually (eventually_ge_atTop 1),
    hm.grow.eventually (eventually_ge_atTop M), (hm.add M).eventually_linear 2]
    with n hs hc hg hn he
  exact ⟨hs, hc, h.budget, hg, hM, hn, by linarith⟩

theorem CubicRange.lower_error (hm : CubicRange G m) (K M d : ℝ) :
    Tendsto (fun n => lowerError K (G n) (m n) M 0 d) atTop
      (𝓝 (2 / M ^ 2 * (K + 3) + 4 * M * d)) := by
  have he := hm.error K M
  unfold lowerError
  simp only [mul_zero, zero_mul, add_zero]
  simpa only [zero_div, mul_zero, add_zero] using
    (((he.div_const d).const_mul 2).const_mul M).const_add (2 / M ^ 2 * (K + 3) + 4 * M * d)

theorem CubicRange.endpoint_error (hm : CubicRange G m)
    (hu : ∀ᶠ n in atTop, U n ≤ m n ^ 2 / 2) (hd : 0 < d) :
    Tendsto (fun n => exp (U n - (m n + d) ^ 2 / 2)) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => (exp_pos _).le) _
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hm.grow.atTop_mul_const hd)))
  filter_upwards [hu] with n hn
  exact exp_le_exp.mpr (by dsimp; linarith only [hn, sq_nonneg d])

theorem CubicRange.upper_error (hm : CubicRange G m)
    (hu : ∀ᶠ n in atTop, U n ≤ m n ^ 2 / 2) (hd : 0 < d) (K M : ℝ) :
    Tendsto (fun n => upperError K (G n) (m n + d) M d (U n)) atTop
      (𝓝 (4 * M * d + 32 * (K + 3 * K ^ 2) / M ^ 2)) := by
  have he := (((hm.add d).error K M).div_const d).const_mul (4 * M ^ 2)
  simpa only [upperError, zero_div, mul_zero, add_zero] using
    (((he.const_add (4 * M * d)).add_const (32 * (K + 3 * K ^ 2) / M ^ 2)).add
      (hm.endpoint_error hu hd))

end Rati.SLT.Switch
