/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ClippedExpectation

/-! # Two-sided stochastic order for changing finite laws

Quantile bounds above and below give the ordinary two-sided
order in probability. A separate small-value condition asks
whether arbitrarily small fixed fractions of that order
continue to occur with positive probability.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Filter Set
open scoped Topology

variable {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {Q : ∀ n, ProbDist (Y n) ℝ}
    {z : ∀ n, Y n → ℝ} {a : ℝ}
    {r C : ℕ → ℝ}

structure QuantileScale (Q : ∀ n, ProbDist (Y n) ℝ) (z : ∀ n, Y n → ℝ)
    (r : ℕ → ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < r n
  lower : ∀ ε > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
    (Q n).chance (fun y => z n y ≤ b * r n) ≤ ε
  upper : ∀ ε > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
    (Q n).chance (fun y => b * r n ≤ z n y) ≤ ε

def SmallValues (Q : ∀ n, ProbDist (Y n) ℝ) (z : ∀ n, Y n → ℝ)
    (r : ℕ → ℝ) : Prop :=
  ∀ b > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
    δ ≤ (Q n).chance (fun y => z n y ≤ b * r n)

theorem QuantileScale.bounds (h : QuantileScale Q z r) {ε : ℝ} (he : 0 < ε) :
    ∃ b > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ n in atTop,
      (Q n).chance (fun y => ¬ (b * r n ≤ z n y ∧ z n y ≤ c * r n)) ≤ ε := by
  obtain ⟨b, hb, hl⟩ := h.lower _ (half_pos he)
  obtain ⟨c, hc, hu⟩ := h.upper _ (half_pos he)
  refine ⟨b, hb, c, hc, ?_⟩
  filter_upwards [hl, hu] with n hn hn'
  refine le_trans ((Q n).chance_mono ?_) (((Q n).chance_or _ _).trans
    ((add_le_add hn hn').trans_eq (add_halves _)))
  intro y hy
  exact or_iff_not_imp_left.mpr fun hh =>
    le_of_not_ge (fun h' => hy ⟨(lt_of_not_ge hh).le, h'⟩)

theorem QuantileScale.mul (h : QuantileScale Q z r) (hc : ∀ᶠ n in atTop, 0 < C n) :
    QuantileScale Q (fun n y => C n * z n y) (fun n => C n * r n) := by
  refine ⟨(hc.and h.pos).mono fun _ h => mul_pos h.1 h.2, ?_, ?_⟩
  · intro ε he
    obtain ⟨b, hb, hl⟩ := h.lower ε he
    refine ⟨b, hb, ?_⟩
    filter_upwards [hc, hl] with n hn ht
    simpa only [mul_left_comm b (C n), mul_le_mul_iff_right₀ hn]
  intro ε he
  obtain ⟨b, hb, hu⟩ := h.upper ε he
  refine ⟨b, hb, ?_⟩
  filter_upwards [hc, hu] with n hn ht
  simpa only [mul_left_comm b (C n), mul_le_mul_iff_right₀ hn]

theorem SmallValues.mul (h : SmallValues Q z r) (hc : ∀ᶠ n in atTop, 0 < C n) :
    SmallValues Q (fun n y => C n * z n y) (fun n => C n * r n) := by
  intro b hb
  obtain ⟨δ, hd, hl⟩ := h b hb
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hc, hl] with n hn ht
  simpa only [mul_left_comm b (C n), mul_le_mul_iff_right₀ hn]

end Rati.Learning.ProbDist
