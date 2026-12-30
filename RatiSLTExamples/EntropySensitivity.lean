/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EntropyDecisions

/-! # When KL direction matters

A budget on a smaller exponential scale than the center
costs no leading factor. One on a larger scale costs the
full penalty at the budget rate. At exactly the same rate
the two orientations need not have the same price.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
open BinaryEntropy
open scoped ENNReal
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}
variable {X E : ℕ → ℝ} {x l : ℝ} {A : ℕ → Set ℝ} {F : ℕ → Set unitInterval}

theorem penalty_clip (u v : ℝ) :
    windowPenalty (u + max v (-u)) = windowPenalty (u + v) := by
  rw [windowPenalty, windowPenalty, ← max_add_add_left, add_neg_cancel, max_assoc, max_self]

theorem penalty_cutoff (u : ℝ) : windowPenalty (u + -u) = 1 := by
  rw [windowPenalty, add_neg_cancel, max_self, zero_pow (by decide : 2 ≠ 0), add_zero]

theorem AtOffset.smaller_ball (h : AtOffset S C u) (hp : WindowOdds S P x) (hx : x < 0)
    (hr : LogRate (rootLog S) E b) (hb : b < x) :
    SharpFactor S C (forwardRule S C P E) (forwardBall P E) 1 ∧
    SharpFactor S C (reverseRule S C P E) (reverseBall P E) 1 := by
  have ht := rootLog_top h.pooled
  have h₁ := hp.mass_log h.pooled hx
  have h₂ := h.forward_factor hp hx hr (hb.trans hx) (deficit_small ht h₁ hx hr hb u)
  have h₃ := h.reverse_factor hp hx hr (hb.trans hx) (reduced_small ht h₁ hr hb u)
  rw [max_eq_left hb.le, div_self (windowPenalty_pos _).ne'] at h₂ h₃
  exact ⟨h₂, h₃⟩

theorem AtOffset.larger_ball (h : AtOffset S C u) (hp : WindowOdds S P x)
    (hr : LogRate (rootLog S) E b) (hb : b < 0) (he : x < b) :
    SharpFactor S C (forwardRule S C P E) (forwardBall P E) (windowPenalty (u + b)) ∧
    SharpFactor S C (reverseRule S C P E) (reverseBall P E) (windowPenalty (u + b)) := by
  have hx := he.trans hb
  have ht := rootLog_top h.pooled
  have h₁ := hp.mass_log h.pooled hx
  have h₂ := h.forward_factor hp hx hr hb (deficit_large ht h₁ hx hr he u)
  have h₃ := h.reverse_factor hp hx hr hb (reduced_large ht h₁ hr he u)
  rw [max_eq_right he.le, penalty_clip, penalty_cutoff, div_one] at h₂ h₃
  exact ⟨h₂, h₃⟩

theorem AtOffset.reverse_finite (h : AtOffset S C u) (hp : WindowOdds S P x) (hx : x < 0)
    (hr : LogRate (rootLog S) E x)
    (hs : Tendsto (fun n => E n / (P n).val / rootLog S n) atTop (𝓝 a)) :
    SharpFactor S C (reverseRule S C P E) (reverseBall P E)
      (windowPenalty (u + x) / windowPenalty (u + (x - a))) := by
  have ht := h.reverse_factor hp hx hr hx (reduced_rate (rootLog_top h.pooled)
    (hp.mass_log h.pooled hx) hs u)
  rwa [max_self, penalty_clip, penalty_clip] at ht

theorem AtOffset.forward_paid (h : AtOffset S C u) (hp : WindowOdds S P x) (hx : x < 0)
    (hr : LogRate (rootLog S) E x) (hs : ∀ᶠ n in atTop, -log (1 - (P n).val) ≤ E n) :
    SharpFactor S C (forwardRule S C P E) (forwardBall P E) (windowPenalty (u + x)) := by
  have ht := h.forward_factor hp hx hr hx (deficit_paid (rootLog_top h.pooled) hs u)
  rwa [max_self, penalty_clip, penalty_cutoff, div_one] at ht

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
