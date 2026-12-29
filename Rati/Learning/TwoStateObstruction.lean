/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateExtremal
import Rati.Learning.TwoStateReports

/-!
# A lower bound from nested binary decisions

At the first prior some label must trigger the first guess. At
the last prior some label must still trigger the other guess.
Between consecutive priors a label must change sides if no event
of the reporting device has probability strictly between 1-r and r.
This would require at least k+2 labels.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

namespace Budget

variable (b : Budget) {Y M : Type*} [Fintype M] {k : ℕ}

/-- A restriction on each possible event after saving a label.
For r = 1/2 this condition is vacuous. -/
def Avoids (G : Channel Y M ℝ) := ∀ y S, share G S y ∈ b.allowed

variable (G : Channel (Outcome k) M ℝ)

def guesses (i : ℕ) := accept (G.comp (b.experiment k)) (b.prior k i)

theorem guesses_mono : Monotone (b.guesses G) :=
  (accept_mono _).comp (b.prior_mono k)

theorem mistake {i : ℕ} (hi : i ≤ k) (y : Outcome k) :
    left (b.experiment k) (b.prior k i) y -
      line (b.experiment k) (b.prior k i) y * share G (b.guesses G i) y ≤
      (G.comp (b.experiment k)).deficiency (b.experiment k) :=
  report_le _ G (b.prior_mem hi) y

variable (h : (G.comp (b.experiment k)).deficiency (b.experiment k) < b.value k)

include h in
theorem first_positive : 0 < (b.guesses G 0).card := by
  by_contra! e
  have a : b.guesses G 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e)
  have g := (b.mistake G (Nat.zero_le k) (.inl false)).trans_lt h
  rw [left, first, max_eq_left (b.value_pos k).le, a, share, Finset.sum_empty,
    mul_zero, sub_zero] at g
  exact (lt_irrefl _ g)

include h in
theorem last_proper : (b.guesses G k).card < Fintype.card M := by
  apply lt_of_le_of_ne (Finset.card_le_univ _)
  intro e
  have g := (b.mistake G (le_refl k) (.inl true)).trans_lt h
  rw [left, last, max_eq_right (neg_nonpos.mpr (b.value_pos k).le),
    (Finset.card_eq_iff_eq_univ _).mp e, share, ProbDist.sum_eq_one,
    mul_one, zero_sub, neg_neg] at g
  exact lt_irrefl _ g

include h in
theorem strict (a : b.Avoids G) (i : Fin k) :
    (b.guesses G i.val).card < (b.guesses G (i.val + 1)).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨b.guesses_mono G (Nat.le_succ _), ?_⟩
  intro e
  have l := (b.mistake G i.isLt.le (.inr i)).trans_lt h
  have u := (b.mistake G i.isLt (.inr i)).trans_lt h
  have p := sq_pos_of_pos (b.scale_pos k)
  rw [left, before_prior, max_eq_right (neg_nonpos.mpr p.le), value] at l
  rw [left, after_prior, max_eq_left p.le, ← e, value] at u
  rcases a (.inr i) (b.guesses G i.val) with g | g
  · linarith only [u, mul_le_mul_of_nonneg_left g p.le]
  linarith only [l, mul_le_mul_of_nonneg_left g p.le]

/-- A single k+2 outcome experiment realizes the lower bound
against every eligible record, including randomized ones. -/
theorem extremal_le (m : Fintype.card M ≤ k + 1) (a : b.Avoids G) :
    b.value k ≤ (G.comp (b.experiment k)).deficiency (b.experiment k) := by
  by_contra! e
  have f (i : ℕ) (hi : i ≤ k) : i < (b.guesses G i).card := by
    induction i with
    | zero => exact b.first_positive G e
    | succ i ih =>
      exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hi)) (b.strict G e a ⟨i, hi⟩)
  exact (b.last_proper G e).not_ge (m.trans (f k le_rfl))

end Budget

end Rati.Learning.Channel.TwoState.Storage
