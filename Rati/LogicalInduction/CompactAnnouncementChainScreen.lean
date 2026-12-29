/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainCriterion

/-!
# Paying for the exclusion of extreme prices

A finite set of solvent books screens out rows that price at least one
of them below minus one. If an exchange would be too expensive on such
a row, buy the underpriced books there to finance the shortfall.
The same expression works without knowing which book will be cheap.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Chain

open Game (capital)
open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {E : ℕ → Set (Φ → ℚ)} {A B : Set (Φ → ℚ)}
  {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ} {f : Family Φ}

open Coverage (screen basket weight)

def Screen (s : Set World) (eval : World → Φ → ℚ) (A B : Set (Φ → ℚ)) :=
  ∃ U : Finset (Gamble Φ ℚ), (∀ a ∈ U, ∀ w ∈ s, 0 ≤ value a (eval w)) ∧ B = A ∩ screen U

def Trim (W : WorldStream World) (eval : World → Φ → ℚ)
    (D E : ℕ → Set (Φ → ℚ)) :=
  ∀ i, Screen (W.atDay i) eval (D i) (E i)

theorem Screen.refl : Screen s eval A A :=
  ⟨∅, by simp, by ext; simp [screen]⟩

theorem Screen.subset (h : Screen s eval A B) : B ⊆ A := by
  obtain ⟨_, _, rfl⟩ := h
  exact Set.inter_subset_left

theorem compensation (U : Finset (Gamble Φ ℚ))
    (ok : ∀ a ∈ U, ∀ w ∈ s, 0 ≤ value a (eval w)) :
    ∃ L x, Bid Φ L ∧ Scalar Φ x ∧
      (∀ p, p ∉ screen U → 1 ≤ x p) ∧
      ∀ p, ∀ w ∈ s, x p ≤ gain L p (eval w) := by
  let x p := ∑ a ∈ U, weight 0 0 a p ^ 2
  have expr : Scalar Φ x := by
    simp only [x, sq]
    exact Scalar.sum (u := fun a p => weight 0 0 a p * weight 0 0 a p) U fun _ _ =>
      (Coverage.weight_expr ..).mul (Coverage.weight_expr ..)
  refine ⟨_, x, Coverage.basket_bid U 0 0, expr, fun p miss => ?_, fun p w hw => ?_⟩
  · change ¬ ∀ a ∈ U, -1 ≤ value a p at miss
    push Not at miss
    obtain ⟨a, ha, cheap⟩ := miss
    have ge : 1 ≤ weight 0 0 a p :=
      le_trans (by simp; linarith only [cheap] : 1 ≤ 0 * value a 0 - value a p) (le_max_right ..)
    exact (one_le_pow₀ ge).trans (single_le_sum (fun b _ => sq_nonneg (weight 0 0 b p)) ha)
  have eq (r) : value (basket U 0 0 p) r =
      (basket U 0 0 p).1 + Universal.value r (basket U 0 0 p).2 := rfl
  have nonneg := Coverage.solvent_basket ok hw 0 0 p
  rw [eq] at nonneg
  unfold x
  rw [← Coverage.gap_identity, zero_mul, eq]
  unfold gain
  linarith only [nonneg]

theorem Screen.move (h : Screen s eval A B)
    (cheap : ∀ p ∈ B, value b p ≤ value a p) : Move s eval A B a b := by
  obtain ⟨U, ok, rfl⟩ := h
  obtain ⟨L, x, bid, expr, big, enough⟩ := compensation U ok
  let cost p := value b p - value a p
  let y p := max 0 (cost p)
  have yx : Scalar Φ y := (Scalar.const 0).max (expense a b)
  have on p hp : y p = 0 := max_eq_left (sub_nonpos.mpr (cheap p hp))
  refine ⟨_, _, (Bid.fixed (b.2 + -a.2)).add (bid.scale yx),
    (expense a b).sub (yx.mul expr), fun p hp r hr => ?_, fun p hp => ?_, fun p w hw => ?_⟩
  · simp only [on p hp, on r hr, zero_smul]
  · by_cases pass : p ∈ screen U
    · rw [on p ⟨hp, pass⟩, zero_mul, sub_zero]
      exact sub_nonpos.mpr (cheap p ⟨hp, pass⟩)
    exact sub_nonpos.mpr ((le_max_right 0 (cost p)).trans
      (le_mul_of_one_le_right (le_max_left ..) (big p pass)))
  have bound := mul_le_mul_of_nonneg_left (enough p w hw) (show 0 ≤ y p from le_max_left ..)
  have eq := exchange a b p (eval w)
  rw [mark_next] at eq
  simp only [mark_next, Universal.value_add, Universal.value_smul] at eq ⊢
  unfold gain at bound
  linarith only [bound, eq]

theorem Trim.implements (h : Trim W eval D E) (n) : Implements W eval D E n :=
  fun i _ _ _ cheap => (h i).move cheap

end Chain

end Announcement

end Rati.LogicalInduction.Compact
