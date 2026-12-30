/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementMixtureSample
import Rati.LogicalInduction.CompactAnnouncementClosure

/-!
# Replacing a mixture by a permitted price

Control the price and all its induced amounts with one scalar
expression. Bounded payoffs then give a common error for every
world. The permitted prices themselves need no bounds.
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

namespace Mixtures

open Game.Replay (Request)
open Rati.Math.Sperner (InSimplex)

variable {A : Set (Φ → ℚ)} {L : Request Φ} {F : Finset Φ}
  {k : ℕ} {α β : Fin (k + 1) → ℚ} {u : Fin (k + 1) → Φ → ℚ}

theorem near_order (bounded : Panel.Bounded s eval) (near : p ∈ Game.numeric A)
    (bid : Bid Φ L) (pos : 0 < ε) :
    ∃ r ∈ A, ∀ w ∈ s, gain L r (eval w) - gain L p (eval w) ≤ ε := by
  obtain ⟨F, small⟩ := bid.finite
  choose C nn boundAt using bound bounded
  let cost q := Universal.value q (L q)
  let e j r := |L r j - L p j| * C j
  let diff r := (∑ j ∈ F, e j r) + |cost p - cost r|
  have good j : Scalar Φ (e j) :=
    ((quantity bid j).sub (.const _)).abs.mul (.const _)
  have scalar : Scalar Φ diff := (Scalar.sum F (fun j _ => good j)).add
    ((Scalar.const _).sub bid.cost).abs
  obtain ⟨v, lim, fit⟩ := Game.Reports.price_filter near
  obtain ⟨r, hr, close⟩ := (fit.and (scalar.tracks lim ε pos)).exists
  have eq : diff p = 0 := by simp [diff, e]
  rw [eq, zero_sub, abs_neg] at close
  have pay (r x : Φ → ℚ) : Universal.value x (L r) = ∑ j ∈ F, L r j * x j :=
    Finsupp.sum_of_support_subset _ (small r) (fun j a => a * x j) (fun _ _ => zero_mul _)
  refine ⟨r, hr, fun w hw => ?_⟩
  have cap : Universal.value (eval w) (L r) - Universal.value (eval w) (L p) ≤ ∑ j ∈ F, e j r := by
    rw [pay, pay, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sub_mul]
    exact (le_abs_self _).trans ((abs_mul ..).trans_le
      (mul_le_mul_of_nonneg_left (boundAt j w hw) (abs_nonneg _)))
  change (Universal.value (eval w) (L r) - cost r) - (Universal.value (eval w) (L p) - cost p) ≤ ε
  have le := (le_abs_self (diff r)).trans close
  unfold diff at le
  linarith only [le, cap, le_abs_self (cost p - cost r)]

theorem clears (bounded : Panel.Bounded s eval) (full : A.Nonempty)
    (dense : hull s eval ⊆ Game.numeric A) : Clears s eval A := by
  intro L bid ε pos
  by_cases live : s.Nonempty
  case neg =>
    obtain ⟨p, hp⟩ := full
    exact ⟨p, hp, fun w hw => (live ⟨w, hw⟩).elim⟩
  obtain ⟨p, hp, ok⟩ := hull_clears bounded live L bid _ (half_pos pos)
  obtain ⟨r, hr, close⟩ := near_order bounded (dense hp) bid (half_pos pos)
  refine ⟨r, hr, fun w hw => ?_⟩
  change gain L r (eval w) ≤ ε
  have good : gain L p (eval w) ≤ ε/2 := ok w hw
  linarith only [good, close w hw]

end Mixtures

end Announcement

end Rati.LogicalInduction.Compact
