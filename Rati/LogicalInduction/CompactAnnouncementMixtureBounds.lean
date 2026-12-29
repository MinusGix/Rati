/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementMixture

/-!
# Boundedness on the set of mixtures

Each bounded coordinate may have its own bound. The number of
claims may be arbitrary. Amounts are bounded over mixtures because
they are expressions in finitely many such coordinates.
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

theorem bound (bounded : Panel.Bounded s eval) (j : Φ) :
    Limited s (fun w => eval w j) := by
  obtain ⟨C, ok⟩ := bounded j
  exact ⟨|C|, abs_nonneg _, fun w hw => (ok w hw).trans (le_abs_self _)⟩

theorem hull_bounded (bounded : Panel.Bounded s eval) (j : Φ) :
    Limited (hull s eval) (fun p => p j) := by
  obtain ⟨C, nn, limit⟩ := bound bounded j
  refine ⟨C, nn, ?_⟩
  rintro _ ⟨k, f, α, ok, dist, rfl⟩
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul, abs_of_nonneg (dist.1 _)]
  exact bounded_average dist fun i => limit _ (ok i)

theorem limited (coeff : ∀ j, Limited A (fun p => p j))
    {x : (Φ → ℚ) → ℚ} (h : Scalar Φ x) : Limited A x := by
  induction h with
  | const => exact .const ..
  | price j => exact coeff j
  | add _ _ l r => exact l.add r
  | mul _ _ l r =>
    obtain ⟨B, nn, first⟩ := l
    obtain ⟨C, ok, second⟩ := r
    exact ⟨B*C, mul_nonneg nn ok, fun p hp =>
      (abs_mul ..).trans_le (mul_le_mul (first _ hp) (second _ hp) (abs_nonneg _) nn)⟩
  | @max x y _ _ l r =>
    obtain ⟨B, nn, first⟩ := l
    obtain ⟨C, ok, second⟩ := r
    refine ⟨max B C, nn.trans (le_max_left ..), fun p hp => ?_⟩
    dsimp only
    rcases le_total (x p) (y p) with le | le
    · rw [max_eq_right le]
      exact (second _ hp).trans (le_max_right ..)
    rw [max_eq_left le]
    exact (first _ hp).trans (le_max_left ..)
  | @safeInv x _ _ =>
    refine ⟨1, zero_le_one, fun p _ => ?_⟩
    have pos : 0 < max 1 (x p) := zero_lt_one.trans_le (le_max_left ..)
    rw [abs_of_pos (one_div_pos.mpr pos), div_le_one pos]
    exact le_max_left ..

theorem quantity (bid : Bid Φ L) (j : Φ) : Scalar Φ (fun p => L p j) := by
  induction bid with
  | fixed => exact .const _
  | add _ _ l r => exact l.add r
  | scale x _ t => exact x.mul t

theorem lots (bid : Bid Φ L) (bounded : Panel.Bounded s eval) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ p ∈ hull s eval, ∑ j ∈ (L p).support, |L p j| ≤ B := by
  obtain ⟨F, small⟩ := bid.finite
  choose C nn limit using fun j => limited (hull_bounded bounded) (quantity bid j)
  refine ⟨∑ j ∈ F, C j, sum_nonneg (fun j _ => nn j), fun p hp => ?_⟩
  exact (sum_le_sum (fun j _ => limit j p hp)).trans
    (sum_le_sum_of_subset_of_nonneg (small p) fun j _ _ => nn j)

end Mixtures

end Announcement

end Rati.LogicalInduction.Compact
