/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandSupply
import Rati.LogicalInduction.CompactUniformQuoteMap

/-!
# Folding the allowed prices into the unit interval

Once a claim pays one in every surviving world, either side of
one can be used. Pick a side allowing arbitrarily good accuracy,
and reflect quotes and shares if needed. On a sufficiently late
tail every open cell already contains a unit price. Earlier cells
can be filled arbitrarily.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Band

open Profile (Bits Path)
open Profile.Syntax (Code Feature Legal)
open OpenFrontier Universal.Effective
open Adaptive (Policy)
open Rati.LogicalInduction.Compact.Existence (Admits Prices)
variable {D : Prices} {A : Set ℚ} {P : Path} {u : Bits}
  {k i n : ℕ} {c : ℚ}
open Universal (FiniteCost)
variable {M : ℕ → Set ℚ} {a : ℕ → ℚ} {l r : ℚ}
open Uniform (Supplies Screen)
variable {C V : Type*} {m : ℕ}
open Moving (QuoteMap)
open Uniform (Selects)

def inside (A : Set ℚ) (b : ℚ) : Set ℚ :=
  {x | (0 ≤ x ∧ x ≤ 1) ∧ 1 - b * (1 - x) ∈ A}

def close (A : Set ℚ) := ∀ ε : ℚ, 0 < ε → ∃ p ∈ A, |1 - p| ≤ ε

theorem reflect (near : close A) : ∃ b, close (inside A b) := by
  by_contra no
  have bad (b) : ∃ ε : ℚ, 0 < ε ∧ ∀ x ∈ inside A b, ε < |1 - x| := by
    by_contra! ok
    exact no ⟨b, ok⟩
  obtain ⟨a, lo, small⟩ := bad 1
  obtain ⟨b, hi, big⟩ := bad (-1)
  obtain ⟨p, fit, distance⟩ := near (min 1 (min a b)) (lt_min one_pos (lt_min lo hi))
  obtain ⟨one, bounds⟩ := le_min_iff.mp distance
  obtain ⟨l, r⟩ := abs_le.mp one
  rcases le_total p 1 with low | high
  · have ok : p ∈ inside A 1 := ⟨⟨by linarith, low⟩, by simpa⟩
    exact (small p ok).not_ge (bounds.trans (min_le_left ..))
  have eq : 1 - -(1 : ℚ) * (1 - (2 - p)) = p := by ring
  have ok : 2 - p ∈ inside A (-1) :=
    ⟨⟨by linarith, by linarith⟩, eq.symm ▸ fit⟩
  have same : |1 - (2 - p)| = |1 - p| := by rw [show 1 - (2 - p) = -(1 - p) by ring, abs_neg]
  exact (big _ ok).not_ge (same.trans_le (bounds.trans (min_le_right ..)))

theorem Window.interior (h : Window A l c) (nn : 0 ≤ l) (le : c ≤ 1) :
    Window (inside A 1) l c := by
  intro x y low gap high
  obtain ⟨p, fit, left, right⟩ := h x y low gap high
  exact ⟨p, ⟨⟨by linarith, by linarith⟩, by simpa⟩, left, right⟩

theorem Room.eventually (room : Room D) (k : ℕ) :
    ∃ m ≥ k, ∀ n ≥ m, ∀ j ≥ n, (inside (D n j) 1).Nonempty := by
  obtain ⟨c, pos, le, a, cost, dense⟩ := room
  obtain ⟨_, bound⟩ := cost.2
  obtain ⟨m, start, tail⟩ := Universal.quiet_tail cost.1 bound k (half_pos pos)
  refine ⟨m, start, fun n late j openNow => ?_⟩
  have small := tail n late _ (Nat.le_succ_of_le openNow)
  have ok := (dense n j openNow).interior (sum_nonneg fun t _ => cost.1 t) le
  obtain ⟨p, fit, _⟩ := ok (2 * c / 3) (3 * c / 4) (by linarith)
    (by linarith) (by linarith)
  exact ⟨p, fit⟩

def narrow (D : Prices) (b : ℕ → ℕ → ℚ) : Prices := fun n j => inside (D n j) (b n j)

theorem Room.narrow {b : ℕ → ℕ → ℚ} (room : Room D)
    (one : ∀ n ≥ m, ∀ j ≥ n, b n j = 1) : Room (narrow D b) := by
  obtain ⟨c, pos, le, a, cost, dense⟩ := room
  let g (n) := if n < m then (1 : ℚ) else a n
  have nn (n) : 0 ≤ g n := by
    unfold g
    split
    · exact zero_le_one
    exact cost.1 n
  have total : FiniteCost g := cost.of_eventually_le nn ⟨m, fun i late =>
    (ite_eq_right (Nat.not_lt.mpr late)).le⟩
  refine ⟨c, pos, le, g, total, fun n j openNow => ?_⟩
  rcases lt_or_ge n m with early | late
  · have full : c ≤ ∑ t ∈ Ico n (j+1), g t := by
      have start : g n = 1 := ite_eq_left early
      exact le.trans (start.ge.trans (single_le_sum (fun i _ => nn i)
        (mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le openNow⟩)))
    exact fun _ _ lo gap hi => ((lo.trans (gap.trans hi)).not_ge full).elim
  have eq : ∑ t ∈ Ico n (j+1), g t = ∑ t ∈ Ico n (j+1), a t :=
    sum_congr rfl fun _ mem => ite_eq_right (Nat.not_lt.mpr (late.trans (mem_Ico.mp mem).1))
  rw [Band.narrow, one n late j openNow, eq]
  exact (dense n j openNow).interior (sum_nonneg fun t _ => cost.1 t) le

end Band

end Rati.LogicalInduction.Compact
