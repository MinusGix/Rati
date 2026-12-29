/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskTrackCost

/-!
# An exact criterion for a minimum nonzero discount

At the selected cell the quote can be one or have discount at
least t. Quotes elsewhere are unrestricted. A common market for
every countable family exists precisely when t has finite cost
against all feasible stakes. Even a choice of unit prices suffices.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}


def restrict (D : ℕ → Φ → Set ℚ) (n : ℕ) (j : Φ) := D n j ∩ Set.Icc (0 : ℚ) 1

theorem Admissible.restrict (h : Model W eval) (ok : Admissible W eval D)
    (one : ∀ n j, 1 ∈ D n j) : Admissible W eval (Risk.restrict D) := by
  obtain ⟨c, pos, le, m, B, cap⟩ := ok.2.2
  have exact (n j) : 1 ∈ Risk.restrict D n j := ⟨one n j, zero_le_one, le_rfl⟩
  refine ⟨fun n j => ⟨1, exact n j⟩,
    ⟨0, fun n _ j _ ε ep => ⟨1, exact n j, by simpa using ep.le⟩⟩,
    c, pos, le, m, B, fun S x d good => cap S x d ⟨good.1, fun i hi => ?_⟩⟩
  obtain ⟨late, w, live, r, dp, lt, small, miss⟩ := good.2 i hi
  have bound := small.trans_le ((mul_le_of_le_one_right pos.le
    (sub_le_self _ (h.unit w (W.anti (Nat.zero_le _) live) i.2).1)).trans le)
  refine ⟨late, w, live, r, dp, lt, small, fun p fit low => ?_⟩
  by_contra! high
  exact high.not_ge (miss p ⟨fit, by linarith, by linarith⟩ low)

namespace Track

variable {q : ℕ → Φ} {M : ℕ → Set ℚ} {a y : ℕ → ℚ} {T : Finset ℕ}
  {i : ℕ × Φ}

def threshold (a : ℕ → ℚ) (n : ℕ) := {p | p = 1 ∨ a n ≤ 1 - p}

theorem threshold_window (nn : 0 ≤ B) (room : Band.Window (threshold a n) B c) :
    a n ≤ B ∨ c ≤ B := by
  by_contra! fail
  obtain ⟨l, low, top⟩ := exists_between (lt_min fail.1 fail.2)
  obtain ⟨r, lt, high⟩ := exists_between top
  obtain ⟨p, fit, left, right⟩ := room l r low lt (lt_min_iff.mp high).2
  rcases fit with eq | le
  · linarith
  exact le.not_gt (right.trans (lt_min_iff.mp high).1)

theorem threshold_iff (h : Ceiling W eval) (days : Load.OpenDays W (pay eval q))
    (nn : ∀ i, 0 ≤ a i) (le : ∀ i, a i ≤ 1) :
    Admissible W eval (menus q (threshold a)) ↔ Load.Cost W (pay eval q) a := by
  rw [admissible_iff h days]
  constructor
  · rintro ⟨_, c, pos, cap, b, paid, dense⟩
    have inv : 0 ≤ 1 / c := by positivity
    refine (paid.scale inv).of_eventually_le days nn ⟨0, fun i _ => ?_⟩
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ pos]
    rcases threshold_window (paid.1 i) (Band.dense_iff.mp (dense i)) with small | big
    · exact (mul_le_of_le_one_right (nn i) cap).trans small
    exact (mul_le_of_le_one_left pos.le (le i)).trans big
  intro cost
  refine ⟨fun i => ⟨1, .inl rfl⟩, 1, one_pos, le_rfl, a, cost, fun n =>
    Band.dense_iff.mpr fun l r low lt _ => ?_⟩
  obtain ⟨p, left, right⟩ := exists_between lt
  exact ⟨1 - p, .inr (by simpa using (low.trans left).le), by simpa, by simpa⟩

theorem joint_threshold_iff (h : Ceiling W eval) (days : Load.OpenDays W (pay eval q))
    (nn : ∀ i, 0 ≤ a i) (le : ∀ i, a i ≤ 1) :
    Joint W eval (menus q (threshold a)) ↔ Load.Cost W (pay eval q) a :=
  (joint_iff h).trans (threshold_iff h days nn le)

theorem bounded_prices {C V : Type*}
    (h : Model W eval) (days : Load.OpenDays W (pay eval q))
    (cost : Load.Cost W (pay eval q) a) (le : ∀ i, a i ≤ 1) :
    Uniform.Selects C V W eval (restrict (menus q (threshold a))) :=
  (((threshold_iff h.ceiling days cost.1 le).mpr cost).restrict h
    (fun _ _ _ => .inl rfl)).select h.ceiling

end Track
end Risk

end Rati.LogicalInduction.Compact
