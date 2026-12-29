/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementUnitOpen

/-!
# Exact tests on every finite list of portfolios with a floor

A simultaneous error on a list of constant directions can be
traded by one expression earning a sum of squares. Hence a
one-day defense at one requires an exact price on every such
finite list, while two-sided unbounded directions remain free.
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

namespace UnitStake

open Game.Replay (Request)

variable {A : Set (Φ → ℚ)} {F : Finset (Portfolio Φ ℚ)}
  {q : Portfolio Φ ℚ} {l h t x y : ℚ} {L : Request Φ}

def Floor (s : Set World) (eval : World → Φ → ℚ) (q : Portfolio Φ ℚ) :=
  ∃ b, ∀ w ∈ s, b ≤ Universal.value (eval w) q

def Exact (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  ∀ F : Finset (Portfolio Φ ℚ), (∀ q ∈ F, Floor s eval q) →
    ∃ p ∈ A, ∀ q ∈ F, ∀ w ∈ s, Universal.value p q = Universal.value (eval w) q

theorem limited (cap : FiniteUpside s eval Set.univ) (floor : Floor s eval q) :
    q ∈ bounded s eval := by
  obtain ⟨b, low⟩ := floor
  exact bounded_of_solvent (W := .const s) (n := 0) (a := (-b, q)) cap
    (fun w hw => by
      change 0 ≤ -b + Universal.value (eval w) q
      linarith only [low w hw])

theorem has_floor (lim : q ∈ bounded s eval) : Floor s eval q := by
  obtain ⟨K, _, cap⟩ := bounded_iff.mp lim
  exact ⟨-K, fun w hw => (abs_le.mp (cap w hw)).1⟩

theorem Exact.cap (ok : Exact s eval A) : FiniteUpside s eval Set.univ := by
  intro q _ b floor
  obtain ⟨p, _, same⟩ := ok {q} (by
    intro t mem
    rw [mem_singleton.mp mem]
    exact ⟨b, floor⟩)
  exact ⟨_, fun w hw => (same q (mem_singleton_self _) w hw).ge⟩

theorem Safe.nonempty (h : Safe W eval D n) : (D n).Nonempty := by
  by_contra no
  apply h
  rw [Within]
  exact ⟨_, .fixed 0, fun _ _ _ => by simp [next_zero],
    fun p hp => (no ⟨p, hp⟩).elim⟩

theorem Safe.exact (h : Safe W eval D n) : Exact (W.atDay n) eval (D n) := by
  classical
  intro F floors
  by_cases live : (W.atDay n).Nonempty
  case neg =>
    obtain ⟨p, hp⟩ := h.nonempty
    exact ⟨p, hp, fun _ _ w hw => (live ⟨w, hw⟩).elim⟩
  obtain ⟨v, hv⟩ := live
  let diff (q : Portfolio Φ ℚ) p := Universal.value (eval v) q - Universal.value p q
  let L (p : Φ → ℚ) := ∑ q ∈ F, diff q p • q
  have run : Bid Φ L := Bid.sum (u := fun q p => diff q p • q) F fun q _ =>
    (Bid.fixed q).scale ((Scalar.const _).sub (.cost _))
  have same (q) (hq : q ∈ F) (w) (hw : w ∈ W.atDay n) :=
    h.flat (limited h.cap (floors q hq)) hv hw
  have pay p w (hw : w ∈ W.atDay n) :
      value (next (1, 0) p (L p)) (eval w) = 1 + ∑ q ∈ F, (diff q p)^2 := by
    simp only [mark_next, value_cash, L, Universal.value_finset_sum,
      Universal.value_smul, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    rw [← same q hq w hw, ← mul_sub, sq]
  by_contra! miss
  apply h
  rw [Within]
  refine ⟨L, run, fun p w hw => ?_, fun p hp => .inl ⟨v, hv, ?_⟩⟩
  · rw [pay p w hw]
    exact add_nonneg zero_le_one (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨q, hq, w, hw, ne⟩ := miss p hp
  have different : diff q p ≠ 0 := sub_ne_zero.mpr (by rw [same q hq w hw]; exact Ne.symm ne)
  rw [pay p v hv]
  exact lt_add_of_pos_right _
    (sum_pos' (fun _ _ => sq_nonneg _) ⟨q, hq, sq_pos_of_ne_zero different⟩)

end UnitStake

end Announcement

end Rati.LogicalInduction.Compact
