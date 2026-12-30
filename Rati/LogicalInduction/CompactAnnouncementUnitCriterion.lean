/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementUnitExact

/-!
# Defending the threshold itself

Every legal trade has a floor. Project the finitely many traded
claims onto the bounded directions and price them exactly. Then
the actual order earns zero in all live worlds. There are no
assumptions on bounds, price menus or the number of claims.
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

theorem Exact.pick (h : Exact s eval A) (F : Finset Φ) :
    ∃ p ∈ A, ∀ q : Portfolio Φ ℚ, q.support ⊆ F → Floor s eval q →
      ∀ w ∈ s, Universal.value p q = Universal.value (eval w) q := by
  classical
  let π := project s eval
  let e j := π (Finsupp.single j 1)
  obtain ⟨p, fit, agrees⟩ := h (F.image e) (by
    intro q hq
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    exact has_floor (projected _))
  refine ⟨p, fit, fun q small floor w hw => ?_⟩
  have eq (r) := expand F small π r
  have keeps : π q = q := fixed (limited h.cap floor)
  have change (r) : Universal.value r q = ∑ j ∈ F, q j * Universal.value r (e j) := by
    simpa only [keeps] using eq r
  rw [change p, change (eval w)]
  exact sum_congr rfl fun j hj => congrArg (q j * ·)
    (agrees _ (mem_image_of_mem _ hj) w hw)

theorem Exact.blocks (h : Exact (W.atDay n) eval (D n)) (bid : Bid Φ L)
    (low : ∀ p, Solvent W eval n (next a p (L p)))
    (one : ∀ w ∈ W.atDay n, value a (eval w) ≤ 1) :
    ∃ p ∈ D n, ∀ w ∈ W.atDay n, value (next a p (L p)) (eval w) = value a (eval w) := by
  obtain ⟨F, small⟩ := bid.finite
  obtain ⟨p, fit, agree⟩ := h.pick F
  have floor : Floor (W.atDay n) eval (L p) := by
    refine ⟨Universal.value p (L p) - 1, fun w hw => ?_⟩
    have bound := low p w hw
    rw [mark_next] at bound
    linarith only [one w hw, bound]
  exact ⟨p, fit, fun w hw => by
    rw [mark_next, agree _ (small p) floor w hw, sub_self, add_zero]⟩

theorem defend (all : ∀ i ≥ n, Exact (W.atDay i) eval (D i))
    (small : ∀ w ∈ W.atDay n, value a (eval w) ≤ 1) : ¬ Wins W eval D n a := by
  intro hit
  apply hit (fun i b => n ≤ i → (∀ w ∈ W.atDay i, value b (eval w) ≤ 1) → False)
    _ le_rfl small
  rintro i b ⟨L, bid, low, win⟩ le one
  obtain ⟨p, fit, agrees⟩ := (all i le).blocks bid low one
  have cap w (hw : w ∈ W.atDay i) := (agrees w hw).le.trans (one w hw)
  rcases win p fit with ⟨w, hw, gt⟩ | later
  · exact gt.not_ge (cap w hw)
  exact later (le.trans (Nat.le_succ i)) fun w hw => cap w (W.anti (Nat.le_succ i) hw)

theorem first_iff : Safe W eval D n ↔ Exact (W.atDay n) eval (D n) := by
  refine ⟨Safe.exact, fun ok win => ?_⟩
  rw [Within] at win
  obtain ⟨_, bid, low, hit⟩ := win
  obtain ⟨p, fit, eq⟩ := ok.blocks bid low (by simp)
  rcases hit p fit with ⟨w, hw, gt⟩ | miss
  · rw [eq w hw, value_cash] at gt
    exact (lt_irrefl _ gt)
  exact (show False from miss).elim

theorem unit_iff :
    (¬ Wins W eval D n (1, 0)) ↔ ∀ i ≥ n, Exact (W.atDay i) eval (D i) :=
  ⟨fun h _ le => first_iff.mp fun win => start_later h one_pos le win.wins,
    fun h => defend h (by simp)⟩

theorem no_delay :
    Wins W eval D n (1, 0) ↔ ∃ i ≥ n, Within W eval D 1 i (1, 0) := by
  rw [← not_iff_not, unit_iff]
  simp only [not_exists, not_and, ← first_iff, Safe]

end UnitStake

end Announcement

end Rati.LogicalInduction.Compact
