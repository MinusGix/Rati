/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementOrders

/-!
# Reading and writing a policy one day at a time

Causality plus expression bids on each fixed history is
equivalent to implementation by an adaptive policy. The policy
may use its full past to select the expression for today.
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

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

structure Legal (z : Strategy Φ) : Prop where
  causal : IsCausal z
  bid : ∀ n H, Bid Φ (request z n H)

theorem policy (u : Policy Φ) : Legal u.toTrader := ⟨u.isCausal, Bid.policy u⟩

theorem Legal.compile (h : Legal z) : ∃ u : Policy Φ, u.toTrader = z := by
  let pad (n) (g : Fin n → Φ → ℚ) : Market Φ ℚ :=
    fun i => if hi : i < n then g ⟨i, hi⟩ else 0
  choose day rank run using fun n g => (h.bid n (pad n g)).compile n
  refine ⟨⟨day, rank⟩, ?_⟩
  funext P n
  refine (run n (fun i => P i.val) P).trans (h.causal _ _ _ ?_)
  intro i le
  rcases le.eq_or_lt with rfl | lt
  · exact Function.update_self ..
  rw [Function.update_of_ne lt.ne]
  exact dite_eq_left lt

theorem legal_iff : Legal z ↔ ∃ u : Policy Φ, u.toTrader = z :=
  ⟨Legal.compile, by rintro ⟨u, rfl⟩; exact policy _⟩

theorem Legal.zero : Legal (fun _ _ => (0 : Portfolio Φ ℚ)) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => .fixed 0⟩

theorem Legal.scale (h : Legal z) (r : ℚ) : Legal fun P n => r • z P n :=
  ⟨fun P Q n eq => congrArg (r • ·) (h.causal P Q n eq),
    fun n H => (h.bid n H).scale (.const _)⟩

theorem launch {f : Family Φ} (ok : ∀ i, Legal (f i)) : Legal (Game.launch f) := by
  refine ⟨fun P Q n eq => sum_congr rfl fun i _ => (ok i).causal P Q n eq, ?_⟩
  intro n H
  exact Bid.sum (u := fun i => request (f i) n H) (range (n+1)) fun i _ => (ok i).bid n H

theorem delay {f : Family Φ} (ok : ∀ i, Legal (f i)) (m i : ℕ) :
    Legal (Game.delay m f i) := by
  unfold Game.delay
  split
  · exact Legal.zero
  exact ok _

end Announcement

end Rati.LogicalInduction.Compact
