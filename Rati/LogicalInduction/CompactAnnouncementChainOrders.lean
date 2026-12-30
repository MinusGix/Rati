/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChain

/-!
# Compiling predetermined orders into static expressions

Each expression is funded even outside the menus. On allowed
histories the order reads only today's quote. On the designated
submenus its quantities are fixed in advance.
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

def Scheduled (D E : ℕ → Set (Φ → ℚ)) (z : Strategy Φ) :=
  ∀ t, (∃ d : DayStrategy Φ ℚ, d.rank ≤ t ∧ ∀ P, d.toPortfolio P = z P t) ∧
    ∃ L, Bid Φ L ∧ Fixed (E t) L ∧ ∀ P, Panel.Fits D P → z P t = L (P t)

theorem Scheduled.compile (ok : Scheduled D E z) :
    ∃ q : ExprStrategy Φ ℚ, q.toTrader = z := by
  choose d rank same using fun t => (ok t).1
  exact ⟨⟨d, rank⟩, funext fun P => funext fun t => same t P⟩

theorem Scheduled.fixed_orders (ok : Scheduled D D z) (full : ∀ t, (D t).Nonempty) :
    ∃ T : Trader Φ ℚ, ∀ P, Panel.Fits D P → z P = T := by
  choose L _ fixed same using fun t => (ok t).2
  choose p fit using full
  exact ⟨fun t => L t (p t), fun P hp => funext fun t =>
    (same t P hp).trans (fixed t _ (hp t) _ (fit t))⟩

theorem Scheduled.zero : Scheduled D E (fun _ _ => (0 : Portfolio Φ ℚ)) :=
  fun _ => ⟨⟨.zero, Nat.zero_le _, DayStrategy.toPortfolio_zero⟩,
    _, .fixed 0, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem Scheduled.scale (ok : Scheduled D E z) (c : ℚ) :
    Scheduled D E (fun P t => c • z P t) := by
  intro t
  obtain ⟨⟨d, rank, eq⟩, L, bid, fix, run⟩ := ok t
  refine ⟨⟨_, DayStrategy.rank_scale_le (.const c) d (Nat.zero_le _) rank, ?_⟩,
    _, bid.scale (.const c), fun p hp r hr => ?_, fun P fit => ?_⟩
  · intro P
    rw [DayStrategy.toPortfolio_scale, eq]
    rfl
  · exact congrArg (c • ·) (fix p hp r hr)
  exact congrArg (c • ·) (run P fit)

theorem Scheduled.launch (ok : ∀ i, Scheduled D E (f i)) : Scheduled D E (Game.launch f) := by
  intro t
  simp only [Game.launch]
  generalize range (t + 1) = S
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using Scheduled.zero (D := D) (E := E) t
  | @insert i T miss ih =>
    obtain ⟨⟨d, rank, eq⟩, L, bid, fix, run⟩ := ok i t
    obtain ⟨⟨e, size, copy⟩, M, work, hold, same⟩ := ih
    simp only [sum_insert miss]
    refine ⟨⟨d.add e, ?_, fun P => ?_⟩,
      _, bid.add work, fun p hp r hr => ?_, fun P fit => ?_⟩
    · rw [DayStrategy.rank_add]
      exact max_le rank size
    · rw [DayStrategy.toPortfolio_add, eq, copy]
    · exact congrArg₂ (· + ·) (fix p hp r hr) (hold p hp r hr)
    rw [run P fit, same P fit]

noncomputable def prepend (n : ℕ) (y : (Φ → ℚ) → ℚ) (L : Request Φ) (z : Strategy Φ) :=
  play n (fun p => y p • L p) (fun p P i => y p • z P i)

theorem inactive (idle : Delayed (n + 1) z) (y : (Φ → ℚ) → ℚ) (p : Φ → ℚ) :
    Delayed (n + 1) (fun P i => y p • z P i) :=
  fun P i le => by simp only [idle P i le, smul_zero]

theorem quiet (idle : Delayed (n + 1) z) : Delayed n (prepend n y L z) := by
  intro P i lt
  rw [prepend, begins (inactive idle y) P lt.le, ite_eq_right lt.ne]

theorem Scheduled.prepend (ok : Scheduled D E z) (idle : Delayed (n + 1) z)
    (scale : Scalar Φ y) (on : ∀ p ∈ D n, y p = 1)
    (bid : Bid Φ L) (fix : Fixed (E n) L) : Scheduled D E (prepend n y L z) := by
  intro t
  rcases lt_trichotomy t n with early | rfl | late
  · simp only [quiet (y := y) (L := L) idle _ t early]
    exact Scheduled.zero t
  · have eq P : Chain.prepend t y L z P t = y (P t) • L (P t) := by
      rw [Chain.prepend, begins (inactive idle y) P le_rfl, ite_eq_left rfl]
    obtain ⟨d, rank, rule⟩ := (bid.scale scale).compile t
    exact ⟨⟨d, rank, fun P => (rule P).trans (eq P).symm⟩,
      L, bid, fix, fun P fit => by rw [eq, on _ (fit t), one_smul]⟩
  have eq P : Chain.prepend n y L z P t = y (P n) • z P t := by
    rw [Chain.prepend, play, ite_eq_right late.ne', zero_add]
  obtain ⟨⟨d, rank, rule⟩, M, good, flat, same⟩ := ok t
  obtain ⟨g, bound, h⟩ := scale.compile n
  exact ⟨⟨_, DayStrategy.rank_scale_le g d (bound.trans late.le) rank, fun P => by
    rw [DayStrategy.toPortfolio_scale, rule, h, eq]⟩,
    M, good, flat, fun P fit => by rw [eq, on _ (fit n), one_smul, same P fit]⟩

end Chain

end Announcement

end Rati.LogicalInduction.Compact
