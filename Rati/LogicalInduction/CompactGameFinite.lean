/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameCriterion

/-!
# Fixed capital across finite games

Although the winning predicate is defined by closure, every win
on a closed grid already has some finite horizon. Thus a market
defense need only work on arbitrarily long finite games, with
the starting day and strictly positive capital held fixed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}


open Filter

def Within (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) : ℕ → ℕ → Gamble Φ ℚ → Prop
  | 0 => fun _ _ => False
  | k + 1 => Turn W eval D (Within W eval D k)

variable {k l : ℕ}

theorem Turn.mono {X Y : ℕ → Gamble Φ ℚ → Prop} (turn : Turn W eval D X n a)
    (f : ∀ i b, X i b → Y i b) : Turn W eval D Y n a := by
  intro p hp
  obtain ⟨b, solvent, cheap, win⟩ := turn p hp
  exact ⟨b, solvent, cheap, win.imp_right (f _ b)⟩

theorem Within.wins (play : Within W eval D k n a) : Wins W eval D n a := by
  induction k generalizing n a with
  | zero => exact (show False from play).elim
  | succ k ih => exact Wins.play (Turn.mono play fun _ _ r => ih r)

theorem Within.more (play : Within W eval D k n a) (le : k ≤ l) : Within W eval D l n a := by
  induction k generalizing n a l with
  | zero => exact (show False from play).elim
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l => exact Turn.mono play (fun _ _ r => ih r (Nat.le_of_succ_le_succ le))

theorem Wins.finite (win : Wins W eval D n a) (grid : ∀ i ≥ n, Panel.Grid (D i)) :
    ∃ k, Within W eval D k n a := by
  classical
  apply win (fun i b => n ≤ i → ∃ k, Within W eval D k i b) _ le_rfl
  intro i x turn late
  let good (b : Gamble Φ ℚ) :=
    Barrier.Solvent W eval i b ∧ ∃ k, High W eval i b ∨ Within W eval D k (i + 1) b
  have per (p) (hp : p ∈ D i) : ∃ b, good b ∧ value b p < value x p := by
    obtain ⟨b, safe, cheap, high | rest⟩ := turn p hp
    · exact ⟨b, ⟨safe, 0, .inl high⟩, cheap⟩
    obtain ⟨k, win⟩ := rest (late.trans (Nat.le_succ i))
    exact ⟨b, ⟨safe, k, .inr win⟩, cheap⟩
  obtain ⟨F, inside, all⟩ := cover (grid i late) per
  choose! L works using fun b hb => (inside b hb).2
  refine ⟨F.sup L + 1, ?_⟩
  rw [Within]
  intro p hp
  obtain ⟨b, hit, cheap⟩ := all p hp
  exact ⟨b, (inside b hit).1, cheap, (works b hit).imp_right fun play =>
    play.more (le_sup hit)⟩

theorem finite_iff (grid : ∀ i ≥ n, Panel.Grid (D i)) :
    Wins W eval D n a ↔ ∃ k, Within W eval D k n a :=
  ⟨fun h => h.finite grid, fun ⟨_, h⟩ => h.wins⟩

/-- Start after any open-menu prefix. The existential date can
move later because the initial untraded cash is still available. -/
theorem start_later (h : ¬ Wins W eval D n (c, 0)) (cp : 0 < c) (le : n ≤ m) :
    ∃ d : ℚ, 0 < d ∧ ¬ Wins W eval D m (d, 0) := by
  obtain ⟨r, defends⟩ := exists_defense W eval D
  induction m, le using Nat.le_induction with
  | base => exact ⟨c, cp, h⟩
  | succ m _ ih =>
    obtain ⟨d, pos, ok⟩ := ih
    have valid : Solvent W eval m (d/2, 0) :=
      fun _ _ => by rw [value_cash]; exact (half_pos pos).le
    exact ⟨d/2, half_pos pos, ((defends _ _ ok).2 _ valid (by
      rw [value_cash, value_cash]; exact half_lt_self pos)).2⟩

theorem viable_iff_finite {t : ℕ} (grid : ∀ i ≥ t, Panel.Grid (D i)) :
    Viable W eval D ↔ (∀ n, (D n).Nonempty) ∧
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
      ∃ n ≥ t, ∃ c : ℚ, 0 < c ∧ ∀ k, ¬ Within W eval D k n (c, 0) := by
  constructor
  · rintro ⟨filled, cap, i, c, cp, ok⟩
    obtain ⟨d, pos, safe⟩ := start_later ok cp (le_max_left i t)
    exact ⟨filled, cap, _, le_max_right .., d, pos, fun _ play => safe play.wins⟩
  rintro ⟨filled, cap, n, late, c, cp, safe⟩
  refine ⟨filled, cap, n, c, cp, fun win => ?_⟩
  obtain ⟨k, play⟩ := win.finite (fun i hi => grid i (late.trans hi))
  exact safe k play

end Game

end Rati.LogicalInduction.Compact
