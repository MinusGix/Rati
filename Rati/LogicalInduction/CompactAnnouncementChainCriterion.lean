/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainCash

/-!
# A criterion for moving price menus

If every sufficiently late menu clears bids against its own
rows, it suffices to answer each predetermined trading schedule
separately. The schedules are unrestricted and each can receive
a different price path. Equivalently, one positive initial stake
blocks every finite chain of solvent purchases on a tail.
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

def OpenLoop (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  ∀ T : Trader Φ ℚ, ∃ P, Panel.Fits D P ∧ ¬ ExploitsStream W eval P T

def Test (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  (∀ i, (D i).Nonempty) ∧ (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧
    ∃ n c, 0 < c ∧ ¬ Path W eval D n (c, 0)

theorem open_of_joint (ok : Panel.Joint W eval D) : OpenLoop W eval D := by
  intro T
  have ready : Coverage.Today (fun _ => T) := fun i => ⟨_, .fixed (T i), fun _ => rfl⟩
  obtain ⟨q, eq⟩ := ready.compile
  obtain ⟨P, fit, safe⟩ := ok fun _ => Policy.ofStrategy q
  have hit : ¬ ExploitsStream W eval P (q.toTrader P) := protects_iff.mp safe 0
  rw [eq] at hit
  exact ⟨P, fit, hit⟩

theorem OpenLoop.full (ok : OpenLoop W eval D) (i) : (D i).Nonempty := by
  obtain ⟨P, fit, _⟩ := ok 0
  exact ⟨P i, fit i⟩

theorem OpenLoop.cap (ok : OpenLoop W eval D) (i) :
    FiniteUpside (W.atDay i) eval Set.univ := by
  intro q _ b low
  obtain ⟨P, _, safe⟩ := ok (fun t => if t = i then q else 0)
  let U (n : ℕ) := {r : Portfolio Φ ℚ | n = i ∧ r = q}
  apply Universal.finiteUpside_of_one_day (allowed := U) (P := P) _ i q ⟨rfl, rfl⟩ b low
  rintro n r ⟨rfl, rfl⟩
  exact safe

theorem OpenLoop.reject (ok : OpenLoop W eval D) (h : Attack W eval D D) : False := by
  obtain ⟨q, ready, low, high⟩ := h
  obtain ⟨T, fixed⟩ := ready.fixed_orders ok.full
  obtain ⟨P, fit, safe⟩ := ok T
  rw [← fixed P fit] at safe
  exact safe ⟨⟨1, low P⟩, high.forces.defeats P fit⟩

theorem attack_of_paths (all : ∀ i ≥ n, ∀ c : ℚ, 0 < c → Path W eval D i (c, 0)) :
    Attack W eval D D :=
  attack (n := n) fun i le c pos =>
    (all i le c pos).run (direct W eval D _) (fun _ _ => by simpa using pos.le) pos

theorem test_of_open (ok : OpenLoop W eval D) : Test W eval D := by
  refine ⟨ok.full, ok.cap, ?_⟩
  by_contra! all
  exact ok.reject (attack_of_paths (n := 0) fun i _ => all i)

theorem test_of_individual (ok : Panel.Individual W eval D) : Test W eval D := by
  refine ⟨ok.filled, ok.finiteUpside, ?_⟩
  by_contra! all
  exact (attack_of_paths (n := 0) fun i _ => all i).reject ok

theorem Path.wait (h : Path W eval D m a) (sol : Solvent W eval n a) (le : n ≤ m) :
    Path W eval D n a := by
  induction le with
  | refl => exact h
  | @step k _ ih =>
    apply ih
    exact .next (sol.later (by omega)) (fun _ _ => le_rfl) h

theorem Test.joint (h : Test W eval D) (clear : ∀ i ≥ n, Clears (D i) id (D i)) :
    Panel.Joint W eval D := by
  obtain ⟨full, cap, m, c, pos, safe⟩ := h
  refine joint_iff.mpr ⟨full, cap, max n m, c/2, half_pos pos, fun win => ?_⟩
  have path := cash_path (fun i le => clear i ((le_max_left ..).trans le)) win
    (half_lt_self pos)
  exact safe (path.wait (fun _ _ => by simpa using pos.le) (le_max_right ..))

theorem criterion (clear : ∀ i ≥ n, Clears (D i) id (D i)) :
    (OpenLoop W eval D ↔ Test W eval D) ∧
    (Panel.Individual W eval D ↔ Test W eval D) ∧
    (Panel.Joint W eval D ↔ Test W eval D) :=
  ⟨⟨test_of_open, fun ok => open_of_joint (ok.joint clear)⟩,
    ⟨test_of_individual, fun ok => (ok.joint clear).individual⟩,
    ⟨fun ok => test_of_open (open_of_joint ok), fun ok => ok.joint clear⟩⟩

theorem attack_iff (full : ∀ i, (D i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (clear : ∀ i ≥ n, Clears (D i) id (D i)) :
    Attack W eval D D ↔ ¬ Panel.Joint W eval D := by
  refine ⟨fun h ok => h.reject ok.individual, fun bad => ?_⟩
  exact attack_of_paths (n := n) fun i _ c pos =>
    of_not_not fun safe => bad (Test.joint ⟨full, cap, i, c, pos, safe⟩ clear)

theorem below_iff (pos : 0 < c) (clear : ∀ i ≥ n, Clears (D i) id (D i)) :
    Coverage.Below W eval D n c ↔ ¬ Path W eval D n (c, 0) := by
  refine ⟨fun safe path => ?_, fun safe d _ lt win => safe (cash_path clear win lt)⟩
  obtain ⟨d, dp, lt, cheap⟩ := path.cheaper pos
  obtain ⟨_, hit⟩ := cheap.realize (direct W eval D _) dp
  exact safe d dp lt hit.wins

theorem convex_criterion (full : ∀ i, (D i).Nonempty)
    (bounded : ∀ i ≥ n, Panel.Bounded (D i) id)
    (mix : ∀ i ≥ n, Mixtures.hull (D i) id ⊆ Game.numeric (D i)) :
    (OpenLoop W eval D ↔ Test W eval D) ∧
    (Panel.Individual W eval D ↔ Test W eval D) ∧
    (Panel.Joint W eval D ↔ Test W eval D) :=
  criterion (n := n) fun i le => Mixtures.clears (bounded i le) (full i) (mix i le)

end Chain

end Announcement

end Rati.LogicalInduction.Compact
