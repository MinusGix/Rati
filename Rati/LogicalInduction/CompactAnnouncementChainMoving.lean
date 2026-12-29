/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainDiagonal

/-!
# Moving convex prices with unbounded coordinates

A test using only inequalities between finite portfolios characterizes
joint protection. No nesting of the menus is assumed. Bounds need only
hold on the finite coordinates read and traded after applying solvent
tests. A single static expression strategy witnesses failure, trading
on today's prices alone on permitted markets.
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

def Regular (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) :=
  ∀ i ≥ n, Screenable (W.atDay i) eval (D i) ∧
    Mixtures.hull (D i) id ⊆ Game.numeric (D i)

theorem regular (bounded : ∀ i ≥ n, EitherBound (W.atDay i) eval (D i))
    (mix : ∀ i ≥ n, Mixtures.hull (D i) id ⊆ Game.numeric (D i)) :
    Regular W eval D n :=
  fun i le => ⟨(bounded i le).screenable, mix i le⟩

theorem Regular.later (ok : Regular W eval D n) (le : n ≤ m) : Regular W eval D m :=
  fun i late => ok i (le.trans late)

theorem Regular.extract (ok : Regular W eval D n) (full : ∀ i ≥ n, (D i).Nonempty)
    (win : Wins W eval D n (d, 0)) (lt : d < c) : Available W eval D n c := by
  obtain ⟨E, valid, path⟩ := reduce
    (permit := fun i B => Screen (W.atDay i) eval (D i) B) (fun _ => .refl)
    (fun i le _ run _ ep => (ok i le).1.answer (full i le) (ok i le).2 run ep)
    win (sub_pos.mpr lt)
  exact ⟨E, valid, by simpa only [Prod.mk_add_mk, add_zero, show d+(c-d) = c by ring] using path⟩

theorem Available.realize (h : Available W eval D n c) (pos : 0 < c) :
    ∃ d : ℚ, 0 < d ∧ d < c ∧ ∃ k, Within W eval D k n (d, 0) := by
  obtain ⟨_, valid, path⟩ := h
  obtain ⟨d, dp, lt, cheaper⟩ := path.cheaper pos
  exact ⟨d, dp, lt, cheaper.realize (valid.implements _) dp⟩

theorem Regular.below (ok : Regular W eval D n) (full : ∀ i ≥ n, (D i).Nonempty)
    (pos : 0 < c) :
    Coverage.Below W eval D n c ↔ ¬ Available W eval D n c := by
  refine ⟨fun safe h => ?_, fun safe _ _ lt win => safe (ok.extract full win lt)⟩
  obtain ⟨d, dp, lt, _, hit⟩ := h.realize pos
  exact safe d dp lt hit.wins

theorem ScreenTest.joint (h : ScreenTest W eval D) (ok : Regular W eval D n) :
    Panel.Joint W eval D := by
  obtain ⟨full, cap, i, c, pos, safe⟩ := h
  refine joint_iff.mpr ⟨full, cap, max n i, c/2, half_pos pos, fun win => ?_⟩
  obtain ⟨E, valid, path⟩ := (ok.later (le_max_left ..)).extract (fun t _ => full t)
    win (half_lt_self pos)
  exact safe ⟨E, valid, path.wait (fun _ _ => by simpa using pos.le) (le_max_right ..)⟩

theorem ScreenTest.uniform (h : ScreenTest W eval D) (valid : Trim W eval D E) :
    ∃ i c, 0 < c ∧ ¬ Path W eval E i (c, 0) := by
  obtain ⟨_, _, i, c, pos, safe⟩ := h
  exact ⟨i, c, pos, fun path => safe ⟨E, valid, path⟩⟩

theorem screen_iff (full : ∀ i, (D i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    ScreenTest W eval D ↔
      ∀ E, Trim W eval D E → ∃ i c, 0 < c ∧ ¬ Path W eval E i (c, 0) := by
  refine ⟨fun h _ => h.uniform, fun h => ⟨full, cap, ?_⟩⟩
  by_contra! all
  obtain ⟨E, ok, hit⟩ := uniformize all
  obtain ⟨i, c, pos, safe⟩ := h E ok
  exact safe (hit i c pos)

theorem moving_iff (ok : Regular W eval D n) :
    (Panel.Individual W eval D ↔ ScreenTest W eval D) ∧
    (Panel.Joint W eval D ↔ ScreenTest W eval D) :=
  ⟨⟨screened_of_individual, fun h => (h.joint ok).individual⟩,
    ⟨fun h => screened_of_individual h.individual, fun h => h.joint ok⟩⟩

theorem moving_attack (ok : Regular W eval D n) (full : ∀ i, (D i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    (∃ E, Trim W eval D E ∧ Attack W eval D E) ↔ ¬ Panel.Joint W eval D := by
  refine ⟨?_, fun bad => screened_attack fun i c pos => of_not_not fun safe =>
    bad (ScreenTest.joint ⟨full, cap, i, c, pos, safe⟩ ok)⟩
  rintro ⟨_, _, hit⟩ h
  exact hit.reject h.individual

end Chain

end Announcement

end Rati.LogicalInduction.Compact
