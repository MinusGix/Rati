/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCoverageCut

/-!
# Checking nesting on the actual quoted rows

Each next row and each finite mixture need only be approachable
on every finite set of coordinates by an allowed current row.
An actual inclusion and closure under mixtures are sufficient.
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

namespace Coverage

open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)

variable {A B : Set (Φ → ℚ)} {z : Strategy Φ} {f : Family Φ}
  {L : Request Φ} {q : Portfolio Φ ℚ} {r : Φ → ℚ}

open Mixtures
open Game (numeric)

theorem approx_trans (ab : A ⊆ numeric B) : numeric A ⊆ numeric B := by
  intro p near F ε pos
  obtain ⟨q, fit, close⟩ := near F _ (half_pos pos)
  obtain ⟨r, hr, good⟩ := ab fit F _ (half_pos pos)
  exact ⟨r, hr, fun j hj => (abs_sub_le _ (q j) _).trans
    ((add_le_add (close j hj) (good j hj)).trans_eq (add_halves ε))⟩

theorem mixes_closure (mix : hull A id ⊆ numeric A) : Mixes (numeric A) := by
  rintro _ ⟨k, f, α, fit, dist, rfl⟩
  apply approx_trans mix
  intro F ε ep
  choose g hg close using fun i => fit i F ε ep
  refine ⟨_, ⟨k, g, α, hg, dist, rfl⟩, fun j hj => ?_⟩
  change |(∑ i, α i * f i j) - ∑ i, α i * g i j| ≤ ε
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simp only [← mul_sub, abs_mul, abs_of_nonneg (dist.1 _)]
  exact bounded_average dist (fun i => close i j hj)

theorem Nested.of_approx (next : ∀ i ≥ n, D (i + 1) ⊆ numeric (D i))
    (mix : ∀ i ≥ n, hull (D i) id ⊆ numeric (D i)) : Nested D n :=
  ⟨fun _ le => approx_trans (next _ le), fun _ le => mixes_closure (mix _ le)⟩

theorem Nested.of_antitone (small : Antitone D) (mix : ∀ i ≥ n, Mixes (D i)) :
    Nested D n :=
  of_approx (fun i _ => (small (Nat.le_succ i)).trans (includes D i))
    (fun i le => Set.Subset.trans (mix i le) (includes D i))

theorem Mixes.stationary (mix : Mixes A) (n : ℕ) : Nested (fun _ => A) n :=
  .of_antitone (fun _ _ _ => Set.Subset.rfl) (fun _ _ => mix)

theorem stationary (live : s.Nonempty) (bounded : Panel.Bounded s eval)
    (mix : Mixes A) (pos : 0 < c) :
    Below (.const s) eval (fun _ => A) n c ↔ Supports s eval A c := by
  rw [below_iff (fun _ => live) (fun _ => Universal.finiteUpside_of_bounded bounded)
    bounded (mix.stationary n) pos]
  exact ⟨fun h => h n le_rfl, fun h _ _ => h⟩

theorem stationary_joint (live : s.Nonempty) (bounded : Panel.Bounded s eval)
    (mix : Mixes A) :
    Panel.Joint (.const s) eval (fun _ => A) ↔ ∃ c, 0 < c ∧ Supports s eval A c := by
  rw [(nested_iff (W := .const s) bounded (mix.stationary 0)).2]
  refine ⟨fun ⟨_, _, i, c, cp, h⟩ => ⟨c, cp, h i le_rfl⟩, ?_⟩
  rintro ⟨c, cp, h⟩
  exact ⟨fun _ => h.nonempty live, fun _ => Universal.finiteUpside_of_bounded bounded,
    0, c, cp, fun _ _ => h⟩

end Coverage

end Announcement

end Rati.LogicalInduction.Compact
