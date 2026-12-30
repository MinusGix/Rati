/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainOpen

/-!
# What predetermined schedules can see

Replace each menu by all rational rows that satisfy all its rational
affine inequalities. Every finite path is unchanged. On menus bounded
coordinate by coordinate this gives a precise convexification theorem
relating a single predetermined trader to countably many adaptive ones.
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

open Mixtures (hull average bounded_average)

def halfspaces (A : Set (Φ → ℚ)) : Set (Φ → ℚ) :=
  {r | ∀ a b : Gamble Φ ℚ, (∀ p ∈ A, value b p ≤ value a p) → value b r ≤ value a r}

theorem subset_halfspaces : A ⊆ halfspaces A := fun _ hp _ _ h => h _ hp

theorem halfspaces_mono (le : A ⊆ halfspaces B) : halfspaces A ⊆ halfspaces B :=
  fun _ hr a b h => hr a b (fun _ hp => le hp a b h)

theorem halfspaces_idem : halfspaces (halfspaces A) = halfspaces A :=
  Set.Subset.antisymm (halfspaces_mono (Set.Subset.refl _)) subset_halfspaces

theorem halfspaces_full : (halfspaces A).Nonempty ↔ A.Nonempty := by
  refine ⟨?_, fun h => h.mono subset_halfspaces⟩
  rintro ⟨p, hp⟩
  by_contra empty
  have bad := hp (0, 0) (1, 0) fun r hr => (empty ⟨r, hr⟩).elim
  norm_num at bad

theorem hull_halfspaces : hull A id ⊆ halfspaces A := by
  rintro _ ⟨k, f, α, fit, dist, rfl⟩ a b h
  have each j : Universal.value (f j) b.2 - Universal.value (f j) a.2 ≤ a.1 - b.1 := by
    have le : b.1 + Universal.value (f j) b.2 ≤ a.1 + Universal.value (f j) a.2 :=
      h _ (fit j)
    linarith only [le]
  have le := bounded_average dist each
  rw [sum_congr rfl (fun j _ => mul_sub (α j) _ _), sum_sub_distrib] at le
  change b.1 + Universal.value (Mixtures.mean f α) b.2 ≤
    a.1 + Universal.value (Mixtures.mean f α) a.2
  rw [average, average]
  linarith only [le]

theorem halfspaces_mixes : Coverage.Mixes (halfspaces A) :=
  hull_halfspaces.trans halfspaces_idem.subset

theorem halfspaces_bounded (cap : Panel.Bounded A id) : Panel.Bounded (halfspaces A) id := by
  intro j
  obtain ⟨K, bound⟩ := cap j
  let g : Gamble Φ ℚ := (0, Finsupp.single j 1)
  have eq p : value g p = p j := by
    change 0 + Universal.value p (Finsupp.single j 1) = _
    rw [Universal.value_single, one_mul, zero_add]
  refine ⟨K, fun p hp => abs_le.mpr ⟨?_, ?_⟩⟩
  · simpa only [value_cash, eq, id_eq] using hp g (-K, 0) fun r hr => by
      rw [eq, value_cash]
      exact (abs_le.mp (bound r hr)).1
  simpa only [value_cash, eq, id_eq] using hp (K, 0) g fun r hr => by
    rw [eq, value_cash]
    exact (abs_le.mp (bound r hr)).2

theorem Path.halfspaces (path : Path W eval D n a) (sub : ∀ i ≥ n, E i ⊆ Chain.halfspaces (D i)) :
    Path W eval E n a := by
  induction path with
  | last sol cheap hit =>
    exact .last sol (fun _ hp => sub _ le_rfl hp _ _ cheap) hit
  | next sol cheap _ ih =>
    exact .next sol (fun _ hp => sub _ le_rfl hp _ _ cheap)
      (ih fun i le => sub i ((Nat.le_succ _).trans le))

theorem OpenLoop.transfer (ok : OpenLoop W eval D) (sub : ∀ i, D i ⊆ halfspaces (E i)) :
    OpenLoop W eval E := by
  obtain ⟨full, cap, n, c, pos, stop⟩ := test_of_open ok
  exact Test.openLoop ⟨fun i => halfspaces_full.mp ((full i).mono (sub i)), cap, n, c, pos,
    fun path => stop (path.halfspaces fun i _ => sub i)⟩

def convexify (D : ℕ → Set (Φ → ℚ)) (i : ℕ) := halfspaces (D i)

theorem halfspaces_iff : OpenLoop W eval D ↔ OpenLoop W eval (convexify D) :=
  ⟨fun ok => ok.transfer fun _ => subset_halfspaces.trans subset_halfspaces,
    fun ok => ok.transfer fun _ => Set.Subset.refl _⟩

theorem convexify_iff (bound : ∀ i ≥ n, Panel.Bounded (D i) id) :
    OpenLoop W eval D ↔ Panel.Joint W eval (convexify D) := by
  refine ⟨fun ok => ?_, fun ok => halfspaces_iff.mpr (open_of_joint ok)⟩
  have valid := halfspaces_iff.mp ok
  exact (test_of_open valid).joint (n := n)
    fun i le => halfspaces_mixes.clear (halfspaces_bounded (bound i le)) (valid.full i)

theorem fixed_attack (full : ∀ i, (D i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    Attack W eval D D ↔ ¬ OpenLoop W eval D := by
  refine ⟨fun h ok => ok.reject h, fun bad => ?_⟩
  exact attack_of_paths (n := 0) fun i _ c pos =>
    of_not_not fun safe => bad (Test.openLoop ⟨full, cap, i, c, pos, safe⟩)

end Chain

end Announcement

end Rati.LogicalInduction.Compact
