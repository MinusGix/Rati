/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementUnitCriterion

/-!
# Exact agreement on bounded payoffs

When claims have lower bounds, the unit stake can be defended
on a date exactly when every finite list of prices can match all
live payoffs simultaneously. The market may still have to choose
a different row for each finite list.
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

def Matches (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  ∀ F : Finset Φ, ∃ p ∈ A, ∀ w ∈ s, ∀ j ∈ F, eval w j = p j

theorem Matches.exact (h : Matches s eval A) : Exact s eval A := by
  classical
  intro F _
  obtain ⟨p, fit, ok⟩ := h (F.biUnion Finsupp.support)
  exact ⟨p, fit, fun q hq w hw => Universal.value_congr
    fun j hj => (ok w hw j (mem_biUnion.mpr ⟨q, hq, hj⟩)).symm⟩

theorem matches_iff (low : ∀ j, ∃ b, ∀ w ∈ s, b ≤ eval w j) :
    Exact s eval A ↔ Matches s eval A := by
  classical
  refine ⟨fun ok F => ?_, Matches.exact⟩
  let e (j : Φ) : Portfolio Φ ℚ := Finsupp.single j 1
  have floor (q) (hq : q ∈ F.image e) : Floor s eval q := by
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    simpa [Floor, e] using low j
  obtain ⟨p, fit, pass⟩ := ok _ floor
  exact ⟨p, fit, fun w hw j hj => by
    simpa [e] using (pass _ (mem_image_of_mem e hj) w hw).symm⟩

theorem profile_iff {v} (hv : v ∈ s) :
    Matches s eval A ↔ (∀ w ∈ s, eval w = eval v) ∧ eval v ∈ Game.hull A := by
  constructor
  · intro ok
    constructor
    · intro w hw
      funext j
      obtain ⟨p, _, fit⟩ := ok {j}
      exact (fit w hw _ (mem_singleton_self j)).trans (fit v hv _ (mem_singleton_self j)).symm
    intro F
    obtain ⟨p, hp, pass⟩ := ok F
    exact ⟨p, hp, pass v hv⟩
  rintro ⟨same, all⟩ F
  obtain ⟨p, hp, agrees⟩ := all F
  exact ⟨p, hp, fun w hw j hj => by rw [same w hw]; exact agrees j hj⟩

theorem fixed_profile (unit : ∀ w ∈ s, eval w ∈ box Φ) :
    Exact s eval (box Φ) ↔ ∀ v ∈ s, ∀ w ∈ s, eval v = eval w := by
  rw [matches_iff (fun j => ⟨0, fun w hw => (unit w hw j).1⟩)]
  constructor
  · exact fun ok v hv w hw => (profile_iff hw).mp ok |>.1 v hv
  intro same
  by_cases live : s.Nonempty
  · obtain ⟨v, hv⟩ := live
    exact (profile_iff hv).mpr ⟨fun w hw => same w hw v hv, Game.subset_hull (unit v hv)⟩
  exact fun _ => ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun w hw => (live ⟨w, hw⟩).elim⟩

theorem box_iff (unit : ∀ w ∈ W.atDay n, eval w ∈ box Φ) :
    (¬ Wins W eval (fun _ => box Φ) n (1, 0)) ↔
      ∀ v ∈ W.atDay n, ∀ w ∈ W.atDay n, eval v = eval w := by
  rw [unit_iff]
  refine ⟨fun h => (fixed_profile unit).mp (h _ le_rfl), fun same i le => ?_⟩
  exact (fixed_profile (fun w hw => unit w (W.anti le hw))).mpr
    fun v hv w hw => same _ (W.anti le hv) _ (W.anti le hw)

end UnitStake

end Announcement

end Rati.LogicalInduction.Compact
