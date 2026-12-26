/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlLabellingClosed
public import Rati.Physics.ControlClosedCompute
public import Rati.Physics.ControlProgram

/-!
# Finite recovery of the responses common to all register descriptions

Compare only bounded prefixes of actual histories. Counting failures
gives the exact answer without searching through systems of permutations.
The candidate list contains at most one profile per original register value.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

open Labelling

variable {M S : Type} (F : ClosedSystem M S) [Fintype M] [Fintype S] [DecidableEq S]

/-- Number of pairs (context, register value) failing the target before
the cutoff. Each pair can contribute at most once. -/
def prefixFailures (f : S → ℕ → S) (N : ℕ) : ℕ :=
  ∑ s, (Finset.univ.filter fun m => ¬∀ n : Fin N, F.run n.val m s = f s n.val).card

/-- Use any certified cutoff. -/
theorem assured_iff_bounded (f : S → ℕ → S) (N : ℕ)
    (enough : ∀ m s, (∀ n, F.run n m s = f s n) ↔ ∀ n < N, F.run n m s = f s n) :
    f ∈ F.assuredProfiles ↔ F.prefixFailures f N < Fintype.card M := by
  classical
  rw [assuredProfiles, forced_iff_misses, misses, prefixFailures]
  refine iff_of_eq (congrArg (· < Fintype.card M) (Finset.sum_congr rfl fun s _ => ?_))
  apply congrArg Finset.card
  refine Finset.filter_congr fun m _ => not_congr ?_
  rw [funext_iff]
  change (∀ n, F.run n m s = f s n) ↔ _
  rw [enough m s]
  exact ⟨fun h n => h _ n.isLt, fun h n hn => h ⟨n, hn⟩⟩

/-- Check a proposed law of the external system at all times. -/
theorem assured_law_iff (g : S → S) :
    (fun s n => history g s n) ∈ F.assuredProfiles ↔
      F.prefixFailures (fun s n => history g s n)
        (Fintype.card (M × S) + Fintype.card S - 1) < Fintype.card M :=
  F.assured_iff_bounded _ _ (fun m s => EditAction.agrees_iff F.step Prod.snd g (m, s) s)

/-- These are names for profiles in the original chart. A different
name can be needed to implement the same profile in another chart. -/
def assuredSeeds : Finset M := Finset.univ.filter fun m =>
  F.prefixFailures (F.profile m) (Fintype.card (M × S) - 1) < Fintype.card M

theorem mem_assuredSeeds (m : M) :
    m ∈ F.assuredSeeds ↔ F.profile m ∈ F.assuredProfiles := by
  rw [assuredSeeds, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact (F.assured_iff_bounded _ _ (fun k s =>
    history_equal_iff F.step Prod.snd (k, s) (m, s))).symm

theorem assuredProfiles_eq : F.assuredProfiles = F.profile '' ↑F.assuredSeeds := by
  ext f
  constructor
  · intro ok
    obtain ⟨m, hit⟩ := ok (fun _ => Equiv.refl _)
    have same : F.profile m = f := funext hit
    exact ⟨m, (F.mem_assuredSeeds _).mpr (same.symm ▸ ok), same⟩
  · rintro ⟨m, hm, rfl⟩
    exact (F.mem_assuredSeeds _).mp hm

theorem assured_split_iff (d : S → S → S) :
    (F.trajectories ↑F.assuredSeeds).Split d ↔ (assured F.profile).Split d := by
  let q (m : (↑F.assuredSeeds : Set M)) : F.assuredProfiles :=
    ⟨F.profile m.val, (F.mem_assuredSeeds m.val).mp m.property⟩
  have onto : Function.Surjective q := by
    rintro ⟨f, hf⟩
    rw [assuredProfiles_eq] at hf
    obtain ⟨m, hm, rfl⟩ := hf
    exact ⟨⟨m, hm⟩, rfl⟩
  exact ControlFamily.split_iff_of_surjective q onto (fun _ => rfl) d

/-- Plug the recovered menu into the general factor and compatibility
search, including the cases of an empty or singleton menu. -/
def assuredTest : (assured F.profile).Test :=
  ⟨fun d => F.checkHistory d ↑F.assuredSeeds,
    fun d => (F.checkHistory_iff d ↑F.assuredSeeds).trans (F.assured_split_iff d)⟩

end Rati.Physics.Embedded.ClosedSystem
