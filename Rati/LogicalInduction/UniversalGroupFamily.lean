/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdvice
import Rati.LogicalInduction.UniversalGroupWindows
import Rati.LogicalInduction.UniversalGroupBlind

/-!
# Which families can share a decoder?

Suppose the support law is fixed but hidden. For any collection of
nonempty laws, a common grouping is necessary and sufficient. Giving
a different natural number to the learner for each law cannot expand
the class of learnable families. The price field can be uncountable.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}

variable {C : Set (Set (Finset ℕ))} {ι : Type*}

/-- One observation policy and one decoder must serve all the laws. -/
def Shared (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (C : Set (Set (Finset ℕ))) : Prop :=
  ∃ observer : Probe ℕ R, observer.Valid ∧ ∃ D, Probe.Causal D ∧
    ∀ S ∈ C, observer.Decodes (stream R S) eval D

/-- A message selects a learner before the unknown target is chosen.
This weaker task only requires handling constant targets. -/
def WithAdvice (R ι : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (C : Set (Set (Finset ℕ))) : Prop :=
  ∃ L : ι → (ℕ → R) → Market ℕ R, (∀ a, Local (L a)) ∧
    ∀ S ∈ C, ∃ a, Learns S (L a)

theorem Shared.constants (share : Shared R C) :
    ∃ D : (ℕ → R) → Market ℕ R, Local D ∧ ∀ S ∈ C, Learns S D := by
  obtain ⟨probe, valid, _, causal, dec⟩ := share
  exact ⟨_, local_of_probe probe causal, fun _ mem _ safe =>
    (dec _ mem).2 _ safe _ (valid.accepts _)⟩

theorem Shared.advice [Nonempty ι] (share : Shared R C) : WithAdvice R ι C := by
  obtain ⟨D, loc, success⟩ := share.constants
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact ⟨fun _ => D, fun _ => loc, fun _ mem => ⟨a, success _ mem⟩⟩

variable [Archimedean R]

/-- The same sequence of finite initial segments works for every law.
Only the proof of safety depends on the law's individual overlap bound. -/
theorem Common.decodes (common : Common C) (live : ∀ S ∈ C, S.Nonempty) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ j, j < block j) ∧
      ∀ S ∈ C, (Refresh.coordinates R).Decodes (stream R S) eval (decode block) := by
  obtain ⟨block, mono, late, _, all⟩ := common.monotone_delay (fun _ => 0)
  refine ⟨block, mono, late, fun S mem => ?_⟩
  obtain ⟨_, overlap⟩ := all S mem
  exact Groups.decodes (live S mem) late overlap

theorem shared_iff : Shared R C ↔ (∀ S ∈ C, S.Nonempty) ∧ Common C := by
  constructor
  · intro share
    obtain ⟨D, loc, all⟩ := share.constants
    exact ⟨fun _ h => (constants_iff.mp ⟨D, loc, all _ h⟩).1, common_of_local loc all⟩
  rintro ⟨live, h⟩
  obtain ⟨_, _, late, all⟩ := h.decodes (R := R) live
  exact ⟨_, Refresh.valid R, _, causal late, all⟩

/-- **Countable advice is eliminable.** The conclusion recovers every
moving target under noise, even when the advised rules only learned
constant targets from direct local access. -/
theorem advice_iff [Countable ι] [Nonempty ι] : WithAdvice R ι C ↔ Shared R C := by
  refine ⟨?_, Shared.advice⟩
  rintro ⟨L, loc, all⟩
  refine shared_iff.mpr ⟨fun S h => ?_, common_of_advice L loc all⟩
  obtain ⟨a, learn⟩ := all S h
  exact (constants_iff.mp ⟨_, loc a, learn⟩).1

/-- Even with the promise of just one active interval, every countable
list of learners misses a single law. The hard target may still vary
with the learner. -/
theorem misses_interval [Countable ι] (L : ι → (ℕ → R) → Market ℕ R)
    (loc : ∀ a, Local (L a)) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
      ∀ a, ¬ Learns (oneBlock block) (L a) := by
  by_contra! all
  let C := {S | ∃ b : ℕ → ℕ, Monotone b ∧
    (∀ t, ∃ m, ∀ j, b j = t → j < m) ∧ S = oneBlock b}
  have cover : Common C := by
    apply common_of_advice L loc
    rintro _ ⟨b, mono, finite, rfl⟩
    exact all b mono finite
  have live : ∀ S ∈ C, S.Nonempty := by
    rintro _ ⟨b, _, _, rfl⟩
    exact ⟨_, full_oneBlock b 0⟩
  have shared : Shared R C := shared_iff.mpr ⟨live, cover⟩
  obtain ⟨D, localD, learn⟩ := shared.constants
  obtain ⟨block, mono, finite, bad⟩ := blind_failure localD
  exact bad (learn _ ⟨block, mono, finite, rfl⟩)

end Rati.LogicalInduction.Universal.Groups
