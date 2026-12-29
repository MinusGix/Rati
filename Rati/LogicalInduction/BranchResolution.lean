/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchMaskCost
import Rati.LogicalInduction.BranchThinning
import Rati.LogicalInduction.BranchScheduled

/-!
# Exact resolution for a time-varying display

On one side, a single causal pair of rules makes unbounded profit on
every compatible market. On the other, one online display conceals an
unrestricted safe market on every path. The hidden market may use the
entire path. The display itself may only use the public prefix.

In particular, if a causal response can rule out all compatible safe
prices, another causal response with a single causal trader suffices.
-/

namespace Rati.LogicalInduction.Branching.Display

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S T : ℕ → R} {D : Rule R} {F : (ℕ → R) → Path} {P : Market Unit R}
  {x y : Path} {L i j n : ℕ} {w : R} {δ : ℕ → R} {a : ℕ → ℕ} {s : Set ℕ}

/-- A prefix-based display admitting a safe completion on *each* path.
The completions need not agree across paths. -/
def Conceals (δ : ℕ → R) : Prop :=
  ∃ D : Rule R, Online D ∧ ∀ x, ∃ P, Matches δ (D x) P ∧
    IsLogicalInductorStream (stream R x) payoff Set.univ P

/-- A causal choice of future evidence under which even a trader with
hindsight could always exploit. No common strategy is assumed. -/
def RulesOut (δ : ℕ → R) : Prop :=
  ∃ F : (ℕ → R) → Path, Causal F ∧ ∀ S P, Matches δ S P →
    ¬ IsLogicalInductorStream (stream R (F S)) payoff Set.univ P

theorem ForcesAt.rulesOut (force : ForcesAt δ) : RulesOut δ := by
  obtain ⟨_, F, H, act, _, win⟩ := force
  exact ⟨F, act, fun S P ok safe => safe (H S) trivial (win S P ok)⟩

theorem Conceals.allows (hide : Conceals δ) (act : Causal F) :
    ∃ S P, Matches δ S P ∧ IsLogicalInductorStream (stream R (F S)) payoff Set.univ P := by
  obtain ⟨D, obs, hidden⟩ := hide
  obtain ⟨x, eq, _⟩ := play obs act
  obtain ⟨P, close, safe⟩ := hidden x
  exact ⟨D x, P, close, by rwa [← eq]⟩

theorem Conceals.possible (hide : Conceals δ) : ¬ RulesOut δ := by
  rintro ⟨F, act, bad⟩
  obtain ⟨S, P, close, safe⟩ := hide.allows act
  exact bad S P close safe

theorem FiniteGaps.conceals [Archimedean R] (finite : FiniteGaps δ)
    (nn : ∀ i, 0 ≤ δ i) : Conceals δ :=
  ⟨Mask.tape δ, Mask.online δ, fun x =>
    ⟨Mask.clipped δ x, Mask.compatible nn x, Mask.hides finite x⟩⟩

theorem force_of_infinite (nn : ∀ i, 0 ≤ δ i) (h : ¬ FiniteGaps δ) : ForcesAt δ := by
  obtain ⟨_, ok⟩ := schedule_of_not_finiteGaps h
  exact forces_of_schedule nn ok

/-- Only the gaps on a suitably separated selection count. -/
theorem forcesAt_iff [Archimedean R] (nn : ∀ i, 0 ≤ δ i) :
    ForcesAt δ ↔ ¬ FiniteGaps δ :=
  ⟨fun force finite => (finite.conceals nn).possible force.rulesOut, force_of_infinite nn⟩

/-- Every successful attack can be replaced by trading on a public
schedule with one unsettled position at a time. -/
theorem schedule_iff [Archimedean R] (nn : ∀ i, 0 ≤ δ i) :
    ForcesAt δ ↔ ∃ a, Schedule δ a :=
  ⟨fun h => schedule_of_not_finiteGaps ((forcesAt_iff nn).mp h),
    fun ⟨_, ok⟩ => forces_of_schedule nn ok⟩

theorem conceals_iff [Archimedean R] (nn : ∀ i, 0 ≤ δ i) :
    Conceals δ ↔ FiniteGaps δ := by
  refine ⟨fun hide => ?_, fun h => h.conceals nn⟩
  by_contra h
  exact hide.possible (force_of_infinite nn h).rulesOut

/-- For the ability to prevent safe completions, requiring a common
causal trading rule in addition to a causal response costs nothing. -/
theorem causal_iff [Archimedean R] (nn : ∀ i, 0 ≤ δ i) :
    ForcesAt δ ↔ RulesOut δ := by
  rw [forcesAt_iff nn, ← conceals_iff nn]
  exact ⟨fun h => (force_of_infinite nn (mt (conceals_iff nn).mpr h)).rulesOut,
    fun bad hide => hide.possible bad⟩

end Rati.LogicalInduction.Branching.Display
