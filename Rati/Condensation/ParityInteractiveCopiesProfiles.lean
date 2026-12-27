/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesClasses

/-!
# Exactly how many genuinely different experiments are optimal?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Dialogue Rati.Learning Plan

/-- The conditional action laws available for every finite action
space. Inclusion means that every randomized rule can be matched. -/
abbrev Profile := (A : Type) → [Fintype A] → Set (Channel (Bool × Bool) A ℝ)

def profiles (n : Noise) (μ : Law Bool) : Set Profile :=
  {p | ∃ (S : Type) (_ : Fintype S) (s : World Bool Bool → S) (d : ℕ),
    Transcript d s ∧ maxExcess (raw n μ s) = value n ∧ p = (Dialogue.signal μ μ s).decisions}

def profile (μ : Law Bool) (r : Bool) (a : Plan) : Profile :=
  (Dialogue.signal μ μ (say r a)).decisions

variable {n : Noise} {μ : Law Bool} {r : Bool} (h : μ.p r = rate n)

include h

theorem profile_le {a b : Plan} :
    profile μ r a ≤ profile μ r b ↔ dominates b a := by
  rw [profile,profile,Channel.decisions_le,order_iff (h.trans_lt (rate_mem n).2)]

theorem profile_injective :
    Set.InjOn (profile μ r) (representatives n : Set Plan) := by
  intro a x b y e
  exact Plan.antisymmetric x y ((profile_le h).mp e.ge) ((profile_le h).mp e.le)

theorem profiles_eq :
    profiles n μ = profile μ r '' (representatives n : Set Plan) := by
  ext p
  constructor
  · rintro ⟨S,_,s,d,c,k,rfl⟩
    obtain ⟨a,l,u⟩ := (catalogue h).mp ((optimal_iff c).mp k)
    obtain ⟨b,t,v,w⟩ := representative l
    refine ⟨b,t,?_⟩
    have e : (Dialogue.signal μ μ s).decisions = profile μ r a :=
      Channel.decisions_eq.mpr ⟨signal_refine μ μ fun i j => (u i j).mp,
        signal_refine μ μ fun i j => (u i j).mpr⟩
    exact (le_antisymm ((profile_le h).mpr v) ((profile_le h).mpr w)).trans e.symm
  rintro ⟨a,x,rfl⟩
  have k := (mem_representatives.mp x).1
  have f := (catalogue (s := say r a) h).mpr ⟨a,k,fun _ _ => Iff.rfl⟩
  exact ⟨_,inferInstance,say r a,2,f.two,f.price,rfl⟩

theorem maximal_eq :
    {p | Maximal (· ∈ profiles n μ) p} =
      profile μ r '' (maximal (representatives n) : Set Plan) := by
  rw [profiles_eq h]
  ext p
  constructor
  · rintro ⟨⟨a,x,rfl⟩,l⟩
    refine ⟨a,Finset.mem_filter.mpr ⟨x,?_⟩,rfl⟩
    intro b y d
    have u := l ⟨b,y,rfl⟩ ((profile_le h).mpr d)
    exact Plan.antisymmetric y x d ((profile_le h).mp u)
  rintro ⟨a,m,rfl⟩
  obtain ⟨x,t⟩ := Finset.mem_filter.mp m
  refine ⟨⟨a,x,rfl⟩,?_⟩
  rintro _ ⟨b,y,rfl⟩ l
  exact le_of_eq (congrArg (profile μ r) (t b y ((profile_le h).mp l)))

theorem profile_count :
    (profiles n μ).ncard = classCount n ∧
      {p | Maximal (· ∈ profiles n μ) p}.ncard = maximalCount n := by
  have u : (maximal (representatives n) : Set Plan) ⊆ (representatives n : Set Plan) :=
    fun _ m => (Finset.mem_filter.mp m).1
  rw [maximal_eq h,profiles_eq h,(profile_injective h).ncard_image,
    ((profile_injective h).mono u).ncard_image,ncard_coe_finset,ncard_coe_finset]
  exact counts n

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
