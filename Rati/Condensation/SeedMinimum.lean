/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Minimum
import Rati.Condensation.SmallSeed

/-!
# Independent randomness bounded by the number of readers

Pushing down the support first, then realizing the small extension
by an independent seed, bounds the seed size independently of the
base alphabet.
-/

noncomputable section
namespace Rati.Condensation
open Set

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {X : I → Type}
  (obs : (i : I) → E → X i) (μ : Law E)

/-- One seed value is enough in the degenerate case of no readers.
Otherwise this is the number of nonempty slots. -/
def seedBound (I : Type) [Fintype I] := 2 ^ Fintype.card I - 2 + 1

/-- A bounded model can be reproduced by drawing a small independent
seed after the world. The readers still observe only their reports. -/
theorem Law.seed_of_bounded {v} (h : v ∈ μ.boundedScores obs (supportBound E I)) :
    ∃ (K : Type) (_ : Fintype K) (κ : Law K) (Y : Finset I → Type)
      (a : (B : Finset I) → E × K → Y B),
      Fintype.card K ≤ seedBound I ∧ Decodes (fun i => obs i ∘ Prod.fst) a ∧
      (μ.prod κ).score a = v := by
  obtain ⟨F,inst,ρ,π,Y,a,card,push,d,rfl⟩ := h
  obtain ⟨K,inst',κ,read,law,same,bound⟩ := push.small_seed
  refine ⟨K,inst',κ,Y,fun B => a B ∘ read,?_,?_,funext (law.score a)⟩
  · unfold supportBound at card
    unfold seedBound
    omega
  have dec := d.pull read
  simp only [Function.comp_assoc] at dec
  rw [show π ∘ read = Prod.fst from funext same] at dec
  exact dec

/-- The seed bound is independent of the number of worlds. It works
even when one wants to keep *every* score at most a specified value. -/
theorem Law.seed_dominates {v} (h : v ∈ μ.attainableScores obs) :
    ∃ (K : Type) (_ : Fintype K) (κ : Law K) (Y : Finset I → Type)
      (a : (B : Finset I) → E × K → Y B),
      Fintype.card K ≤ seedBound I ∧ Decodes (fun i => obs i ∘ Prod.fst) a ∧
      (μ.prod κ).score a ≤ v := by
  obtain ⟨u,mem,le⟩ := μ.dominated obs h
  obtain ⟨K,inst,κ,Y,a,card,d,eq⟩ := μ.seed_of_bounded obs mem
  exact ⟨K,inst,κ,Y,a,card,d,eq.trans_le le⟩

theorem Law.seed_minimum :
    ∃ (K : Type) (_ : Fintype K) (κ : Law K) (Y : Finset I → Type)
      (a : (B : Finset I) → E × K → Y B),
      Fintype.card K ≤ seedBound I ∧ Decodes (fun i => obs i ∘ Prod.fst) a ∧
      overrun (μ.joint obs) ((μ.prod κ).score a) = μ.bestExcess obs := by
  obtain ⟨v,h,eq⟩ := μ.minOverrun_attained obs (μ.joint obs)
  obtain ⟨K,inst,κ,Y,a,card,d,rfl⟩ := μ.seed_of_bounded obs h
  exact ⟨K,inst,κ,Y,a,card,d,eq⟩

end Rati.Condensation
