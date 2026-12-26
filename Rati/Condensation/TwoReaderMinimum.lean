/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SeedMinimum
import Rati.Condensation.TwoReader

/-!
# The two-reader minimum on a fixed law

Two extra rows or three independent seed values suffice, with
raw private observations. The independent seed is hidden from
both readers.
-/

noncomputable section
namespace Rati.Condensation
open Set

namespace TwoReader
variable {E D X : Type} [Fintype E] [Fintype D] {Y : Finset Bool → Type}
  {μ : Law E} {ν : Law D} {π : D → E}
  {x : Bool → E → X} {a : (B : Finset Bool) → D → Y B}

/-- The empty block adds zero, and the other three blocks are exactly
the two-reader objective. -/
theorem overrun_eq (push : ν.Push μ π) (d : Decodes (fun i => x i ∘ π) a) :
    overrun (μ.joint x) (ν.score a) = worst ν (fun i => x i ∘ π) a := by
  have side (i : Bool) : ν.H (x i ∘ π) = μ.joint x {i} := by
    rw [push.H,Law.joint_singleton]
  rw [worst,push.joint,side,side]
  apply le_antisymm
  · rw [overrun_le_iff]
    intro A
    rw [← sub_le_iff_le_add']
    have hh : ∀ S : Finset Bool, S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = Finset.univ := by
      decide
    rcases hh A with rfl|rfl|rfl|rfl
    · have l := (push.joint x {false}).symm.trans_le (d.lower ν {false})
      have zero : ν.score a ∅ = 0 := by simp [Law.score,Rank.cost,touch]
      rw [zero,Law.joint_empty,sub_zero]
      exact le_max_of_le_left (le_max_of_le_left (sub_nonneg.mpr l))
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  have h (A) := sub_le_iff_le_add'.mpr ((overrun_le_iff (μ.joint x)).mp
    (le_refl (overrun (μ.joint x) (ν.score a))) A)
  exact max_le (max_le (h _) (h _)) (h _)

theorem best_le (push : ν.Push μ π) (d : Decodes (fun i => x i ∘ π) a) :
    μ.bestExcess x ≤ worst ν (fun i => x i ∘ π) a :=
  (d.bestExcess_le push).trans_eq (overrun_eq push d)

variable (μ x)

/-- Two extra worlds suffice. Private slots may be the raw reports. -/
theorem minimum :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (p : F → E) (S : Type) (s : F → S),
      Fintype.card F ≤ Fintype.card E + 2 ∧ ρ.Push μ p ∧
      Decodes (fun i => x i ∘ p) (raw (fun i => x i ∘ p) s) ∧
      worst ρ (fun i => x i ∘ p) (raw (fun i => x i ∘ p) s) = μ.bestExcess x := by
  obtain ⟨F,inst,ρ,p,Y,a,card,push,d,eq⟩ := μ.bestExcess_attained x
  rw [overrun_eq push d] at eq
  refine ⟨F,inst,ρ,p,_,a Finset.univ,by simpa [supportBound] using card,
    push,raw_decodes _ _,le_antisymm ?_ (best_le push (raw_decodes _ _))⟩
  rw [raw_worst]
  exact (lower ρ d).trans_eq eq

/-- Alternatively use one independent hidden seed with at most three
outcomes. The seed is available to the encoder, never to either reader. -/
theorem seed_minimum :
    ∃ (K : Type) (_ : Fintype K) (κ : Law K) (S : Type) (s : E × K → S),
      Fintype.card K ≤ 3 ∧
      Decodes (fun i => x i ∘ Prod.fst) (raw (fun i => x i ∘ Prod.fst) s) ∧
      worst (μ.prod κ) (fun i => x i ∘ Prod.fst) (raw (fun i => x i ∘ Prod.fst) s) =
        μ.bestExcess x := by
  obtain ⟨K,inst,κ,Y,a,card,d,eq⟩ := μ.seed_minimum x
  rw [overrun_eq (μ.prod_fst κ) d] at eq
  refine ⟨K,inst,κ,_,a Finset.univ,by simpa [seedBound] using card,
    raw_decodes _ _,le_antisymm ?_ (best_le (μ.prod_fst κ) (raw_decodes _ _))⟩
  rw [raw_worst]
  exact (lower _ d).trans_eq eq

end TwoReader

end Rati.Condensation
