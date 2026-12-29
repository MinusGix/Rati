/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.SparseDecision
import Rati.Condensation.ShuffleTests
import Rati.Condensation.WordCover

/-!
# Removing randomization from a finite forecast

A family of m losses has a common best answer at each input.
Replace the random choice on the exceptional inputs by these
answers. At most m such inputs need a separate announcement.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Rati.Learning Function Finset

variable {E X B J : Type} [Fintype E] [Fintype X] [Finite B] [Fintype J]
    {μ : Law X} {ν : Law E} {x : E → X}

theorem Push.deterministic_decision (p : ν.Push μ x) (s : E → B)
    (d : J → X → B → ℝ) (best : X → B) (h : ∀ i a b, d i a (best a) ≤ d i a b) :
    ∃ f : X → B, μ.H f ≤ ν.H s + log (Fintype.card J + 1 : ℝ) ∧
      ∀ i, μ.p.expect (fun a => d i a (f a)) ≤ ν.p.expect (fun w => d i (x w) (s w)) := by
  classical
  obtain ⟨L,_,ρ,y,u,c,r,e,eq⟩ := p.sparse_decision s d
  choose g hg using r.surjective
  have inj : Injective g := LeftInverse.injective hg
  let extra := (univ.image g)ᶜ
  let M := extra.image y
  have small : M.card ≤ Fintype.card J := by
    apply (card_image_le (s:=extra) (f:=y)).trans
    unfold extra
    rw [card_compl,card_image_of_injective _ inj,card_univ]
    omega
  let tag (a : X) : Option M := if h : a ∈ M then some ⟨a,h⟩ else none
  let f (a : X) := if a ∈ M then best a else u (g a)
  have same (i : L) : f (y i) = if y i ∈ M then best (y i) else u i := by
    by_cases hi : y i ∈ M
    · simp [f,hi]
    have hy : i ∉ extra := fun H => hi (mem_image_of_mem y H)
    have inside : i ∈ univ.image g := by simpa [extra] using hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp inside
    simp [f,hg]
  refine ⟨f,?_,fun j => ?_⟩
  · have via : FactorsThrough (f ∘ y) (fun i => (u i,tag (y i))) := by
      intro i l a
      obtain ⟨hu,ht⟩ := Prod.mk.inj a
      simp only [Function.comp_apply,same]
      by_cases hi : y i ∈ M
      · by_cases hl : y l ∈ M
        · have eq' : y i = y l := by simpa [tag,hi,hl] using ht
          rw [eq',hu]
        simp [tag,hi,hl] at ht
      by_cases hl : y l ∈ M
      · simp [tag,hi,hl] at ht
      simp [hi,hl,hu]
    rw [← r.H f]
    refine (ρ.H_mono via).trans ((ρ.H_pair_le u (tag ∘ y)).trans
      (add_le_add e ((ρ.H_card _).trans ?_)))
    rw [Fintype.card_option,Fintype.card_coe]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right small 1)
  · rw [← eq j,ProbDist.expect,← r.expect (fun a => d j a (f a))]
    apply ρ.p.expect_mono
    intro i
    rw [same]
    split
    · exact h _ _ _
    exact le_rfl

end Rati.Condensation.Law
