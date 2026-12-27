/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeBridge
import Rati.Condensation.CommonPart

/-!
# Exposing the common part before sampling

A state and its public label determine the same component of
the bipartite support. Condition on that common part using a
single independent seed. Within each component the two views
have no further common record, even on the enlarged space.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {Ω E J Z T X Q : Type} [Fintype Ω] [Fintype J] [Fintype E]
    {ν : Law Ω} {σ : Law J} {μ : Law E} {x : Ω → Z} {t : Ω → T} {q : Ω → Q}
    {p : J × E → Ω}

open Function

omit [Fintype Ω] in
theorem common (x : Ω → Z) (t : Ω → T) :
    ∃ c : Ω → Set Ω, FactorsThrough c x ∧ FactorsThrough c t ∧
      ∀ a : Ω → ℝ, FactorsThrough a x → FactorsThrough a t → FactorsThrough a c := by
  let o : Bool → Ω → Z ⊕ T := fun i w => if i then .inr (t w) else .inl (x w)
  refine ⟨part o Finset.univ,fun _ _ e => visible o _ (Finset.mem_univ false)
    (by simp [o,e]),fun _ _ e => visible o _ (Finset.mem_univ true) (by simp [o,e]),
    fun a h k => (universal o _ a).mpr ?_⟩
  intro i _ y z e
  cases i
  · exact h (by simpa [o] using e)
  exact k (by simpa [o] using e)

omit [Fintype E] [Fintype J] in
private theorem extend {x : J × E → Z} (b : FactorsThrough Prod.fst x) (j : J)
    {a : E → ℝ} (k : FactorsThrough a (fun e => x (j, e))) [DecidableEq J] :
    FactorsThrough (fun w : J × E => if w.1 = j then a w.2 else 0) x := by
  rintro ⟨u,y⟩ ⟨v,z⟩ h
  have i : u = v := b h
  subst v
  by_cases o : u = j
  · subst u
    simp [k h]
  simp [o]

structure Components (ν : Law Ω) (x : Ω → Z) (t : Ω → T)
    (σ : Law J) (μ : Law E) (p : J × E → Ω) : Prop where
  push : (σ.prod μ).Push ν p
  left : FactorsThrough Prod.fst (x ∘ p)
  right : FactorsThrough Prod.fst (t ∘ p)
  fibre : ∀ j, Joined (fun y => x (p (j,y))) (fun y => t (p (j,y)))

theorem components (ν : Law Ω) (x : Ω → Z) (t : Ω → T) :
    ∃ (J E : Type) (_ : Fintype J) (_ : Fintype E)
      (σ : Law J) (μ : Law E) (p : J × E → Ω), Components ν x t σ μ p := by
  classical
  obtain ⟨c,h,l,d⟩ := common x t
  obtain ⟨σ,r⟩ := ν.to_range c
  obtain ⟨E,i,μ,p,g,z⟩ := r.independent_seed
  have eq (u v) : c (p u) = c (p v) ↔ u.1 = v.1 := by
    rw [← z u,← z v]
    exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  have a : FactorsThrough Prod.fst (x ∘ p) := fun u v e => (eq u v).mp (h e)
  have b : FactorsThrough Prod.fst (t ∘ p) := fun u v e => (eq u v).mp (l e)
  refine ⟨_,_,_,_,σ,μ,p,g,a,b,?_⟩
  intro j f u v y y'
  let F := fun w : range c × E => if w.1 = j then f w.2 else 0
  have m : FactorsThrough F (x ∘ p) := extend a j u
  have n : FactorsThrough F (t ∘ p) := extend b j v
  have e : FactorsThrough F p := fun _ _ r => m (congrArg x r)
  obtain ⟨B,H⟩ := (factorsThrough_iff F).mp e
  have Z {A : Type} (w : Ω → A) (k : FactorsThrough F (w ∘ p)) : FactorsThrough B w := by
    rintro s t h
    obtain ⟨u,rfl⟩ := g.surjective s
    obtain ⟨v,rfl⟩ := g.surjective t
    exact (congrFun H u).symm.trans ((k h).trans (congrFun H v))
  have C := d B (Z x m) (Z t n) ((eq (j,y) (j,y')).mpr rfl)
  simpa [F] using (congrFun H (j,y)).trans (C.trans (congrFun H (j,y')).symm)

end Rati.Condensation.Law.Marginal.Tape
