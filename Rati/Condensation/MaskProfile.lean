/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskGrid

/-!
# Exact recovery of the small experiments from the compact image
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E X U V S J A : Type} [Fintype E] [Fintype U] [Fintype V] [Fintype J]
  (μ : Law E) (x : Bool → E → X) (loss : J → X × X → A → ℝ)

/-- Observable performance of a deterministic encoder with small
private masks and a decoder using only the common message. -/
def Small (v : ℝ) (t : J → ℝ) : Prop :=
  ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (α : Law U) (β : Law V)
    (S : Type) (s : E × U × V → S) (d : S → A),
    Fintype.card U ≤ Fintype.card J + 3 ∧ Fintype.card V ≤ Fintype.card J + 3 ∧
    objective (μ.prod (α.prod β)) (masked x) s = v ∧
    ∀ j, (μ.prod (α.prod β)).p.expect
      (fun w => loss j (reports x w.1) (d (s w))) = t j

theorem recode {D T : Type} [Fintype D] (ρ : Law D) (y : Bool → D → X)
    {r : D → S} {u : D → T} (same : ∀ a b, r a = r b ↔ u a = u b) :
    objective ρ y r = objective ρ y u := by
  have side (i) : ρ.given r (y i) = ρ.given u (y i) := by
    unfold given
    exact congrArg₂ (· - ·) (ρ.H_congr (by simp [same])) rfl
  rw [objective,objective,side,side,ρ.H_congr same]

variable {μ x loss} {v : ℝ} {t : J → ℝ}

variable {D : Type} [Fintype D] {ρ : Law D} {p : D → E}

theorem Small.profile_on (hp : Function.Injective p)
    (h : Small ρ (fun i => x i ∘ p) loss v t) :
    (v, t) ∈ profilesAt (ρ.mass p) x loss := by
  obtain ⟨U,V,_,_,α,β,S,s,d,l,r,b,k⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card U ≤ Fintype.card (Key J) by simpa [Key] using l)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Key J) by simpa [Key] using r)
  let := (ρ.prod (α.prod β)).nonempty
  let z : D × U × V ↪ Grid E J := ⟨place p e f,
    (Function.Embedding.prodMap (⟨p,hp⟩ : D ↪ E) (e.prodMap f)).injective⟩
  let name : S → A × Grid E J := fun i => (d i,z (Function.invFun s i))
  let c : Plan E J A := name ∘ s ∘ Function.invFun z
  have eq (w) : c (z w) = name (s w) := congrArg (name ∘ s)
    (Function.leftInverse_invFun z.injective w)
  have cells (a b) : (c ∘ z) a = (c ∘ z) b ↔ s a = s b := by
    simp only [Function.comp_apply,eq]
    refine ⟨fun q => ?_,congrArg name⟩
    have u := congrArg s (z.injective (congrArg Prod.snd q))
    exact (Function.invFun_eq ⟨a,rfl⟩).symm.trans
      (u.trans (Function.invFun_eq ⟨b,rfl⟩))
  refine mem_iUnion.mpr ⟨c,(α.mass e,β.mass f),⟨Seed.in_weights α e,Seed.in_weights β f⟩,?_⟩
  rw [profile_eq]
  refine Prod.ext ((recode _ _ cells).trans b) (funext fun j => ?_)
  refine Eq.trans ?_ (k j)
  apply ProbDist.expect_congr
  intro w
  exact congrArg (loss j (reports x (p w.1))) (congrArg Prod.fst (eq w))

theorem Small.profile (h : Small μ x loss v t) : (v, t) ∈ profiles μ x loss :=
  Small.profile_on Function.injective_id h

/-- Every plan survives splitting the source into hidden positions.
Only the mask supports need to be embedded. -/
theorem small_of_profile (h : (v, t) ∈ profilesAt (ρ.mass p) x loss) :
    Small ρ (fun i => x i ∘ p) loss v t := by
  obtain ⟨c,⟨u,w⟩,⟨hu,hw⟩,eq⟩ := mem_iUnion.mp h
  obtain ⟨U,_,α,e,rfl⟩ := Seed.support hu
  obtain ⟨V,_,β,f,rfl⟩ := Seed.support hw
  rw [profile_eq] at eq
  exact ⟨U,V,inferInstance,inferInstance,α,β,_,c ∘ place p e f,Prod.fst,
    by simpa [Key] using Fintype.card_le_of_injective e e.injective,
    by simpa [Key] using Fintype.card_le_of_injective f f.injective,
    (Prod.mk.inj eq).1,fun j => congrFun (Prod.mk.inj eq).2 j⟩

/-- Every point of the compact image comes from a finite experiment
on positive supports. Zero weights at its boundary are harmless. -/
theorem small_iff : Small μ x loss v t ↔ (v, t) ∈ profiles μ x loss :=
  ⟨Small.profile,fun h => small_of_profile (p := id) (x := x) h⟩

end Rati.Condensation.TwoReader.Private
