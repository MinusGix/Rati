/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskMoments
import Rati.Condensation.RandomizedLabel

/-!
# Compress either independent private mask
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E X U V A B S J : Type} [Fintype E] [Fintype U] [Fintype V]
  [Fintype A] [Fintype B] [Fintype J]

/-- Map each coordinate of two independent draws. -/
theorem prod_push {α : Law U} {β : Law V} {τ : Law A} {κ : Law B}
    {e : U → A} {f : V → B} (h : α.Push τ e) (k : β.Push κ f) :
    (α.prod β).Push (τ.prod κ) (Prod.map e f) := by
  intro z
  rw [prod_mass,h,k]
  rfl

/-- A replacement mask need only name a subset of the old outcomes.
The tests can be arbitrary real functions on the original product.
They may in particular inspect both reports and the actual message. -/
theorem left (μ : Law E) (x : Bool → E → X) (α : Law U) (β : Law V)
    (s : E × U × V → S) (g : J → E × U × V → ℝ) :
    ∃ (A : Type) (_ : Fintype A) (τ : Law A) (e : A → U),
      let z := Prod.map (id : E → E) (Prod.map e (id : V → V))
      Fintype.card A ≤ Fintype.card J + 3 ∧
      objective (μ.prod (τ.prod β)) (masked x) (s ∘ z) ≤
        objective (μ.prod (α.prod β)) (masked x) s ∧
      ∀ j, (μ.prod (τ.prod β)).p.expect (g j ∘ z) = (μ.prod (α.prod β)).p.expect (g j) := by
  let ρ := μ.prod (α.prod β)
  let y := masked (U := U) (V := V) x
  let a := ρ.charge s (y false)
  let b := ρ.charge s (y true)
  let c := ρ.charge (y true) s
  obtain ⟨A,_,τ,e,size,ha,hb,hc,keep⟩ :=
    select α (row μ β a) (row μ β b) (row μ β c) (fun j => row μ β (g j))
  let z := Prod.map (id : E → E) (Prod.map e (id : V → V))
  let ν := μ.prod (τ.prod β)
  have change (f : E × U × V → ℝ) :
      ν.p.expect (f ∘ z) = τ.p.expect (row μ β f ∘ e) := rows μ τ β _
  have compare (f : E × U × V → ℝ)
      (h : τ.p.expect (row μ β f ∘ e) ≤ α.p.expect (row μ β f)) :
      ν.p.expect (f ∘ z) ≤ ρ.p.expect f :=
    (change f).trans_le (h.trans_eq (rows μ α β f).symm)
  refine ⟨A,inferInstance,τ,e,size,?_,fun j =>
    (change _).trans ((keep j).trans (rows μ α β _).symm)⟩
  refine objective_le z s ?_ ?_ ?_ (compare a ha.le) (compare b hb.le) (compare c hc)
  · intro i w v k
    cases i <;> simp only [masked,Bool.false_eq_true,ite_false,ite_true,
      Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,z,Function.comp_apply] at k ⊢
    · exact ⟨k.1,congrArg e k.2⟩
    exact k
  · let t : E × V → X × (U ⊕ V) := fun w => (x true w.1,Sum.inr w.2)
    exact ((prod_push μ.push_id (τ.prod_snd β)).H t).trans
      ((prod_push μ.push_id (α.prod_snd β)).H t).symm
  rw [info_masked,info_masked]

def flip (w : E × U × V) := (w.1,w.2.swap)

theorem flip_push (μ : Law E) (α : Law U) (β : Law V) :
    (μ.prod (β.prod α)).Push (μ.prod (α.prod β)) flip :=
  prod_push μ.push_id (α.prod_swap β)

theorem flip_objective (μ : Law E) (x : Bool → E → X) (α : Law U) (β : Law V)
    (s : E × U × V → S) :
    objective (μ.prod (β.prod α)) (masked (fun i => x (!i))) (s ∘ flip) =
      objective (μ.prod (α.prod β)) (masked x) s := by
  let ν := μ.prod (β.prod α)
  let y := masked (U := U) (V := V) x
  let r := masked (U := V) (V := U) (fun i => x (!i))
  have a (i) : ν.given (s ∘ flip) (r i) = (μ.prod (α.prod β)).given s (y (!i)) := by
    rw [← (flip_push μ α β).given]
    apply ν.given_congr
    cases i <;> simp [r,y,masked,flip]
  have k : info μ (fun i => x (!i)) = info μ x := by
    rw [info,info,joint_reports,joint_reports,
      μ.H_congr (f := reports (fun i => x (!i))) (g := reports x) (by simp [reports,and_comm])]
    simp [add_comm]
  rw [objective,objective,info_masked,info_masked,k,(flip_push μ α β).H]
  change max (max (ν.given (s ∘ flip) (r false)) (ν.given (s ∘ flip) (r true))) _ = _
  rw [a,a]
  simp only [Bool.not_false,Bool.not_true,y,max_comm]
  ring_nf

/-- Three outcomes per reader suffice, plus one per prescribed
expectation. Keep the encoder on the retained outcomes. -/
theorem both (μ : Law E) (x : Bool → E → X) (α : Law U) (β : Law V)
    (s : E × U × V → S) (g : J → E × U × V → ℝ) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (τ : Law A) (κ : Law B)
      (e : A → U) (f : B → V),
      let z := Prod.map (id : E → E) (Prod.map e f)
      Fintype.card A ≤ Fintype.card J + 3 ∧ Fintype.card B ≤ Fintype.card J + 3 ∧
      objective (μ.prod (τ.prod κ)) (masked x) (s ∘ z) ≤
        objective (μ.prod (α.prod β)) (masked x) s ∧
      ∀ j, (μ.prod (τ.prod κ)).p.expect (g j ∘ z) = (μ.prod (α.prod β)).p.expect (g j) := by
  obtain ⟨A,_,τ,e,na,ca,ga⟩ := left μ x α β s g
  let l := Prod.map (id : E → E) (Prod.map e (id : V → V))
  obtain ⟨B,_,κ,f,nb,cb,gb⟩ :=
    left μ (fun i => x (!i)) β τ (s ∘ l ∘ flip) (fun j => g j ∘ l ∘ flip)
  refine ⟨A,B,inferInstance,inferInstance,τ,κ,e,f,na,nb,?_,?_⟩
  · rw [← flip_objective μ x τ κ]
    exact cb.trans ((flip_objective μ x τ β (s ∘ l)).trans_le ca)
  intro j
  refine ((flip_push μ τ κ).expect (g j ∘ Prod.map id (Prod.map e f))).symm.trans ?_
  exact (gb j).trans (((flip_push μ τ β).expect (g j ∘ l)).trans (ga j))

end Rati.Condensation.TwoReader.Private
