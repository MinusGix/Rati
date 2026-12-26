/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskRows
import Rati.Condensation.PrivateMasks
import Rati.Condensation.SavingRefinement

/-!
# A uniform support bound for private masks on any finite pair
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E X U V A B S J : Type} [Fintype E] [Fintype U] [Fintype V]
  [Fintype A] [Fintype B] [Fintype J]
  {D Y T : Type} [Fintype D] [Fintype T]
  {μ : Law E} {ν : Law D} {x : Bool → E → X} {y : Bool → D → Y} {p : D → E}

/-- Give the independent encoder seed to the first reader as part
of its mask. Rearrange the two remaining, identically distributed draws. -/
def pack (w : E × (U × T) × U) : (E × (Bool → U)) × T :=
  ((w.1,fun i => if i then w.2.2 else w.2.1.1),w.2.1.2)

theorem pack_push (μ : Law E) (α : Law U) (τ : Law T) :
    (μ.prod ((α.prod τ).prod α)).Push
      ((μ.prod (piLaw (fun _ : Bool => α))).prod τ) pack := by
  rintro ⟨⟨w,u⟩,t⟩
  rw [mass,Finset.sum_eq_single (w,(u false,t),u true)]
  · have h : pack (w,(u false,t),u true) = ((w,u),t) := by
      have a : (fun i : Bool => if i then u true else u false) = u := by
        funext i
        cases i <;> rfl
      simp [pack,a]
    simp only [h,↓reduceIte,Law.prod_apply,piLaw_apply,Fintype.prod_bool]
    ring
  · rintro ⟨v,⟨a,b⟩,c⟩ _ ne
    apply ite_eq_right
    intro eq
    obtain ⟨e,rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl,hu⟩ := Prod.mk.inj e
    exact ne (Prod.ext rfl (Prod.ext (Prod.ext (congrFun hu false) rfl) (congrFun hu true)))
  simp

/-- Simulate the original fine observations, including any hidden
refinement used to choose the label. Each mask is independent. The
projection back to the experiment preserves all original readings. -/
theorem expose (push : ν.Push μ p) (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i))
    (same : info ν y ≤ info μ x) :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (α : Law U) (β : Law V)
      (q : E × U × V → D), (μ.prod (α.prod β)).Push ν q ∧
      (∀ w, reports x (p (q w)) = reports x w.1) ∧
      ∀ {S : Type} (s : D → S), objective (μ.prod (α.prod β)) (masked x) (s ∘ q) ≤
        objective ν y s := by
  have eq := same.antisymm (info_of_refinement push reads)
  rw [info_eq_totalCorrelation,info_eq_totalCorrelation] at eq
  obtain ⟨U,T,_,_,α,τ,draw,h,hit⟩ := (private_masks_iff push reads).mp eq
  let ρ := μ.prod ((α.prod τ).prod α)
  let q := draw ∘ pack
  have proj : ρ.Push ν q := (pack_push μ α τ).comp h.push
  have small (i) : Function.FactorsThrough (y i ∘ q) (masked x i) := by
    intro w v e
    apply h.reads i
    cases i <;> simp only [withMask,pack,masked,Function.comp_apply,Bool.false_eq_true,
      ite_false,ite_true,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq] at e ⊢
    · exact ⟨e.1,congrArg Prod.fst e.2⟩
    exact e
  refine ⟨_,_,inferInstance,inferInstance,_,_,q,proj,fun w =>
    Prod.ext (hit (pack w) false) (hit (pack w) true),fun {_} s => ?_⟩
  refine (objective_refinement proj small ?_ _).trans_eq (objective_pull proj y s)
  rw [info_masked]
  exact info_of_refinement push reads

/-- Preserve any finite list of expectations of the two coarse reports
and the shared label. This applies to all decodable records on every
information-preserving refinement of the source. -/
theorem reduce (push : ν.Push μ p) (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i))
    (same : info ν y ≤ info μ x) (s : D → S) (g : J → X × X → S → ℝ) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (α : Law A) (β : Law B)
      (t : E × A × B → S),
      Fintype.card A ≤ Fintype.card J + 3 ∧ Fintype.card B ≤ Fintype.card J + 3 ∧
      objective (μ.prod (α.prod β)) (masked x) t ≤ objective ν y s ∧
      ∀ j, (μ.prod (α.prod β)).p.expect (fun w => g j (reports x w.1) (t w)) =
        ν.p.expect (fun w => g j (reports x (p w)) (s w)) := by
  obtain ⟨U,V,_,_,α,β,q,h,hit,le⟩ := expose push reads same
  let a (j) (w : D) := g j (reports x (p w)) (s w)
  obtain ⟨A,B,_,_,τ,κ,e,f,m,n,r,c⟩ := both μ x α β (s ∘ q) (fun j => a j ∘ q)
  let z := Prod.map (id : E → E) (Prod.map e f)
  refine ⟨A,B,inferInstance,inferInstance,τ,κ,s ∘ q ∘ z,m,n,r.trans (le s),fun j => ?_⟩
  refine Eq.trans ?_ ((c j).trans (h.expect (a j)))
  apply ProbDist.expect_congr
  intro w
  simp [a,hit,z]

end Rati.Condensation.TwoReader.Private
