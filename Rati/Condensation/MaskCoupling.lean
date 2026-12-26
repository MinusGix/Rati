/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskReduction
import Rati.Condensation.ReferenceEntropy

/-!
# Two independent draws from a common small law
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E X U V A B S J : Type} [Fintype E] [Fintype U] [Fintype V]
  [Fintype A] [Fintype B] [Fintype J]

/-- Two laws with m and n outcomes can both be read off one law with
at most m+n−1 outcomes. Each reader will get its own independent draw. -/
theorem couple (α : Law U) (β : Law V) :
    ∃ (K : Type) (_ : Fintype K) (γ : Law K) (a : K → U) (b : K → V),
      Fintype.card K + 1 ≤ Fintype.card U + Fintype.card V ∧
      γ.Push α a ∧ γ.Push β b := by
  classical
  obtain ⟨z⟩ := β.nonempty
  let L := {v : V // v ≠ z}
  let test (j : L) (w : U × V) : ℝ := if w.2 = j.1 then 1 else 0
  obtain ⟨K,_,γ,e,size,h,keep,_⟩ := (α.prod_fst β).thin test (fun _ => 0)
  let b := Prod.snd ∘ e
  have hit (j : V) (ne : j ≠ z) : γ.mass b j = β.p j := by
    rw [← α.prod_snd β j]
    simpa [mass,ProbDist.expect,test,b,mul_ite] using keep ⟨j,ne⟩
  refine ⟨K,inferInstance,γ,Prod.fst ∘ e,b,?_,h,?_⟩
  · have lt : Fintype.card L < Fintype.card V :=
      Fintype.card_subtype_lt (x := z) (by simp)
    omega
  have total : ∑ j, (γ.mass b j - β.p j) = 0 := by
    rw [Finset.sum_sub_distrib,γ.mass_sum,β.p.sum_eq_one,sub_self]
  rw [Finset.sum_eq_single z (fun j _ ne => sub_eq_zero.mpr (hit j ne)) (by simp)] at total
  intro j
  rcases eq_or_ne j z with rfl|ne
  · exact sub_eq_zero.mp total
  exact hit j ne

variable {K : Type} [Fintype K] {α : Law U} {β : Law V} {γ : Law K}
  {a : K → U} {b : K → V}

/-- Independently draw twice from the common law. The old label and
all its tests have the original law. -/
theorem common (h : γ.Push α a) (k : γ.Push β b)
    (μ : Law E) (x : Bool → E → X) (s : E × U × V → S) :
    let q := Prod.map (id : E → E) (Prod.map a b)
    (μ.prod (γ.prod γ)).Push (μ.prod (α.prod β)) q ∧
    objective (μ.prod (γ.prod γ)) (masked x) (s ∘ q) ≤
      objective (μ.prod (α.prod β)) (masked x) s := by
  let q := Prod.map (id : E → E) (Prod.map a b)
  have push := prod_push μ.push_id (prod_push h k)
  refine ⟨push,?_⟩
  have small (i) : Function.FactorsThrough (masked x i ∘ q) (masked x i) := by
    intro w v eq
    cases i <;> simp only [masked,Bool.false_eq_true,ite_false,ite_true,
      Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,q,Function.comp_apply] at eq ⊢
    · exact ⟨eq.1,congrArg a eq.2⟩
    exact ⟨eq.1,congrArg b eq.2⟩
  exact (objective_refinement push small (by rw [info_masked,info_masked]) _).trans_eq
    (objective_pull push _ s)

/-- A common law at most twice as large, less one, suffices even when
the original experiment did not present the refinement as private masks. -/
theorem reduce_common {D Y : Type} [Fintype D] {μ : Law E} {ν : Law D}
    {x : Bool → E → X} {y : Bool → D → Y} {p : D → E}
    (push : ν.Push μ p) (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i))
    (same : info ν y ≤ info μ x) (s : D → S) (g : J → X × X → S → ℝ) :
    ∃ (K : Type) (_ : Fintype K) (γ : Law K) (t : E × K × K → S),
      Fintype.card K ≤ 2 * Fintype.card J + 5 ∧
      objective (μ.prod (γ.prod γ)) (masked x) t ≤ objective ν y s ∧
      ∀ j, (μ.prod (γ.prod γ)).p.expect (fun w => g j (reports x w.1) (t w)) =
        ν.p.expect (fun w => g j (reports x (p w)) (s w)) := by
  obtain ⟨A,B,_,_,α,β,t,na,nb,le,keep⟩ := reduce push reads same s g
  obtain ⟨K,_,γ,a,b,n,h,k⟩ := couple α β
  obtain ⟨r,l⟩ := common h k μ x t
  refine ⟨K,inferInstance,γ,_,by omega,l.trans le,fun j => ?_⟩
  exact (r.expect (fun w => g j (reports x w.1) (t w))).trans (keep j)

end Rati.Condensation.TwoReader.Private
