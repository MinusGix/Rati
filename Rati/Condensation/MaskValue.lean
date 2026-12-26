/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskTransfer

/-!
# A least private cost with masks of size three, or five for a common law
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E D X Y U V J A S : Type} [Fintype E] [Fintype D] [Fintype U] [Fintype V]
  {μ : Law E} {ν : Law D} {p : D → E} {x : Bool → E → X} {y : Bool → D → Y}

/-- Affordability with unrestricted independent private masks and
no decision constraints. -/
def Affordable (μ : Law E) (x : Bool → E → X) (v : ℝ) :=
  Meets μ x (fun (_ : Empty) _ (_ : Unit) => 0) v 0

/-- The least worst excess among *all* finite local refinements
preserving the original mutual information. -/
def value (μ : Law E) (x : Bool → E → X) := sInf {v | Affordable μ x v}

theorem affordable (μ : Law E) (x : Bool → E → X) : Affordable μ x (μ.bestExcess x) := by
  obtain ⟨_,_,ν,p,_,s,_,h,d,c⟩ := TwoReader.minimum μ x
  exact ⟨_,_,inferInstance,ν,p,fun i => x i ∘ p,_,_,fun _ => (),h,fun _ _ _ e => e,
    (info_pull h x).le,d,c.le,fun j => nomatch j⟩

theorem least (μ : Law E) (x : Bool → E → X) :
    IsLeast {v | Affordable μ x v} (value μ x) := by
  obtain ⟨c,_,h⟩ := Meets.least (affordable μ x)
  rw [value,show sInf {v | Affordable μ x v} = c from h.csInf_eq]
  exact h

theorem attained (μ : Law E) (x : Bool → E → X) : Affordable μ x (value μ x) :=
  (least μ x).1

theorem value_le_best (μ : Law E) (x : Bool → E → X) : value μ x ≤ μ.bestExcess x :=
  (least μ x).2 (affordable μ x)

/-- The cost with free choice of private refinements depends only on
the original observations up to refinements at fixed information. -/
theorem value_refinement (push : ν.Push μ p)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i)) (same : info ν y ≤ info μ x) :
    value ν y = value μ x := by
  have h (v) : Affordable ν y v ↔ Affordable μ x v :=
    meets_refinement_iff push reads same (fun j => nomatch j)
  exact congrArg sInf (Set.ext fun v => h v)

theorem lower (push : ν.Push μ p)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i)) (same : info ν y ≤ info μ x)
    {W : Finset Bool → Type} {a : (B : Finset Bool) → D → W B} (dec : Decodes y a) :
    value μ x ≤ worst ν y a :=
  (least μ x).2 ⟨D,Y,inferInstance,ν,p,y,W,a,fun _ => (),push,reads,same,dec,le_rfl,
    fun j => nomatch j⟩

variable (μ x)

theorem value_masked (α : Law U) (β : Law V) :
    value (μ.prod (α.prod β)) (masked x) = value μ x :=
  value_refinement (μ.prod_fst _) (fun _ _ _ h => congrArg Prod.fst h)
    (info_masked μ x α β).le

theorem le_masked (α : Law U) (β : Law V) :
    value μ x ≤ (μ.prod (α.prod β)).bestExcess (masked x) :=
  (value_masked μ x α β).symm.trans_le (value_le_best _ _)

private theorem equality (α : Law U) (β : Law V) (s : E × U × V → S)
    (le : objective (μ.prod (α.prod β)) (masked x) s ≤ value μ x) :
    (μ.prod (α.prod β)).bestExcess (masked x) = value μ x ∧
    worst (μ.prod (α.prod β)) (masked x) (raw (masked x) s) = value μ x := by
  let ρ := μ.prod (α.prod β)
  have a := le_masked μ x α β
  have b := best_le (x := masked x) ρ.push_id (raw_decodes _ s)
  rw [← raw_worst] at le
  exact ⟨(b.trans le).antisymm a,le.antisymm (a.trans b)⟩

/-- The bound is independent of source size, alphabet and block length.
Both masks are independent of the source and each other. Hidden encoder
randomness is unnecessary on this optimizing experiment. -/
theorem three :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (α : Law U) (β : Law V)
      (S : Type) (s : E × U × V → S),
      Fintype.card U ≤ 3 ∧ Fintype.card V ≤ 3 ∧ Decodes (masked x) (raw (masked x) s) ∧
      (μ.prod (α.prod β)).bestExcess (masked x) = value μ x ∧
      worst (μ.prod (α.prod β)) (masked x) (raw (masked x) s) = value μ x := by
  obtain ⟨_,le,U,V,_,_,α,β,_,s,_,na,nb,c,_⟩ := Meets.small (attained μ x)
  exact ⟨U,V,inferInstance,inferInstance,α,β,_,s,by simpa using na,by simpa using nb,
    raw_decodes _ _,equality μ x α β s (c.trans_le le)⟩

/-- The two masks may also be independent draws from one common law. -/
theorem five :
    ∃ (K : Type) (_ : Fintype K) (γ : Law K) (S : Type) (s : E × K × K → S),
      Fintype.card K ≤ 5 ∧ Decodes (masked x) (raw (masked x) s) ∧
      (μ.prod (γ.prod γ)).bestExcess (masked x) = value μ x ∧
      worst (μ.prod (γ.prod γ)) (masked x) (raw (masked x) s) = value μ x := by
  obtain ⟨K,_,γ,_,s,_,n,b,_⟩ := Meets.common (attained μ x)
  exact ⟨K,inferInstance,γ,_,s,by simpa using n,raw_decodes _ _,equality μ x γ γ s b⟩

end Rati.Condensation.TwoReader.Private
