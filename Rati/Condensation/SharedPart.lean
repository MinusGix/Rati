/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CommonPart
import Rati.Condensation.Correspondence

/-!
# The finest free refinement of a shared record
-/

noncomputable section
namespace Rati.Condensation
open Function

variable {I E S T : Type} {X : I → Type} (x : (i : I) → E → X i) (A : Finset I)
  (s : E → S)

/-- Components of the original observations after revealing s to
each reader. All paths stay in one shared label class. -/
def sharedPart := part (fun i w => (s w,x i w)) A

theorem sharedPart_reads : FactorsThrough s (sharedPart x A s) :=
  (universal _ A _).mpr (fun _ _ _ _ e => congrArg Prod.fst e)

theorem sharedPart_visible {i : I} (hi : i ∈ A) :
    FactorsThrough (sharedPart x A s) (fun w => (s w,x i w)) :=
  visible (fun j w => (s w,x j w)) A hi

theorem sharedPart_idem : sharedPart x A (sharedPart x A s) = sharedPart x A s := by
  have edge : Edge (fun i w => (sharedPart x A s w,x i w)) A =
      Edge (fun i w => (s w,x i w)) A := by
    funext w z
    apply propext
    refine ⟨?_,?_⟩
    · rintro ⟨i,h,e⟩
      obtain ⟨a,b⟩ := Prod.mk.inj e
      exact ⟨i,h,Prod.ext (sharedPart_reads x A s a) b⟩
    rintro ⟨i,h,e⟩
    exact ⟨i,h,Prod.ext (sharedPart_visible x A s h e) (Prod.mk.inj e).2⟩
  exact congrArg (fun e : E → E → Prop => fun w => {z | Relation.ReflTransGen e w z}) edge

namespace Law
variable [Fintype E] (μ : Law E) {s} {t : E → T}

/-- A refinement is free given a report exactly when the report and
the coarser label determine the finer one. -/
theorem given_refine {Y : Type} (y : E → Y) (h : FactorsThrough s t) :
    μ.given s y ≤ μ.given t y ∧
      (μ.given s y = μ.given t y ↔ FactorsThrough t (fun i => (s i,y i))) := by
  have k : FactorsThrough (fun i => (s i,y i)) (fun i => (t i,y i)) :=
    fun _ _ e => Prod.ext (h (congrArg Prod.fst e)) (congrArg (@Prod.snd T Y) e)
  refine ⟨sub_le_sub (μ.H_mono k) le_rfl,?_⟩
  rw [Law.given,Law.given,sub_left_inj,μ.H_eq_iff k]
  exact ⟨fun l _ _ e => congrArg Prod.fst (l e),
    fun l _ _ e => Prod.ext (l e) (congrArg (@Prod.snd S Y) e)⟩

/-- A support criterion for all refinements of a shared label that
cost nothing extra, independent of the positive weights on the support. -/
theorem free_iff (h : FactorsThrough s t) :
    (∀ i ∈ A, μ.given t (x i) ≤ μ.given s (x i)) ↔
      FactorsThrough t (sharedPart x A s) := by
  rw [sharedPart,universal]
  have k (i : I) := μ.given_refine (x i) h
  exact ⟨fun c i hi => (k i).2.mp ((k i).1.antisymm (c i hi)),
    fun b i hi => ((k i).2.mpr (b i hi)).ge⟩

theorem given_sharedPart (s : E → S) {i : I} (hi : i ∈ A) :
    μ.given (sharedPart x A s) (x i) = μ.given s (x i) :=
  ((μ.given_refine (x i) (sharedPart_reads x A s)).2.mpr (sharedPart_visible x A s hi)).symm

/-- The change in entropy is the largest possible under these free
refinements. Equality determines the partition. -/
theorem free_maximum (h : FactorsThrough s t)
    (c : ∀ i ∈ A, μ.given t (x i) ≤ μ.given s (x i)) :
    μ.H t ≤ μ.H (sharedPart x A s) ∧
      (μ.H t = μ.H (sharedPart x A s) ↔ FactorsThrough (sharedPart x A s) t) :=
  ⟨μ.H_mono ((μ.free_iff x A h).mp c),μ.H_eq_iff ((μ.free_iff x A h).mp c)⟩

/-- No extra shared distinction is free exactly when the paths
within each existing label class already connect it. -/
theorem rigid_iff (s : E → S) :
    (∀ {T : Type} (t : E → T), FactorsThrough s t →
      (∀ i ∈ A, μ.given t (x i) ≤ μ.given s (x i)) → FactorsThrough t s) ↔
    FactorsThrough (sharedPart x A s) s := by
  refine ⟨fun h => h _ (sharedPart_reads x A s) (fun i hi =>
    (μ.given_sharedPart x A s hi).le),?_⟩
  intro k T t h c w z e
  exact (μ.free_iff x A h).mp c (k e)

end Law

end Rati.Condensation
