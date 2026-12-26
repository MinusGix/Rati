/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrivateView

/-!
# Total correlation under refinement of any subfamily
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E : Type} [Fintype E] {X Y : I → Type}
  (μ : Law E) {x : (i : I) → E → X i} {y : (i : I) → E → Y i}

/-- Revealing part of a report first splits its conditional entropy. -/
theorem given_split_of_factor {A B C : Type} {f : E → A} {g : E → B}
    (h : Function.FactorsThrough f g) (z : E → C) :
    μ.given g z = μ.given f z + μ.given g (fun w => (f w,z w)) := by
  have e : μ.H (fun w => (g w,f w,z w)) = μ.H (fun w => (g w,z w)) := by
    apply μ.H_congr
    simp only [Prod.mk.injEq]
    exact fun _ _ => ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,h t.1,t.2⟩⟩
  rw [given,given,given,e]
  ring

theorem given_of_factor {A B : Type} {f : E → A} {g : E → B}
    (h : Function.FactorsThrough f g) : μ.given g f = μ.H g - μ.H f := by
  unfold given
  refine congrArg (· - _) (μ.H_congr ?_)
  exact fun _ _ => ⟨fun e => congrArg Prod.fst e,fun e => Prod.ext e (h e)⟩

theorem joint_insert [DecidableEq I] (x : (i : I) → E → X i) (A : Finset I) (i : I) :
    μ.joint x (insert i A) = μ.given (x i) (block x A) + μ.joint x A := by
  rw [given,joint,joint,sub_add_cancel]
  exact μ.H_congr (by simp [block_eq])

/-- The increase in total correlation on a subfamily. -/
def correlationGain (x : (i : I) → E → X i) (y : (i : I) → E → Y i) (A : Finset I) :=
  (∑ i ∈ A, μ.given (y i) (x i)) - (μ.joint y A - μ.joint x A)

variable (reads : ∀ i, Function.FactorsThrough (x i) (y i))
include reads

theorem gain_insert [DecidableEq I] {i : I} {A : Finset I} (hi : i ∉ A) :
    μ.correlationGain x y A +
      (μ.given (y i) (x i) - μ.given (y i) (block x (insert i A))) ≤
        μ.correlationGain x y (insert i A) := by
  have b : Function.FactorsThrough (block x A) (block y A) :=
    fun _ _ e => (block_eq _).mpr fun j hj => reads j ((block_eq _).mp e j hj)
  have c : Function.FactorsThrough (block x (insert i A))
      (fun w => (x i w,block y A w)) := by
    intro u v e
    rw [Prod.mk.injEq] at e
    rw [block_eq]
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact e.1
    exact reads j ((block_eq _).mp e.2 j hj)
  rw [correlationGain,correlationGain,Finset.sum_insert hi,
    μ.joint_insert y,μ.joint_insert x,μ.given_split_of_factor (reads i) (block y A)]
  linarith only [μ.given_le (x i) b,μ.given_le (y i) c]

theorem gain_mono : Monotone (μ.correlationGain x y) := by
  classical
  intro A B h
  have extend (C : Finset I) : μ.correlationGain x y A ≤ μ.correlationGain x y (C ∪ A) := by
    induction C using Finset.induction_on with
    | empty => simp
    | @insert i C _ ih =>
      rw [Finset.insert_union]
      by_cases mem : i ∈ C ∪ A
      · rwa [Finset.insert_eq_of_mem mem]
      have a : Function.FactorsThrough (x i) (block x (insert i (C ∪ A))) :=
        fun _ _ e => (block_eq _).mp e _ (Finset.mem_insert_self _ _)
      exact ih.trans ((le_add_of_nonneg_right (sub_nonneg.mpr (μ.given_le (y i) a))).trans
        (μ.gain_insert reads mem))
  simpa only [Finset.union_eq_left.mpr (show A ⊆ B from h)] using extend B

theorem gain_nonneg (A : Finset I) : 0 ≤ μ.correlationGain x y A := by
  simpa [correlationGain] using μ.gain_mono reads (Finset.empty_subset A)

variable [Fintype I]

omit reads in
theorem joint_readings (z : (i : I) → E → X i) :
    μ.joint z Finset.univ = μ.H (readings z) := by
  apply μ.H_congr
  intro u v
  rw [block_eq,funext_iff]
  simp [readings]

theorem gain_full :
    μ.correlationGain x y Finset.univ = μ.totalCorrelation y - μ.totalCorrelation x := by
  simp only [correlationGain,joint_readings,totalCorrelation,μ.given_of_factor (reads _),
    Finset.sum_sub_distrib]
  ring

/-- No gain on the full set forces independent entropy increments
on every subfamily, with no slack at any subset. -/
theorem joint_of_totalCorrelation (same : μ.totalCorrelation y ≤ μ.totalCorrelation x)
    (A : Finset I) :
    μ.joint y A = μ.joint x A + ∑ i ∈ A, μ.given (y i) (x i) := by
  have a := μ.gain_mono reads (Finset.subset_univ A)
  rw [μ.gain_full reads] at a
  have b := μ.gain_nonneg reads A
  unfold correlationGain at a b
  linarith only [same,a,b]

/-- The extra detail of reader i carries no information about any
other old observation once its own old observation is known. -/
theorem given_all_of_totalCorrelation (same : μ.totalCorrelation y ≤ μ.totalCorrelation x)
    (i : I) : μ.given (y i) (readings x) = μ.given (y i) (x i) := by
  classical
  have a := μ.gain_insert reads (Finset.notMem_erase i (Finset.univ : Finset I))
  rw [Finset.insert_erase (Finset.mem_univ _),μ.gain_full reads] at a
  have b := μ.gain_nonneg reads ((Finset.univ : Finset I).erase i)
  have e : μ.given (y i) (block x Finset.univ) = μ.given (y i) (readings x) :=
    μ.given_congr _ (by intro a b; rw [block_eq,funext_iff]; simp [readings])
  rw [e] at a
  refine le_antisymm (μ.given_le _ (fun _ _ h => congrFun h i)) ?_
  linarith only [same,a,b]

omit reads in
theorem Push.totalCorrelation {F : Type} [Fintype F] {ν : Law F} {p : F → E}
    {μ : Law E} (push : ν.Push μ p) (x : (i : I) → E → X i) :
    ν.totalCorrelation (fun i => x i ∘ p) = μ.totalCorrelation x := by
  unfold Law.totalCorrelation
  simp only [push.H]
  exact congrArg (_ - ·) (push.H (readings x))

end Rati.Condensation.Law
