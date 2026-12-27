/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MarginalTests

/-!
# Projecting independent letters onto any ordered subtuple
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open Function

variable {n k : ℕ} {E F : Type} [Fintype E] {s : Finset (Fin n)} {f : (Fin n → E) → ℝ}

omit [Fintype E] in
theorem Uses.enumerate (h : Uses s f) :
    ∃ (j : Fin s.card → Fin n) (_ : Injective j) (_ : ∀ i, j i ∈ s)
        (g : (Fin s.card → E) → ℝ),
      f = g ∘ view j := by
  classical
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s = s.card by simp)).symm
  let j := fun i => (e i).val
  refine ⟨j,Subtype.val_injective.comp e.injective,fun i => (e i).property,
    (factorsThrough_iff _).mp ?_⟩
  intro x y a
  apply h
  intro i b
  obtain ⟨k,c⟩ := e.surjective ⟨i,b⟩
  have l : j k = i := congrArg Subtype.val c
  exact (congrArg x l).symm.trans ((congrFun a k).trans (congrArg y l))

omit [Fintype E] in
theorem extended_product {j : Fin k → Fin n} (h : Injective j)
    {f : Fin k → ℝ} {g : Fin n → ℝ} (a : ∀ i, g (j i) = f i)
    (b : ∀ i ∉ range j, g i = 1) :
    ∏ i, g i = ∏ i, f i := by
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image j))
    (fun i _ u => b i (by simpa [range] using u)),Finset.prod_image h.injOn]
  exact Finset.prod_congr rfl fun i _ => a i

theorem product_view (p : Fin n → Law E) {j : Fin k → Fin n} (h : Injective j)
    (g : Fin k → E → ℝ) :
    (tensor p).p.expect (fun x => ∏ i, g i (x (j i))) = ∏ i, (p (j i)).p.expect (g i) := by
  let G := extend j g (fun _ _ => (1 : ℝ))
  have a (x : Fin n → E) : ∏ i, G i (x i) = ∏ i, g i (x (j i)) :=
    extended_product h (fun i => by rw [show G (j i) = g i from h.extend_apply _ _ i])
      fun i b => by unfold G; rw [extend_apply' _ _ _ b]
  simp_rw [← a]
  rw [tensor_factor]
  exact extended_product h (fun i => by rw [show G (j i) = g i from h.extend_apply _ _ i])
    fun i b => by unfold G; rw [extend_apply' _ _ _ b,ProbDist.expect_const]

theorem tensor_view (p : Fin n → Law E) {j : Fin k → Fin n} (h : Injective j) :
    (tensor p).Push (tensor (p ∘ j)) (view j) := by
  classical
  intro y
  have e := product_view p h (fun i a => if a = y i then 1 else 0)
  simpa [tensor_apply,ProbDist.expect,mass,view,Fintype.prod_boole,mul_ite,funext_iff] using e

theorem Uses.tensor_expect (u : Uses s f) (P : F → Law E) :
    Uses s (fun y => (tensor (P ∘ y)).p.expect f) := by
  obtain ⟨j,h,m,g,rfl⟩ := u.enumerate
  intro x y a
  have t : ∀ i, (P ∘ x) (j i) = (P ∘ y) (j i) := by
    intro i
    exact congrArg P (a _ (m i))
  have k : (P ∘ x) ∘ j = (P ∘ y) ∘ j := funext t
  exact ((tensor_view (P ∘ x) h).expect g).trans
    ((congrArg (fun v => (tensor v).p.expect g) k).trans
      ((tensor_view (P ∘ y) h).expect g).symm)

end Rati.Condensation.Law.Marginal
