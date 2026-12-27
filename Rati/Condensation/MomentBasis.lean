/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitMonomials
import Rati.Condensation.SeparateTuples

/-!
# All small Boolean tests from the all-true events
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset

namespace BitMoments

variable {n m r s : ℕ} {σ : Law Bool} {E : Type} [Fintype E] {μ : Law E}

private theorem expand {P : ((Fin n → Bool) → ℝ) → Prop}
    (base : ∀ a : Finset (Fin n), a.card ≤ s → ∀ c : ℝ, P (fun w => c * allOn a w))
    (add : ∀ f g, P f → P g → P (fun x => f x + g x))
    {A a : Finset (Fin n)} (h : Disjoint A a) (l : A.card + a.card ≤ s)
    {f : (Fin n → Bool) → ℝ} (b : Uses A f) :
    P (fun w => f w * allOn a w) := by
  induction A using Finset.induction_on generalizing f a with
  | empty =>
    let w := fun _ : Fin n => false
    have e : f = fun _ => f w := funext fun _ => b (by simp)
    rw [e]
    exact base a (by simpa using l) _
  | @insert i A m ih =>
    obtain ⟨e,d⟩ := Finset.disjoint_insert_left.mp h
    rw [card_insert_of_notMem m] at l
    let g (v : Bool) (w : Fin n → Bool) := f (update w i v)
    have u (v) : Uses A (g v) := by simpa only [erase_insert m] using b.fix i v
    have v := ih d (by omega) (u false)
    have w : Uses A (fun x => g true x - g false x) :=
      fun _ _ t => congrArg₂ (· - ·) (u true t) (u false t)
    have p := ih (a := insert i a) (Finset.disjoint_insert_right.mpr ⟨m,d⟩)
      (by rw [card_insert_of_notMem e]; omega) w
    refine (congrArg P ?_).mpr (add _ _ v p)
    funext x
    have q : g (x i) x = f x := by simp [g]
    rw [allOn,allOn,prod_insert e]
    cases k : x i <;> rw [k] at q <;> simp only [q,Bool.false_eq_true,↓reduceIte] <;> ring

/-- Exact conditional means of all monomials imply every small marginal. -/
theorem complete {f : (Fin m → E) → Fin n → Bool}
    (h : ∀ a : Finset (Fin n), a.card ≤ s → OrthogonalBelow μ (r+1)
      (fun w => allOn a (f w) - σ.p true ^ a.card)) :
    SeparateTuples μ σ r s f := by
  let P (g : (Fin n → Bool) → ℝ) :=
    OrthogonalBelow μ (r+1) (fun w => g (f w) - (σ.iid n).p.expect g)
  have base (a : Finset (Fin n)) (l : a.card ≤ s) (c : ℝ) :
      P (fun w => c * allOn a w) := by
    unfold P
    rw [ProbDist.expect_const_mul, allOn_mean]
    simpa only [mul_sub] using (h a l).scale c
  have add (g k) (x : P g) (y : P k) : P (fun w => g w + k w) := by
    intro t l v u
    simp only [ProbDist.expect_add,add_sub_add_comm,add_mul, x l v u,y l v u,add_zero]
  intro A l g u
  have q := expand base add (a := ∅) (by simp) (by simpa using l) u
  change P g
  simpa [allOn] using q

end BitMoments

end Rati.Condensation.Law.Marginal
