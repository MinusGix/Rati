/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.NonnegativeRates
import Rati.Math.FinExtrema

/-! # Sums and maxima preserve rates of nonnegative terms

There are finitely many coordinates. A coordinate can vanish
at any subset of horizons, including all of them.
-/

noncomputable section
namespace Rati.Math
open Filter Asymptotics

variable {X I : Type*} {l : Filter X} {f g : X → I → ℝ}

theorem theta_sum_nonneg (s : Finset I)
    (h : ∀ i, (fun x => f x i) =Θ[l] fun x => g x i)
    (hf : ∀ x i, 0 ≤ f x i) (hg : ∀ x i, 0 ≤ g x i) :
    (fun x => ∑ i ∈ s, f x i) =Θ[l] fun x => ∑ i ∈ s, g x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isTheta_refl _ _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact theta_add_nonneg (h a) ih (.of_forall fun x => hf x a) (.of_forall fun x => hg x a)
      (.of_forall fun x => Finset.sum_nonneg fun i _ => hf x i)
      (.of_forall fun x => Finset.sum_nonneg fun i _ => hg x i)

variable [Fintype I] [Nonempty I]

theorem theta_max_sum (l : Filter X) (hf : ∀ x i, 0 ≤ f x i) :
    (fun x => finMax (f x)) =Θ[l] fun x => ∑ i, f x i := by
  obtain ⟨a⟩ := ‹Nonempty I›
  apply theta_bounds (a := 1) (b := Fintype.card I)
    (.of_forall fun x => (hf x a).trans (le_finMax _ _))
    (.of_forall fun x => Finset.sum_nonneg fun i _ => hf x i)
  refine .of_forall fun x => ?_
  rw [one_mul]
  constructor
  · exact finMax_le_iff.mpr fun i =>
      Finset.single_le_sum (fun j _ => hf x j) (Finset.mem_univ i)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => le_finMax (f x) i

theorem theta_max_nonneg (h : ∀ i, (fun x => f x i) =Θ[l] fun x => g x i)
    (hf : ∀ x i, 0 ≤ f x i) (hg : ∀ x i, 0 ≤ g x i) :
    (fun x => finMax (f x)) =Θ[l] fun x => finMax (g x) :=
  ((theta_max_sum _ hf).trans (theta_sum_nonneg Finset.univ h hf hg)).trans
    (theta_max_sum _ hg).symm

end Rati.Math
