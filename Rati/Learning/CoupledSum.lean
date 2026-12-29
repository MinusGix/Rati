/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FiniteCoupling
import Rati.Learning.ProductVariance

/-! # Variance of a sum of paired observations

Discrepancies within pairs can be arbitrarily dependent.
Only independence across pairs matters for this calculation.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Finset

variable {I R : Type*} [Fintype I] [DecidableEq I]
    {Y Z : I → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : ∀ i, ProbDist (Y i) R} {q : ∀ i, ProbDist (Z i) R}

theorem Coupling.tensor_moment (c : ∀ i, Coupling (p i) (q i))
    (f : ((∀ i, Y i) × (∀ i, Z i)) → R) (d : ℕ) :
    (Coupling.tensor c).law.centralMoment f d = (pi fun i => (c i).law).centralMoment
      (fun x => f (fun i => (x i).1, fun i => (x i).2)) d := by
  simp only [centralMoment, Coupling.tensor_expect]

theorem Coupling.tensor_variance (c : ∀ i, Coupling (p i) (q i))
    (f : ∀ i, Y i × Z i → R) :
    (Coupling.tensor c).law.centralMoment (fun x => ∑ i, f i (x.1 i, x.2 i)) 2 =
      ∑ i, (c i).law.centralMoment (f i) 2 := by
  rw [Coupling.tensor_moment]
  exact centralSecond_pi (fun i => (c i).law) f

theorem Coupling.tensor_error (c : ∀ i, Coupling (p i) (q i))
    (f : ∀ i, Y i → R) (g : ∀ i, Z i → R) (a : R) :
    (Coupling.tensor c).law.centralMoment
      (fun x => (∑ i, g i (x.2 i)) - a * ∑ i, f i (x.1 i)) 2 =
    ∑ i, (c i).law.centralMoment (fun y => g i y.2 - a * f i y.1) 2 := by
  simp only [mul_sum, ← sum_sub_distrib]
  exact Coupling.tensor_variance c (fun i y => g i y.2 - a * f i y.1)

end Rati.Learning.ProbDist
