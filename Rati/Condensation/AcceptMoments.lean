/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductLaw
import Rati.Math.FiniteSeparation

/-!
# A finite test for retaining prescribed moments after rejection
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open Rati.Math

variable {X I : Type} [Fintype X] [Fintype I]

/-- Choose an acceptance probability on each allowed atom, matching
all the specified expectations simultaneously. -/
theorem accept (p : ProbDist X ℝ) (f : I → X → ℝ) (g : X → ℝ) (h : ∀ x, 0 ≤ g x)
    (a : ℝ) (u : ∀ w : I → ℝ,
      let v := fun x => ∑ i, f i x * w i
      a * p.expect v ≤ p.expect (fun x => g x * max (v x) 0)) :
    ∃ k : X → ℝ, (∀ x, k x ∈ Icc 0 (g x)) ∧
      ∀ i, p.expect (fun x => k x * f i x) = a * p.expect (f i) := by
  classical
  let F (k : X → ℝ) (i : I) := p.expect (fun x => k x * f i x)
  let A := {y : I → ℝ | ∃ k : X → ℝ, (∀ x, k x ∈ Icc 0 (g x)) ∧ ∀ i, F k i = y i}
  have c : Convex ℝ A := by
    rintro y ⟨k,b,d⟩ z ⟨l,e,j⟩ s t m n o
    refine ⟨fun x => s * k x + t * l x,fun x =>
      ⟨add_nonneg (mul_nonneg m (b x).1) (mul_nonneg n (e x).1),?_⟩,fun i => ?_⟩
    · exact (add_le_add (mul_le_mul_of_nonneg_left (b x).2 m)
        (mul_le_mul_of_nonneg_left (e x).2 n)).trans_eq (by rw [← add_mul,o,one_mul])
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← d,← j,F,add_mul,mul_assoc,
      ProbDist.expect_add,ProbDist.expect_const_mul]
  let vertex (x : X → Bool) := F (fun v => if x v then g v else 0)
  have m : range vertex ⊆ A := by
    rintro _ ⟨x,rfl⟩
    exact ⟨fun v => if x v then g v else 0,fun i => by
      cases e : x i <;> simp [e,h i],fun _ => rfl⟩
  suffices (fun i => a * p.expect (f i)) ∈ convexHull ℝ (range vertex) from
    convexHull_min m c this
  apply mem_hull_of_scores
  intro w
  let v := fun x => ∑ i, f i x * w i
  let b := fun x => decide (0 ≤ v x)
  refine ⟨b,?_⟩
  have s (k : X → ℝ) :
      ∑ i, F k i * w i = p.expect (fun x => k x * v x) := by
    simp only [F,ProbDist.expect,v,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  have l : ∑ i, a * p.expect (f i) * w i = a * p.expect v := by
    simpa only [F,ProbDist.expect_const_mul] using s (fun _ => a)
  unfold vertex
  rw [l,s]
  refine (u w).trans_eq (p.expect_congr fun x => ?_)
  change g x * max (v x) 0 = (if b x then g x else 0) * v x
  by_cases e : 0 ≤ v x
  · simp [b,e]
  simp [b,e,max_eq_right (le_of_not_ge e)]

end Rati.Condensation.Law.Marginal
