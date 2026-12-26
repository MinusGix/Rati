/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Scale

/-! # An overlap bound for two independent errors

In the large-bundle argument, edges are likely pairs of complementary
errors. Few triangles force the probability of an edge close to or below
one half. The inequality works for arbitrary finite probability weights.
-/

noncomputable section
namespace Rati.Condensation.Overlap
open Rati.Learning

variable {V : Type} [Fintype V] (q : ProbDist V ℝ) (edge : V → V → ℝ)

def degree (x : V) : ℝ := q.expect (edge x)

def density : ℝ := q.expect (degree q edge)

def triangles : ℝ :=
  q.expect fun x => q.expect fun y =>
    edge x y * q.expect (fun z => edge x z * edge y z)

private theorem swap (f : V → V → ℝ) :
    (q.expect fun x => q.expect (f x)) =
    (q.expect fun y => q.expect fun x => f x y) := by
  simp only [ProbDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem density_le (sym : ∀ x y, edge x y = edge y x)
    (bound : ∀ x y, edge x y ∈ Set.Icc (0 : ℝ) 1) :
    density q edge ≤ 1 / 2 + triangles q edge := by
  let d := degree q edge
  have step (x y : V) : d x + d y - 1 ≤ q.expect (fun z => edge x z * edge y z) := by
    change q.expect (edge x) + q.expect (edge y) - 1 ≤ _
    rw [← ProbDist.expect_add, ← q.expect_const 1, ← ProbDist.expect_sub]
    apply q.expect_mono
    intro z
    linarith only [mul_nonneg (sub_nonneg.mpr (bound x z).2) (sub_nonneg.mpr (bound y z).2)]
  let f := fun x y => edge x y * d x
  have first : (q.expect fun x => q.expect (f x)) = q.expect (fun x => d x * d x) := by
    apply q.expect_congr
    intro x
    exact q.expect_mul_const (edge x) (d x)
  have second : (q.expect fun x => q.expect fun y => edge x y * d y) =
      q.expect (fun x => d x * d x) := by
    rw [← first, swap q f]
    apply q.expect_congr
    intro x
    exact q.expect_congr fun y => congrArg (· * d y) (sym x y)
  have le : q.expect (fun x => q.expect fun y =>
      f x y + edge x y * d y - edge x y) ≤ triangles q edge := by
    apply q.expect_mono
    intro x
    apply q.expect_mono
    intro y
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (step x y) (bound x y).1]
  simp only [ProbDist.expect_sub, ProbDist.expect_add] at le
  rw [first, second] at le
  have avg : q.expect d - 1 / 4 ≤ q.expect (fun x => d x * d x) := by
    rw [← q.expect_const (1/4), ← ProbDist.expect_sub]
    exact q.expect_mono fun x => by linarith only [sq_nonneg (d x - 1/2)]
  change q.expect d ≤ _
  change _ + _ - q.expect d ≤ _ at le
  linarith only [avg, le]

end Rati.Condensation.Overlap
