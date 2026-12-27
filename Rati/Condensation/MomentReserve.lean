/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SparseMixture
import Rati.Condensation.MomentAlgebra
import Rati.Math.FiniteSeparation

/-!
# Reserving selected words in a short exact moment list

To put prescribed atoms in a law without moving its local moments,
it suffices that their total mass times the degree bound is at most
one. Apply the bound to the gap from the maximum of a linear score.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset
variable {I A X E : Type} [Fintype I] [Fintype A] [Finite X] [Fintype E]
    {n r : ℕ} {C u : ℝ}

/-- A list with at most one more element than there are constraints. -/
theorem sparse_of_scores (f : I → X → ℝ) (y : I → ℝ)
    (h : ∀ v : I → ℝ, ∃ x, ∑ i, y i * v i ≤ ∑ i, f i x * v i) :
    ∃ d : Draw X, d.size ≤ Fintype.card I + 1 ∧ ∀ i, d.eval (f i) = y i := by
  have z := Math.mem_hull_of_scores (fun x i => f i x) y h
  obtain ⟨J,_,w,g,l,s,m,b⟩ := mem_convexHull_iff_exists_fintype.mp z
  choose x e using (show ∀ j, ∃ x, (fun i => f i x) = g j from m)
  obtain ⟨a,_,v⟩ := Draw.of_prob (⟨w,l,s⟩ : ProbDist J ℝ)
  obtain ⟨d,u,_,o⟩ := (a.map x).thin f (good := fun _ => True) (fun _ => trivial)
  refine ⟨d,u,fun i => ?_⟩
  rw [o,Draw.map_eval,v]
  simpa only [ProbDist.expect,comp_apply,Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← e]
    using congrFun b i

theorem Degree.reserve {μ : Law E} {v : (Fin n → E) → ℝ} (d : Degree r v)
    (c : 0 ≤ C) (l : ∀ a, 1 ≤ C * μ.p a)
    (p : 0 ≤ u) (q : u * Fintype.card A * degreeCost r n C ≤ 1)
    (z : A → Fin n → E) :
    ∃ x, (μ.iid n).p.expect v ≤
      u * (∑ a, v (z a)) + (1 - u * Fintype.card A) * v x := by
  have i := (μ.iid n).nonempty
  obtain ⟨x,_,m⟩ := exists_max_image univ v univ_nonempty
  have b (w) : 0 ≤ v x - v w := sub_nonneg.mpr (m w (mem_univ _))
  let t := v x - (μ.iid n).p.expect v
  have a : 0 ≤ t := by
    apply sub_nonneg.mpr
    simpa only [ProbDist.expect_const] using
      (μ.iid n).p.expect_mono (f := v) (g := fun _ => v x) (fun w => m w (mem_univ _))
  have k (w) : v x - v w ≤ degreeCost r n C * t := by
    have r := ((Degree.const (v x)).sub d).bound (p := fun _ => μ) c (fun _ => l) w
    simpa only [abs_of_nonneg (b _), ProbDist.expect_sub,ProbDist.expect_const,t] using! r
  have g := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ => k (z i)) p
  rw [sum_sub_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at g
  have e := mul_le_mul_of_nonneg_right q a
  refine ⟨x,?_⟩
  unfold t at g e
  linarith only [g,e]

/-- Fix the same small mass on each reserved word and express the
remaining moments by a sparse positive draw. -/
theorem moment_reserve (μ : Law E) (f : I → (Fin n → E) → ℝ) (d : ∀ i, Degree r (f i))
    (c : 0 ≤ C) (l : ∀ a, 1 ≤ C * μ.p a)
    (p : 0 ≤ u) (q : u * Fintype.card A * degreeCost r n C ≤ 1)
    (z : A → Fin n → E) :
    ∃ w : Draw (Fin n → E), w.size ≤ Fintype.card I + 1 ∧ ∀ i,
      (μ.iid n).p.expect (f i) =
        u * (∑ a, f i (z a)) + (1 - u * Fintype.card A) * w.eval (f i) := by
  let g (i : I) (x : Fin n → E) :=
    u * (∑ a, f i (z a)) + (1 - u * Fintype.card A) * f i x
  have score (v : I → ℝ) :
      ∃ x, ∑ i, (μ.iid n).p.expect (f i) * v i ≤ ∑ i, g i x * v i := by
    let t (x) := ∑ i, f i x * v i
    have e : Degree r t := Degree.sum _ fun i _ => by
      simpa only [mul_comm] using (d i).scale (v i)
    obtain ⟨x,h⟩ := e.reserve c l p q z
    refine ⟨x,le_trans (le_of_eq ?_) (h.trans_eq ?_)⟩
    · simp only [t,ProbDist.expect,sum_mul,mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    simp only [g,t,add_mul,sum_add_distrib,mul_assoc,sum_mul,← mul_sum]
    congr 2
    rw [Finset.sum_comm]
  obtain ⟨w,k,a⟩ := sparse_of_scores g _ score
  refine ⟨w,k,fun i => (a i).symm.trans ?_⟩
  simp only [Draw.eval,comp_def,g,ProbDist.expect_add,ProbDist.expect_const,
    ProbDist.expect_const_mul]

end Rati.Condensation.Law.Marginal
