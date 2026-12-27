/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductEstimates
import Rati.Condensation.MomentReserve

/-!
# One sparse list for a mixture of product laws

Reserve the same mass on the same words in each component. A
second convex reduction keeps the length of the residual list
independent of the number of laws in the mixture.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open Consensus
variable {J I X D A : Type} [Fintype J] [Fintype I] [Finite X] [Fintype D] [Fintype A]
    {w : J → ℝ} {n s : ℕ} {C u : ℝ}

theorem sparse_mixture (g : Weights w) (f : I → X → ℝ) (d : J → Draw X) :
    ∃ z : Draw X, z.size ≤ Fintype.card I + 1 ∧
      ∀ i, z.eval (f i) = ∑ j, w j * (d j).eval (f i) := by
  refine sparse_of_scores f _ fun v => ?_
  let t (x : X) := ∑ i, f i x * v i
  let := Fintype.ofFinite X
  have b : Nonempty J := by
    by_contra! l
    have := g.total
    simp only [univ_eq_empty,sum_empty,zero_ne_one] at this
  have e : Nonempty X := (d (Classical.choice b)).law.nonempty.map (d (Classical.choice b)).get
  obtain ⟨x,_,h⟩ := exists_max_image univ t univ_nonempty
  have a (j) : ∑ i, (d j).eval (f i) * v i ≤ t x := by
    have c := (d j).law.p.expect_mono (f := fun a => t ((d j).get a))
      (g := fun _ => t x) (fun _ => h _ (mem_univ _))
    rw [ProbDist.expect_const] at c
    refine le_trans (le_of_eq ?_) c
    simp only [Draw.eval,ProbDist.expect,comp_apply,t,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  refine ⟨x,?_⟩
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  calc
    _ ≤ ∑ j, w j * t x := sum_le_sum fun j _ => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (a j) (g.nonneg _)
    _ = _ := by rw [← sum_mul,g.total,one_mul]

theorem mixture_reserve (ρ : J → Law D) (g : Weights w)
    (f : I → (Fin n → D) → ℝ) (e : ∀ i, Degree s (f i))
    (c : 0 ≤ C) (l : ∀ j a, 1 ≤ C * (ρ j).p a)
    (p : 0 ≤ u) (q : u * Fintype.card A * degreeCost s n C ≤ 1)
    (z : A → Fin n → D) :
    ∃ v : Draw (Fin n → D), v.size ≤ Fintype.card I + 1 ∧ ∀ i,
      (∑ j, w j * ((ρ j).iid n).p.expect (f i)) =
        u * (∑ a, f i (z a)) + (1 - u * Fintype.card A) * v.eval (f i) := by
  choose d _ a using fun j => moment_reserve (ρ j) f e c (l j) p q z
  obtain ⟨v,m,r⟩ := sparse_mixture g f d
  refine ⟨v,m,fun i => ?_⟩
  simp_rw [a,r,mul_add,sum_add_distrib,← sum_mul,g.total,one_mul]
  rw [add_right_inj,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

end Rati.Condensation.Law.Marginal.Table
