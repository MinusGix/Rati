/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ActionAverages
import Rati.Condensation.MassBasis

/-!
# An integer projection onto exact expectations

Relations that vanish under all embeddings lie in the complex span
of integral relations. Factoring through an integral basis of the
word masses gives a projection usable at every grid precision.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {X : Type} [Fintype X]

theorem integral_projection (μ : Law X) :
    ∃ P : X → X → ℤ, (∀ i y, av μ i (fun x => P x y) = act i (μ.p y)) ∧
      ∀ f : X → ℂ, (∀ i, av μ i f = 0) → ∀ x, ∑ y, (P x y : ℂ) * f y = 0 := by
  obtain ⟨n,b,h,v,t⟩ := mass_basis (Set.finite_range μ.p)
  choose c e using fun y => t _ (Set.mem_range_self y)
  choose w g using fun j => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (v j)
  let P (x y : X) := ∑ j, w j x * c y j
  have a (y) : μ.p.expect (fun x => (P x y : ℝ)) = μ.p y := by
    simp only [ProbDist.expect,P,Int.cast_sum,Int.cast_mul,mul_sum]
    rw [sum_comm,← e y]
    refine sum_congr rfl fun j _ => ?_
    rw [← g j,mul_sum]
    exact sum_congr rfl fun x _ => by rw [zsmul_eq_mul]; ring
  refine ⟨P,fun i y => by rw [av_integer,a],fun f l x => ?_⟩
  have z : ∀ j, ∑ y, (c y j : ℂ) * f y = 0 := by
    apply independent_sum h
    intro i
    simp only [sum_mul]
    rw [sum_comm,← l i,av]
    refine sum_congr rfl fun y _ => ?_
    rw [← InLattice.act_eq (e y),sum_mul]
    exact sum_congr rfl fun j _ => mul_right_comm ..
  simp only [P,Int.cast_sum,Int.cast_mul,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,z,mul_zero,sum_const_zero]

def repair (P : X → X → ℤ) (original approx : X → ℂ) (x : X) :=
  approx x + ∑ y, (P x y : ℂ) * (original y - approx y)

theorem repair_avg {μ : Law X} {P : X → X → ℤ}
    (a : ∀ i y, av μ i (fun x => P x y) = act i (μ.p y))
    (f g : X → ℂ) (i : Aut) : av μ i (repair P f g) = av μ i f := by
  unfold repair
  rw [av_add,av_sum]
  simp only [av_mul,a]
  exact (congrArg (av μ i g + ·) (av_sub μ i f g)).trans (add_sub_cancel ..)

theorem repair_fixed {μ : Law X} {P : X → X → ℤ}
    (l : ∀ f : X → ℂ, (∀ i, av μ i f = 0) → ∀ x, ∑ y, (P x y : ℂ) * f y = 0)
    {f g : X → ℂ} (e : ∀ i, av μ i f = av μ i g) : repair P f g = g := by
  funext x
  rw [repair,l _ (fun i => by rw [av_sub,e,sub_self]),add_zero]

end Rati.Condensation.Law.Marginal.Arithmetic
