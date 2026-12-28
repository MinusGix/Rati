/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteDual
import Rati.Condensation.WordLayout

/-!
# Complex averages under every field automorphism

Only the weights are moved. Coefficients of the integrand are
held fixed, so these averages remain complex linear.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open scoped ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y] {μ : Law X} {ν : Law Y}

/-- Coefficientwise expectation after moving the probabilities. -/
def av (μ : Law X) (i : Aut) (f : X → ℂ) := ∑ x, act i (μ.p x) * f x

theorem av_const (μ : Law X) (i : Aut) (a : ℂ) : av μ i (fun _ => a) = a := by
  rw [av,← sum_mul,← map_sum,μ.p.sum_eq_one,map_one,one_mul]

theorem av_add (μ : Law X) (i : Aut) (f g : X → ℂ) :
    av μ i (fun x => f x + g x) = av μ i f + av μ i g := by
  simp only [av,mul_add,sum_add_distrib]

theorem av_sub (μ : Law X) (i : Aut) (f g : X → ℂ) :
    av μ i (fun x => f x - g x) = av μ i f - av μ i g := by
  simp only [av,mul_sub,sum_sub_distrib]

theorem av_mul (μ : Law X) (i : Aut) (f : X → ℂ) (a : ℂ) :
    av μ i (fun x => f x * a) = av μ i f * a := by
  simp only [av,mul_assoc,sum_mul]

theorem av_scale (μ : Law X) (i : Aut) (a : ℂ) (f : X → ℂ) :
    av μ i (fun x => a * f x) = a * av μ i f := by
  simp only [av,mul_sum,mul_left_comm a]

theorem av_sum (μ : Law X) (i : Aut) {J : Type} (s : Finset J) (f : X → J → ℂ) :
    av μ i (fun x => ∑ j ∈ s, f x j) = ∑ j ∈ s, av μ i (fun x => f x j) := by
  unfold av
  simp only [mul_sum]
  rw [sum_comm]

theorem av_push {p : X → Y} (a : μ.Push ν p) (i : Aut) (f : Y → ℂ) :
    av μ i (fun x => f (p x)) = av ν i f := by
  classical
  unfold av
  simp only [← a _,Law.mass,map_sum,sum_mul]
  rw [sum_comm (s := (univ : Finset Y))]
  exact sum_congr rfl fun x _ => by simp [apply_ite (act i),ite_mul]

theorem av_identity (μ : Law X) (f : X → ℂ) :
    μ.p.expect (fun x => (f x).re) = (av μ ident f).re := by
  simp only [ProbDist.expect,av,act_apply,ident_apply,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem av_integer (μ : Law X) (f : X → ℤ) (i : Aut) :
    av μ i (fun x => f x) = act i (μ.p.expect (fun x => f x)) := by
  simp only [ProbDist.expect,av,map_sum,map_mul,map_intCast]

def reflect (i : Aut) : Aut := i.trans (starRingAut (R := ℂ))

@[simp] theorem reflect_apply (i : Aut) (x : ℝ) : act (reflect i) x = conj (act i x) := rfl

theorem av_real {f : X → ℂ} {b : ℝ} (e : ∀ i, av μ i f = act i b) (i : Aut) :
    av μ i (fun x => ((f x).re : ℂ)) = act i b := by
  have z := congrArg (starRingEnd ℂ) (e (reflect i))
  simp only [av,reflect_apply,map_sum,map_mul,starRingEnd_self_apply] at z
  simp only [Complex.re_eq_add_conj,div_eq_mul_inv,av_mul,av_add,e]
  rw [show av μ i (fun x => conj (f x)) = act i b from z]
  ring

end Rati.Condensation.Law.Marginal.Arithmetic
