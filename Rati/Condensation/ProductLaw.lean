/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordEntropy

/-!
# A finite product law with different distributions at each position

Averaging a coordinate is self-adjoint. This lets us move
an average from an error term onto a test of its marginals.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {n : ℕ} {E : Type} [Fintype E] (p : Fin n → Law E)

def tensor : Law (Fin n → E) where
  p := {
    prob := fun w => ∏ i, (p i).p (w i)
    nonneg := fun w => Finset.prod_nonneg fun i _ => (p i).p.nonneg (w i)
    sum_eq_one := by
      rw [← Fintype.prod_sum (fun i a => (p i).p a)]
      simp [ProbDist.sum_eq_one] }
  pos := fun w => Finset.prod_pos (s := Finset.univ) fun i _ => (p i).pos (w i)

theorem tensor_apply (w : Fin n → E) :
    (tensor p).p w = ∏ i, (p i).p (w i) := rfl

theorem tensor_const (μ : Law E) (n : ℕ) : tensor (fun _ : Fin n => μ) = μ.iid n := rfl

theorem tensor_factor (f : Fin n → E → ℝ) :
    (tensor p).p.expect (fun w => ∏ i, f i (w i)) = ∏ i, (p i).p.expect (f i) := by
  simp only [ProbDist.expect,tensor_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (p i).p a * f i a)).symm

namespace Marginal

open Function

def avg (i : Fin n) (f : (Fin n → E) → ℝ) (x : Fin n → E) :=
  (p i).p.expect (fun v => f (update x i v))

omit [Fintype E] in
private def swapAt (i : Fin n) : ((Fin n → E) × E) ≃ ((Fin n → E) × E) :=
  let a := fun z : (Fin n → E) × E => (update z.1 i z.2,z.1 i)
  ⟨a,a,fun z => by simp [a],fun z => by simp [a]⟩

theorem avg_adjoint (i : Fin n) (f g : (Fin n → E) → ℝ) :
    (tensor p).p.expect (fun x => avg p i f x * g x) =
      (tensor p).p.expect (fun x => f x * avg p i g x) := by
  let h := fun z : (Fin n → E) × E =>
    (tensor p).p z.1 * (p i).p z.2 * (f z.1 * g (update z.1 i z.2))
  have mass (x : Fin n → E) (v : E) :
      (tensor p).p (update x i v) * (p i).p (x i) = (tensor p).p x * (p i).p v := by
    rw [tensor_apply,tensor_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (p j).p (x j)) (Finset.mem_univ i),update_self]
    have a : ∏ j ∈ Finset.univ.erase i, (p j).p (update x i v j) =
        ∏ j ∈ Finset.univ.erase i, (p j).p (x j) := Finset.prod_congr rfl
      fun j t => by rw [update_of_ne (Finset.mem_erase.mp t).1]
    rw [a]
    ring
  have a := Equiv.sum_comp (swapAt (E := E) i) h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at a
  simp only [h,swapAt,Equiv.coe_fn_mk,mass,update_idem,update_eq_self] at a
  simpa only [ProbDist.expect,avg,Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,
    mul_comm] using a

theorem avg_expect (i : Fin n) (f : (Fin n → E) → ℝ) :
    (tensor p).p.expect (avg p i f) = (tensor p).p.expect f := by
  have h := avg_adjoint p i f (fun _ => 1)
  simp only [avg,ProbDist.expect_const,mul_one] at h
  exact h

theorem avg_comm (i j : Fin n) (f : (Fin n → E) → ℝ) :
    avg p i (avg p j f) = avg p j (avg p i f) := by
  by_cases h : i = j
  · rw [h]
  funext x
  simp only [avg,ProbDist.expect,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  rw [update_comm h,mul_comm ((p i).p w)]

end Marginal

end Rati.Condensation.Law
