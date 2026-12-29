/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ChangePrior
import Rati.Learning.ProductMoments

/-!
# Reweighting a finite extension under linear constraints

Within each fibre we may transfer signed mass. If such transfers
control the constraints independently, any compatible first moments
admit one linear lifting rule. Near the reference law all the
lifted masses remain positive.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

open ProbDist

variable {E F I : Type} [Fintype E] [Fintype F]
    {μ : Law E} {ν : Law F} {p : F → E}

theorem Push.conditional_mean (h : ν.Push μ p) (f : F → ℝ) :
    μ.p.expect (fun a => (h.conditional a).expect f) = ν.p.expect f := by
  classical
  simp only [ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Push.conditional,ite_mul,mul_ite,← mul_assoc,mul_div_cancel₀ _ (μ.pos _).ne']

theorem Push.conditional_fixed (h : ν.Push μ p) (a : E) (f : E → ℝ) :
    (h.conditional a).expect (f ∘ p) = f a := by
  classical
  rw [← (h.conditional a).expect_const (f a)]
  apply Finset.sum_congr rfl
  intro w _
  by_cases e : p w = a <;> simp [conditional,e]

/-- The rows of `K` may be signed. Their average is positive at the
reference distribution and has the right marginal at every distribution. -/
structure SignedLift (μ : Law E) (ν : Law F) (p : F → E) (K : E → F → ℝ) : Prop where
  center : ∀ b, μ.p.expect (fun a => K a b) = ν.p b
  projects : ∀ a (f : E → ℝ), (∑ b, K a b * f (p b)) = f a

/-- A right inverse on the subspace of transfers within fibres. -/
def FibreDirections (p : F → E) (d : I → F → ℝ) [DecidableEq I] :=
  ∀ i, ∃ v : F → ℝ, (∀ g : E → ℝ, ∑ b, v b * g (p b) = 0) ∧
    ∀ j, ∑ b, v b * d j b = if i = j then 1 else 0

theorem Push.signed_lift [Finite I] [DecidableEq I] (h : ν.Push μ p)
    {d : I → F → ℝ} (free : FibreDirections p d)
    (t : I → E → ℝ) (eq : ∀ i, μ.p.expect (t i) = ν.p.expect (d i)) :
    ∃ K, SignedLift μ ν p K ∧ ∀ a i, ∑ b, K a b * d i b = t i a := by
  classical
  let _ := Fintype.ofFinite I
  choose v fix dual using free
  let c (i : I) (a : E) := t i a - (h.conditional a).expect (d i)
  have zero (i : I) : μ.p.expect (c i) = 0 := by
    unfold c
    rw [expect_sub,eq,h.conditional_mean,sub_self]
  let K (a : E) (b : F) := h.conditional a b + ∑ i, c i a * v i b
  have eval (a : E) (g : F → ℝ) : ∑ b, K a b * g b =
      (h.conditional a).expect g + ∑ i, c i a * ∑ b, v i b * g b := by
    simp only [K,add_mul,Finset.sum_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
    exact congrArg ((h.conditional a).expect g + ·) Finset.sum_comm
  refine ⟨K,⟨fun b => ?_,fun a g => ?_⟩,fun a i => ?_⟩
  · have z : μ.p.expect (fun a => h.conditional a b) = ν.p b := by
      simpa [ProbDist.expect,mul_ite] using h.conditional_mean (fun u => if u = b then 1 else 0)
    simp only [K,expect_add,z]
    rw [expect_sum _ (fun i a => c i a * v i b)]
    simp [expect_mul_const,zero]
  · simpa only [comp_apply,h.conditional_fixed,fix,mul_zero,Finset.sum_const_zero,add_zero]
      using eval a (g ∘ p)
  rw [eval]
  simp [dual,c]

end Rati.Condensation.Law
