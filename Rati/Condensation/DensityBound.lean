/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Translation
import Rati.Condensation.BinaryRecord

/-!
# A product bound for the two posterior probabilities of a label
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E X Y S : Type} [Fintype E] (μ : Law E)

/-- Every joint atom has mass at most K times its mass under
the product of the two marginal laws. -/
def DensityBound (x : E → X) (y : E → Y) (K : ℝ) : Prop :=
  ∀ a b, μ.mass (fun e => (x e,y e)) (a,b) ≤ K * μ.mass x a * μ.mass y b

variable {μ} {x : E → X} {y : E → Y} {K : ℝ}

theorem DensityBound.swap (h : μ.DensityBound x y K) : μ.DensityBound y x K := by
  intro a b
  have e : μ.mass (fun w => (y w,x w)) (a,b) = μ.mass (fun w => (x w,y w)) (b,a) := by
    unfold mass
    apply Finset.sum_congr rfl
    intro w _
    by_cases e : y w = a <;> by_cases f : x w = b <;> simp [e,f]
  rw [e,mul_right_comm]
  exact h b a

theorem DensityBound.product (h : μ.DensityBound x y K) (f : X → ℝ) (g : Y → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b) :
    μ.p.expect (fun w => f (x w)*g (y w)) ≤
      K * μ.p.expect (f ∘ x) * μ.p.expect (g ∘ y) := by
  classical
  let u := Finset.univ.image x
  let v := Finset.univ.image y
  have a := μ.group_on (fun w => (x w,y w)) (u ×ˢ v)
    (fun w => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ w),
      Finset.mem_image_of_mem y (Finset.mem_univ w)⟩) (fun z => f z.1*g z.2)
  simp only [ProbDist.expect,Function.comp_apply,← a,← μ.group x f,← μ.group y g]
  rw [Finset.sum_product,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  linarith only [mul_le_mul_of_nonneg_right (h i j) (mul_nonneg (hf i) (hg j))]

variable (μ) (s : E → S) (z : S) (x : E → X)

theorem posterior_nonneg (a : X) : 0 ≤ μ.posterior s x a z :=
  div_nonneg (μ.mass_nonneg _ _) (μ.mass_nonneg _ _)

theorem posterior_weight (a : X) :
    μ.mass x a * μ.posterior s x a z = μ.mass (fun e => (s e,x e)) (z,a) := by
  by_cases h : 0 < μ.mass x a
  · rw [posterior,mul_div_cancel₀ _ h.ne']
  have k := (μ.mass_nonneg x a).antisymm (not_lt.mp h)
  have lt : ¬ 0 < μ.mass (fun e => (s e,x e)) (z,a) := by
    intro e
    obtain ⟨w,hw⟩ := (μ.mass_pos_iff _ _).mp e
    exact h ((μ.mass_pos_iff _ _).mpr ⟨w,congrArg Prod.snd hw⟩)
  rw [← k,zero_mul]
  exact (μ.mass_nonneg _ _).antisymm (not_lt.mp lt)

theorem posterior_le_one (a : X) : μ.posterior s x a z ≤ 1 := by
  by_cases h : 0 < μ.mass x a
  · rw [posterior,div_le_one h]
    unfold mass
    apply Finset.sum_le_sum
    intro w _
    by_cases k : s w = z <;> by_cases e : x w = a <;> simp [k,e,μ.p.nonneg]
  rw [posterior,← (μ.mass_nonneg x a).antisymm (not_lt.mp h),div_zero]
  exact zero_le_one

theorem posterior_mean :
    μ.p.expect (fun w => μ.posterior s x (x w) z) = μ.mass s z := by
  classical
  rw [ProbDist.expect,← μ.group x (fun a => μ.posterior s x a z)]
  simp only [posterior_weight]
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases e : s w = z <;> simp [e]

end Rati.Condensation.Law
