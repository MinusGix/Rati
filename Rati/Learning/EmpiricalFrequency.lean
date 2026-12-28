/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.FiniteSample

/-!
# Empirical frequencies and event probabilities

The sampling law and the observed frequencies may both have zero
coordinates.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Real Set Rati.Learning

variable {E I : Type*} [Fintype E] (μ : ProbDist E ℝ)

open Classical in
def chance (P : E → Prop) := μ.expect (fun w => if P w then 1 else 0)

theorem chance_nonneg (P : E → Prop) : 0 ≤ μ.chance P := by
  rw [← μ.expect_const 0]
  exact μ.expect_mono fun _ => by split <;> norm_num

theorem chance_mono {P Q : E → Prop} (h : ∀ w, P w → Q w) : μ.chance P ≤ μ.chance Q := by
  apply μ.expect_mono
  intro w
  split
  · rename_i good
    rw [ite_eq_left (h w good)]
  split <;> norm_num

theorem chance_or (P Q : E → Prop) :
    μ.chance (fun w => P w ∨ Q w) ≤ μ.chance P + μ.chance Q := by
  unfold chance
  rw [← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro w
  by_cases h : P w <;> by_cases t : Q w <;> simp [h,t]

theorem chance_union [Fintype I] (P : I → E → Prop) :
    μ.chance (fun w => ∃ i, P i w) ≤ ∑ i, μ.chance (P i) := by
  classical
  unfold chance ProbDist.expect
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  apply Finset.sum_le_sum
  intro w _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg w)
  have h (i : I) (_ : i ∈ Finset.univ) : (0 : ℝ) ≤ if P i w then 1 else 0 := by
    split <;> norm_num
  dsimp only
  split
  · rename_i yes
    obtain ⟨i,t⟩ := yes
    simpa only [ite_eq_left t] using (Finset.single_le_sum h (Finset.mem_univ i))
  exact Finset.sum_nonneg h

theorem chance_zero {P : E → Prop} (h : ∀ w, ¬ P w) : μ.chance P = 0 := by
  simp [chance,h]

variable {N : ℕ} [NeZero N]

open Classical in
/-- Empirical frequencies of a nonempty sample. -/
def empirical (w : Fin N → E) := (ProbDist.uniform (R := ℝ)).map w

theorem empirical_expect (w : Fin N → E) (f : E → ℝ) :
    (empirical w).expect f = (N : ℝ)⁻¹ * ∑ i, f (w i) := by
  classical
  rw [empirical,ProbDist.expect_map]
  simp [ProbDist.expect,Finset.mul_sum]

theorem empirical_map {X : Type*} [Fintype X] [DecidableEq X]
    (w : Fin N → E) (x : E → X) :
    (empirical w).map x = empirical (x ∘ w) := by
  ext t
  simp only [empirical,ProbDist.map_apply,Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (w i)]
  · simp
  · intro v _ h
    simp [Ne.symm h]
  simp

variable (n : ℕ)

/-- Different tests are allowed at different positions. -/
theorem iid_factor (f : Fin n → E → ℝ) :
    (μ.iid n).expect (fun w => ∏ i, f i (w i)) =
      ∏ i, μ.expect (f i) := by
  rw [ProbDist.expect]
  simp only [iid_apply,← Finset.prod_mul_distrib,ProbDist.expect]
  exact (Fintype.prod_sum (fun i a => μ a * f i a)).symm

end Rati.Learning.ProbDist
