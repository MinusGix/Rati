/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RelativeSample
import Rati.Condensation.ReferenceEntropy

/-!
# Restoring a marginal after sampling

A relative error ε can be removed exactly by changing weights.
Every conditional entropy retains at least a fraction 1 − ε.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {A B X Y I : Type} [Fintype A] [Fintype B] [Finite I]
    (ν : Law A) (μ : Law B)

theorem charge_nonneg (f : A → X) (g : A → Y) (a : A) :
    0 ≤ ν.charge f g a := by
  refine sub_nonneg.mpr (log_le_log (ν.mass_pos (fun w => (f w,g w)) a) ?_)
  apply Finset.sum_le_sum
  intro b _
  by_cases h : g b = g a <;> simp [h]
  split <;> simp [ν.p.nonneg]

theorem given_lower {σ : Law A} {a : ℝ} (p : 0 ≤ a) (b : ∀ w, a * ν.p w ≤ σ.p w)
    (f : A → X) (g : A → Y) : a * ν.given f g ≤ σ.given f g := by
  rw [← σ.expect_charge]
  refine (mul_le_mul_of_nonneg_left (σ.given_le_charge ν id f g) p).trans ?_
  rw [ProbDist.expect,ProbDist.expect,Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (b w) (σ.charge_nonneg f g w)

theorem calibrate (y : A → I) (z : B → I) {ε : ℝ} (e : ε ∈ Ioo (0 : ℝ) 1)
    (h : ∀ i, ν.mass y i ∈ Icc ((1 - ε) * μ.mass z i) ((1 + ε) * μ.mass z i)) :
    ∃ σ : Law A, σ.SameLaw y μ z ∧ ∀ w, (1 - ε) * ν.p w ≤ σ.p w := by
  let _ := Fintype.ofFinite I
  let r := fun i => μ.mass z i / ν.mass y i
  have b (w : A) : 1 - ε ≤ r (y w) := by
    apply (le_div_iff₀ (ν.mass_pos y w)).mpr
    have a := mul_le_mul_of_nonneg_left (h (y w)).2 (sub_nonneg.mpr e.2.le)
    linarith only [a,mul_nonneg (sq_nonneg ε) (μ.mass_nonneg z (y w))]
  have pos (w : A) : 0 < ν.p w * r (y w) :=
    mul_pos (ν.pos w) ((sub_pos.mpr e.2).trans_le (b w))
  have point (i) : ν.mass y i * r i = μ.mass z i := by
    by_cases g : ν.mass y i = 0
    · have k := (h i).1
      rw [g] at k
      rw [g,zero_mul]
      exact le_antisymm (μ.mass_nonneg _ _) (nonpos_of_mul_nonpos_right k (sub_pos.mpr e.2))
    exact mul_div_cancel₀ _ g
  have total : ∑ w, ν.p w * r (y w) = 1 := by
    rw [← ν.group_on y Finset.univ (fun _ => Finset.mem_univ _) r]
    simp_rw [point]
    exact μ.mass_sum z
  let σ : Law A := ⟨⟨fun w => ν.p w * r (y w),fun w => (pos w).le,total⟩,pos⟩
  refine ⟨σ,?_,fun w => ?_⟩
  · intro i
    rw [← point i,mass,mass,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w _
    by_cases u : y w = i <;> simp [u,σ]
  change _ ≤ ν.p w * _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (b w) (ν.p.nonneg w)

end Rati.Condensation.Law
