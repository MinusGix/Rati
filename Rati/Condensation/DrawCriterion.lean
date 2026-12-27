/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.UniformDraw

/-!
# A prime obstruction and the exact uniform draw criterion

Reduce the integer weights to have no common factor.
A uniform draw with at least two outcomes is possible
exactly when no prime singles out an exceptional letter.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Function Allocation
variable {E D : Type} [Fintype E] [Fintype D] {μ : Law E} {W : E → ℕ} {N n : ℕ}

theorem primitive_of_minimal (m : ∀ i, (W i : ℝ) = N * μ.p i) (p : 0 < N)
    (least : ∀ M, 0 < M → HasDenominator M μ.p → N ≤ M) : Primitive W := by
  intro b l
  by_contra! h
  have t : b ∣ N := by
    rw [show N = ∑ i, W i from (weight_total m).symm]
    exact Finset.dvd_sum fun i _ => h i
  have w : 0 < N/b := Nat.div_pos (Nat.le_of_dvd p t) l.pos
  have d : HasDenominator (N/b) μ.p := by
    intro i
    refine ⟨W i/b,?_⟩
    apply mul_left_cancel₀ (by exact_mod_cast l.ne_zero : (b:ℝ) ≠ 0)
    rw [← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,Nat.mul_div_cancel' t,
      Nat.mul_div_cancel' (h i)]
    exact m i
  exact (Nat.div_lt_self p l.one_lt).not_ge (least _ w d)

omit [Fintype E] in
theorem exceptional_weight (r : Primitive W) (h : ¬ TwoWeights W) :
    ∃ (p : ℕ) (a : E), p.Prime ∧ ¬ p ∣ W a ∧ ∀ x, x ≠ a → p ∣ W x := by
  unfold TwoWeights at h
  push Not at h
  obtain ⟨p,l,v⟩ := h
  obtain ⟨a,o⟩ := r p l
  exact ⟨p,a,l,o,fun x e => v a x e.symm o⟩

theorem DrawsUniform.two_weights {M : ℕ} (d : μ.DrawsUniform M) (k : 1 < M)
    (h : ∀ i, (W i : ℝ) = N * μ.p i) (r : Primitive W) : TwoWeights W := by
  classical
  by_contra l
  obtain ⟨p,a,u,v,b⟩ := exceptional_weight r l
  obtain ⟨n,_,f,t⟩ := d
  let _ := Fin.nontrivial_iff_two_le.mpr k
  let w : Fin n → E := fun _ => a
  obtain ⟨i,j⟩ := exists_ne (f w)
  have z : (p : ℤ) ∣ load (weight W) f i := by
    apply Finset.dvd_sum
    intro y _
    split
    · rename_i e
      have o : y ≠ w := fun g => j (e.symm.trans (congrArg f g))
      obtain ⟨m,g⟩ := Function.ne_iff.mp o
      have s : (p : ℤ) ∣ (W (y m) : ℤ) := by exact_mod_cast b _ g
      exact s.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ m))
    exact dvd_zero _
  have d' : load (weight W) f i = load (weight W) f (f w) := by
    apply Int.cast_injective (α := ℝ)
    rw [load_cast h,load_cast h,t,t]
  rw [d',load,← Finset.sum_erase_add _ _ (Finset.mem_univ w),ite_eq_left rfl] at z
  have g : (p : ℤ) ∣ weight W w := by
    refine (dvd_add_right (a := (p : ℤ)) ?_).mp z
    apply Finset.dvd_sum
    intro y e
    obtain ⟨m,g⟩ := Function.ne_iff.mp (Finset.mem_erase.mp e).1
    split
    · have s : (p : ℤ) ∣ (W (y m) : ℤ) := by exact_mod_cast b _ g
      exact s.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ m))
    exact dvd_zero _
  simp only [weight,w,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at g
  exact v (u.dvd_of_dvd_pow (n := n) (by exact_mod_cast g))

theorem draws_iff (h : ∀ i, (W i : ℝ) = N * μ.p i) (l : 1 < N) (r : Primitive W) :
    (∃ q : ℕ, 1 < q ∧ μ.DrawsUniform q) ↔ TwoWeights W := by
  refine ⟨?_,fun a => ⟨N,l,draws_uniform h (by omega) a⟩⟩
  rintro ⟨q,k,d⟩
  exact d.two_weights k h r

end Rati.Condensation.Law
