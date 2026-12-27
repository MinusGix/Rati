/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordReserve

/-!
# An exact uniform draw from a rational word

If for every prime there are two letters with weights indivisible
by that prime, one finite iid word can supply an exactly uniform
draw on the whole denominator.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Function Allocation
variable {E D : Type} [Fintype E] [Fintype D] {μ : Law E} {W : E → ℕ} {N n : ℕ}

def DrawsUniform (μ : Law E) (N : ℕ) :=
  ∃ (n : ℕ) (_ : 0 < n) (f : (Fin n → E) → Fin N),
    ∀ i, (μ.iid n).mass f i = (N : ℝ)⁻¹

/-- No prime can single out just one exceptional letter. -/
def TwoWeights {E : Type} (W : E → ℕ) :=
  ∀ p : ℕ, p.Prime → ∃ x y, x ≠ y ∧ ¬ p ∣ W x ∧ ¬ p ∣ W y

theorem weight_total (h : ∀ i, (W i : ℝ) = N * μ.p i) : ∑ i, W i = N := by
  apply Nat.cast_injective (R := ℝ)
  simp only [Nat.cast_sum,h,← Finset.mul_sum,μ.p.sum_eq_one,mul_one]

theorem sum_weight (W : E → ℕ) (I : Type) [Fintype I] [DecidableEq I] :
    ∑ x : I → E, weight W x = (↑(∑ e, W e) : ℤ) ^ Fintype.card I := by
  unfold weight
  rw [← Fintype.prod_sum (fun (_ : I) i => (W i : ℤ))]
  simp

omit [Fintype D] in
theorem load_cast (h : ∀ i, (W i : ℝ) = N * μ.p i) (f : (Fin n → E) → D) (d : D) :
    (load (weight W) f d : ℝ) = (N : ℝ)^n * (μ.iid n).mass f d := by
  classical
  unfold load weight
  push_cast
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mass,iid_apply,Finset.mul_sum,mul_ite,mul_zero]

omit [Fintype D] in
private theorem equal_load {I : Type} [Fintype I] [DecidableEq I] (W : E → ℕ) (f : (I → E) → D)
    (e : I ≃ Fin (Fintype.card I)) (d : D) :
    load (weight W) (fun w => f (w ∘ e)) d = load (weight W) f d := by
  classical
  let a := Equiv.arrowCongr e.symm (Equiv.refl E)
  refine Fintype.sum_equiv a _ _ fun w => ?_
  have l : weight W w = weight W (w ∘ e) :=
    (Equiv.prod_comp e (fun i => (W (w i) : ℤ))).symm
  change (if f (w ∘ e) = d then weight W w else 0) =
    (if f (w ∘ e) = d then weight W (w ∘ e) else 0)
  rw [l]

theorem draws_uniform (h : ∀ i, (W i : ℝ) = N * μ.p i) (l : 0 < N)
    (a : TwoWeights W) : μ.DrawsUniform N := by
  classical
  have := μ.nonempty
  let _ : NeZero N := ⟨l.ne'⟩
  obtain ⟨e,_,b⟩ := Finset.exists_max_image Finset.univ W Finset.univ_nonempty
  have p : 0 < W e := by rw [← Nat.cast_pos (α := ℝ),h]; exact mul_pos (by positivity) (μ.pos e)
  have d (k) : (Fintype.card (Fin N) : ℤ) ∣ ∑ x : Index k → E, weight W x := by
    rw [sum_weight,weight_total h,Fintype.card_fin,index_size]
    exact dvd_pow_self _ (by omega)
  obtain ⟨k,f,m,t⟩ := word_partition W (primitive_pairs W a) p
    (fun i => b i (Finset.mem_univ i)) d
  let j := Fintype.equivFin (Index k)
  let n := Fintype.card (Index k)
  let g := fun w : Fin n → E => f (w ∘ j)
  have z (i : Fin N) : (N:ℝ)^n * (μ.iid n).mass g i = (m:ℝ) := by
    rw [← load_cast h,show load (weight W) g i = m from (equal_load W f j i).trans (t i)]
  have u (i r : Fin N) : (μ.iid n).mass g i = (μ.iid n).mass g r :=
    mul_left_cancel₀ (by positivity : (N:ℝ)^n ≠ 0) ((z i).trans (z r).symm)
  refine ⟨n,by unfold n; rw [index_size]; omega,g,fun i => ?_⟩
  have o := (μ.iid n).mass_sum g
  rw [Finset.sum_congr rfl (fun r _ => u r i),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at o
  exact eq_inv_of_mul_eq_one_right o

end Rati.Condensation.Law
