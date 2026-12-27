/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IntegerWeights

/-!
# Bounded adjustments using geometric progressions of weights

Suppose the basic weights v have no common factor and are
bounded by M. At depth k allow the weights

  v³ M^(2k), v⁵ M^(2k-2), ..., v^(3+2k).

Every discrepancy up to M^(3+2k) can be corrected with signed
counts growing only linearly in k.
-/

noncomputable section
namespace Rati.Condensation.Law.Allocation
open Function

variable {I : Type} [Fintype I] {v : I → ℕ} {M k : ℕ}
    {C D : ℕ}

def top (M k : ℕ) := (M : ℤ) ^ (3 + 2*k)

def layer (v : I → ℕ) (M k : ℕ) (a : Fin (k + 1) × I) :=
  top (v a.2) a.1.val * ((M : ℤ)^2) ^ (k - a.1.val)

theorem top_succ (M k : ℕ) : top M (k + 1) = (M : ℤ)^2 * top M k := by
  rw [top,top,show 3+2*(k+1) = 2 + (3+2*k) by omega,pow_add]

omit [Fintype I] in
theorem layer_succ (v : I → ℕ) (M k : ℕ) (a : Fin (k + 1)) (i : I) :
    layer v M (k+1) (a.castSucc,i) = (M : ℤ)^2 * layer v M k (a,i) := by
  simp only [layer,Fin.val_castSucc]
  rw [show k+1-a.val = (k-a.val)+1 by omega,pow_succ',mul_left_comm]

omit [Fintype I] in
theorem layer_last (v : I → ℕ) (M k : ℕ) (i : I) :
    layer v M k (Fin.last k,i) = top (v i) k := by simp [layer]

private theorem reduce (h : Primitive v) (p : 0 < M) (w : ∀ i, v i ≤ M)
    {x : ℤ} (l : |x| ≤ D * top M (k + 1)) :
    ∃ (d : I → ℤ) (y : ℤ), (∀ i, |d i| ≤ (M : ℤ)^2) ∧
      x = (M : ℤ)^2 * y + ∑ i, top (v i) (k+1) * d i ∧
      |y| ≤ (↑(D + Fintype.card I * M^2) : ℤ) * top M k := by
  obtain ⟨d,y,b,e⟩ := h.digit (3+2*(k+1)) (by positivity : 0 < (M:ℤ)^2) x
  change x = (M:ℤ)^2 * y + ∑ i, top (v i) (k+1) * d i at e
  refine ⟨d,y,b,e,?_⟩
  have a : |∑ i, top (v i) (k+1) * d i| ≤
      Fintype.card I * (top M (k + 1) * (M:ℤ)^2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (by unfold top; positivity : 0 ≤ top (v i) (k+1))]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast w i) _)
      (b i) (abs_nonneg _) (by unfold top; positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℤ)^2)
  rw [← abs_of_nonneg (sq_nonneg (M:ℤ)),← abs_mul,eq_sub_of_add_eq e.symm]
  refine (abs_sub _ _).trans ((add_le_add l a).trans_eq ?_)
  rw [abs_of_nonneg (sq_nonneg _),top_succ]
  push_cast
  ring

private theorem base (h : Primitive v) (M : ℕ) :
    ∃ C : ℕ, M ^ 2 ≤ C ∧ ∀ D : ℕ, Represents (layer v M 0) (D*C) ((D:ℤ) * top M 0) := by
  obtain ⟨b,e⟩ := h.combine 3
  let C := M^2 + M^3 * ∑ i, (b i).natAbs
  refine ⟨C,Nat.le_add_right _ _,fun D x l => ⟨fun i => x*b i.2,fun i => ?_,?_⟩⟩
  · have p : M^3 * (b i.2).natAbs ≤ C :=
      (Nat.mul_le_mul_left _ (Finset.single_le_sum (f := fun i => (b i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.2))).trans (Nat.le_add_left _ _)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans ?_
    rw [mul_assoc,Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (M:ℤ)^3 * |b i.2| ≤ C
    rw [← Int.natCast_natAbs]
    exact_mod_cast p
  rw [Fintype.sum_prod_type,Fin.sum_univ_one]
  simp only [layer,top,Fin.val_zero,tsub_zero,pow_zero,mul_one]
  calc
    _ = x * ∑ i, (v i : ℤ)^3 * b i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ x _
    _ = x := by rw [e,mul_one]

private theorem layer_rep (h : Primitive v) (p : 0 < M) (w : ∀ i, v i ≤ M)
    (b : M ^ 2 ≤ C)
    (a : ∀ D : ℕ, Represents (layer v M 0) (D*C) ((D:ℤ) * top M 0)) (k D : ℕ) (d : 1 ≤ D) :
    Represents (layer v M k) ((D + Fintype.card I * M^2 * k)*C) (D * top M k) := by
  induction k generalizing D with
  | zero => simpa using a D
  | succ k ih =>
    intro x l
    obtain ⟨t,y,u,e,f⟩ := reduce h p w l
    obtain ⟨z,g,o⟩ := ih _ (d.trans (Nat.le_add_right _ _)) y f
    let q := Fin.snoc (α := fun _ : Fin (k+1+1) => I → ℤ) (fun j i => z (j,i)) t
    refine ⟨fun a => q a.1 a.2,?_,?_⟩
    · rintro ⟨j,i⟩
      refine Fin.lastCases ?_ (fun m => ?_) j
      · simp only [q,Fin.snoc_last]
        refine (u i).trans ?_
        have v := b.trans (Nat.le_mul_of_pos_left C
          (d.trans (Nat.le_add_right _ (Fintype.card I * M^2 * (k+1)))))
        exact_mod_cast v
      simp only [q,Fin.snoc_castSucc]
      rw [show D + Fintype.card I * M^2 * (k+1) =
        D + Fintype.card I * M^2 + Fintype.card I * M^2 * k by ring]
      exact g (m,i)
    rw [Fintype.sum_prod_type,Fin.sum_univ_castSucc]
    simp only [q,Fin.snoc_castSucc,Fin.snoc_last,layer_succ,layer_last,mul_assoc,
      ← Finset.mul_sum]
    rw [Fintype.sum_prod_type] at o
    rw [o]
    exact e.symm

theorem Primitive.represent (h : Primitive v) (p : 0 < M) (w : ∀ i, v i ≤ M) :
    ∃ C : ℕ, ∀ k : ℕ, Represents (layer v M k) (C * (k + 1)) (top M k) := by
  obtain ⟨C,b,a⟩ := base h M
  refine ⟨(1 + Fintype.card I * M^2)*C,fun k x l => ?_⟩
  obtain ⟨z,g,e⟩ := layer_rep h p w b a k 1 le_rfl x (by simpa using l)
  refine ⟨z,fun i => (g i).trans ?_,e⟩
  apply Nat.cast_le.mpr
  rw [mul_right_comm _ C]
  apply Nat.mul_le_mul_right
  rw [mul_add,add_mul,one_mul,mul_one]
  omega

end Rati.Condensation.Law.Allocation
