/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GreedyWeights

/-!
# Reassigning equal-weight atoms to cancel a discrepancy

A signed representation corrects each class. Subtract the column
sums from one distinguished class to keep the number of atoms of
each weight fixed. The total discrepancy vanishes, so this extra
change preserves the distinguished class's weight.
-/

noncomputable section
namespace Rati.Condensation.Law.Allocation
open Function

variable {S D I : Type} [Fintype S] [Fintype D] [Fintype I]
    {w : S → ℤ} {H P : ℤ} {B : ℕ}
    {a : I → ℤ} {x : D → ℤ}

def reserve (D : Type) [Fintype D] (B : ℕ) := (Fintype.card D + 1) * B

abbrev Slots (D : Type) [Fintype D] (B : ℕ) := Fin (Fintype.card D * reserve D B)

private theorem repair [Nonempty D] (r : Represents a B H)
    (l : ∀ d, |x d| ≤ H) (h : ∑ d, x d = 0) :
    ∃ c : D → I → ℤ, (∀ d i, 0 ≤ c d i) ∧
      (∀ i, ∑ d, c d i = (Fintype.card D * reserve D B : ℤ)) ∧
      ∀ d, ∑ i, a i * c d i = (∑ i, a i) * reserve D B + x d := by
  classical
  choose u b e using fun d => r (x d) (l d)
  let y := fun i => ∑ d, u d i
  have z : ∑ i, a i * y i = 0 := by
    simp only [y,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [e,h]
  let d₀ := Classical.arbitrary D
  let v := fun (d : D) i => u d i - if d = d₀ then y i else 0
  refine ⟨fun d i => (reserve D B : ℤ) + v d i,fun d i => ?_,fun i => ?_,fun d => ?_⟩
  · have k : |y i| ≤ (Fintype.card D : ℤ) * B := by
      refine (Finset.abs_sum_le_sum_abs (fun d => u d i) _).trans ?_
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun d _ => b d i)
    have f := b d i
    have p : 0 ≤ (Fintype.card D : ℤ) * B := by positivity
    simp only [reserve,Nat.cast_mul,Nat.cast_add,add_mul,one_mul,v]
    rw [abs_le] at k f
    split <;> omega
  · simp [v,y,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have u' : ∑ i, a i * v d i = x d := by
    by_cases p : d = d₀
    · simp only [v,p,ite_true,mul_sub,Finset.sum_sub_distrib,e,z,sub_zero]
    simp only [v,p,ite_false,sub_zero,e]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,u']

private theorem assign {m : ℕ} (c : D → ℤ) (p : ∀ d, 0 ≤ c d)
    (l : ∑ d, c d = m) (w : ℤ) :
    ∃ f : Fin m → D, ∀ d, load (fun _ => w) f d = w * c d := by
  classical
  have h : Fintype.card (Fin m) = Fintype.card (Σ d, Fin (c d).toNat) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    apply Nat.cast_injective (R := ℤ)
    simp only [Nat.cast_sum,Int.toNat_of_nonneg (p _),l]
  let e := Fintype.equivOfCardEq h
  refine ⟨Sigma.fst ∘ e,fun d => ?_⟩
  calc
    _ = ∑ x : (Σ d, Fin (c d).toNat), if x.1 = d then w else 0 :=
      Equiv.sum_comp e (fun x => if x.1 = d then w else 0)
    _ = _ := by
      rw [Fintype.sum_sigma,Finset.sum_eq_single d]
      · simp [Int.toNat_of_nonneg (p _),mul_comm]
      · intro i _ ne
        simp [ne]
      simp

theorem reassign [Nonempty D] (r : Represents a B H)
    (l : ∀ d, |x d| ≤ H) (h : ∑ d, x d = 0) :
    ∃ f : I × Slots D B → D, ∀ d,
      load (a ∘ Prod.fst) f d = (∑ i, a i) * reserve D B + x d := by
  classical
  obtain ⟨c,p,e,t⟩ := repair r l h
  choose f u using fun i => assign (m := Fintype.card D * reserve D B)
    (fun d => c d i) (fun d => p d i) (by rw [Nat.cast_mul,e]) (a i)
  refine ⟨fun w => f w.1 w.2,fun d => ?_⟩
  rw [← t d,load,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => u i d

end Rati.Condensation.Law.Allocation
