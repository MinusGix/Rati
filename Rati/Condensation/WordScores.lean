/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedScores
import Rati.Condensation.OrthogonalBlocks

/-!
# Testing integer scores throughout the probability simplex

The original law has full support. A real specialization of its
ring of masses can lie on the boundary, so allow zero weights here.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Sampling
open Finset Function Rati.Learning

open BitPoly
variable {E : Type} [Fintype E] {m n : ℕ} {p : E → ℝ}

def simplex (E : Type) [Fintype E] : Set (E → ℝ) :=
  Set.Icc 0 1 ∩ {p | ∑ e, p e = 1}

theorem compact_simplex (E : Type) [Fintype E] : IsCompact (simplex E) :=
  isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem mem_simplex (a : ∀ i, 0 ≤ p i) (b : ∑ i, p i = 1) : p ∈ simplex E :=
  ⟨⟨a,fun i => (single_le_sum (f := p) (fun j _ => a j) (mem_univ i)).trans_eq b⟩,b⟩

theorem source_mem (σ : Law E) : σ.p.prob ∈ simplex E :=
  mem_simplex σ.p.nonneg σ.p.sum_eq_one

def value (p : E → ℝ) (f : (Fin m → E) → ℤ) :=
  ∑ w, (∏ i, p (w i)) * (f w : ℝ)

theorem value_source (σ : Law E) (f : (Fin m → E) → ℤ) :
    value σ.p f = (σ.iid m).p.expect (fun w => f w) := rfl

theorem value_cts (f : (Fin m → E) → ℤ) : Continuous (fun p => value p f) := by
  unfold value
  fun_prop

theorem value_const (h : p ∈ simplex E) (c : ℤ) :
    value p (fun _ : Fin m → E => c) = c := by
  have t : ∑ i, p i = 1 := h.2
  rw [value,← sum_mul,← Fintype.prod_sum (κ := fun _ : Fin m => E) (fun _ e => p e)]
  simp [t]

theorem value_sub (p : E → ℝ) (f g : (Fin m → E) → ℤ) :
    value p (fun w => f w - g w) = value p f - value p g := by
  simp only [value,Int.cast_sub,mul_sub,sum_sub_distrib]

theorem value_add (p : E → ℝ) (f g : (Fin m → E) → ℤ) :
    value p (fun w => f w + g w) = value p f + value p g := by
  simp only [value,Int.cast_add,mul_add,sum_add_distrib]

theorem value_scale (p : E → ℝ) (c : ℤ) (f : (Fin m → E) → ℤ) :
    value p (fun w => c * f w) = c * value p f := by
  simp only [value,Int.cast_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem value_blocks (p : E → ℝ) (f : (Fin m → E) → ℤ) (g : (Fin n → E) → ℤ) :
    value p (fun w : Fin (m+n) → E =>
      f (w ∘ firstBlock m n) * g (w ∘ lastBlock m n)) = value p f * value p g := by
  rw [value,← Equiv.sum_comp (append E m n),Fintype.sum_prod_type,value,value,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [append_first,append_last,Int.cast_mul,← Equiv.prod_comp finSumFinEquiv,Fintype.prod_sum_type]
  simp only [append_apply,Sum.elim_inl,Sum.elim_inr]
  ring

theorem value_pad (h : p ∈ simplex E) (f : (Fin m → E) → ℤ) (n : ℕ) :
    value p (fun w => f (w ∘ firstBlock m n)) = value p f := by
  simpa only [mul_one,value_const h,Int.cast_one] using
    value_blocks p f (fun _ : Fin n → E => 1)

end Rati.Condensation.Law.Marginal.Arithmetic.Sampling
