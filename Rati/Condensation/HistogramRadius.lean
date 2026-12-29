/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramArchive

/-!
# Entropy of an integer observation near a fixed center

Pay one bit for the side and charge the absolute distance
against a geometric distribution.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E : Type} [Fintype E] {n : ℕ}

/-- The absolute distance fits in a finite alphabet on both sides. -/
def offset (m : ℕ) (k : Fin (n + 1)) : Bool × Fin (n + m + 1) :=
  (decide (m ≤ k.val),⟨(k.val-m)+(m-k.val),by omega⟩)

theorem offset_injective (m : ℕ) : Function.Injective (offset (n := n) m) := by
  intro k l e
  simp only [offset,Prod.mk.injEq,decide_eq_decide,Fin.mk.injEq] at e
  exact Fin.ext (by omega)

theorem offset_val (m : ℕ) (k : Fin (n + 1)) :
    ((offset m k).2.val : ℝ) = |(k.val:ℝ) - m| := by
  simp only [offset,Nat.cast_add]
  rcases le_total m k.val with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_add,Nat.cast_sub h,
    abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)),neg_sub]

theorem radius (μ : Law E) (k : E → Fin (n + 1)) (m : ℕ) {r : ℝ} (hr : 0 < r)
    (h : μ.p.expect (fun w => |((k w).val : ℝ) - m|) ≤ r) :
    μ.H k ≤ log (2*(r+1)) + 1 := by
  let b := r / (r+1)
  have bp : 0 < b := by unfold b; positivity
  have bo : 1-b = (r+1)⁻¹ := by unfold b; field_simp; ring
  let q := fun y : Bool × Fin (n + m + 1) => b^y.2.val * (1-b) / 2
  have qp (y) : 0 < q y := by unfold q; rw [bo]; positivity
  have qt : ∑ y, q y ≤ 1 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    dsimp only [q]
    rw [← Finset.sum_div,← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun i => b^i),
      geom_sum_mul_neg]
    linarith only [pow_pos bp (n + m + 1)]
  let y := offset m ∘ k
  have eq := μ.H_congr (f := k) (g := y) (fun _ _ => (offset_injective m).eq_iff.symm)
  rw [eq]
  refine (μ.reference_entropy y q (fun a => (qp a).le) (fun w => qp _) qt).1.trans ?_
  have bl : -log b ≤ 1 / r := by
    have a := log_le_sub_one_of_pos (inv_pos.mpr bp)
    rw [log_inv] at a
    refine a.trans_eq ?_
    unfold b
    field_simp
    ring
  have bound (w : E) : -log (q (y w)) ≤ log (2*(r+1)) +
      |((k w).val : ℝ) - m| * (1/r) := by
    have l := mul_le_mul_of_nonneg_left bl (abs_nonneg (((k w).val : ℝ) - m))
    simp only [q,y,Function.comp_apply,bo]
    rw [log_div (by positivity) two_ne_zero,log_mul (by positivity) (by positivity),
      log_pow,log_inv,log_mul two_ne_zero (by positivity)]
    rw [offset_val]
    linarith only [l]
  refine (μ.p.expect_mono bound).trans ?_
  rw [expect_add,expect_const,expect_mul_const]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right h (by positivity :
    0 ≤ 1/r)).trans_eq (by field_simp))

end Rati.Condensation.TwoReader.Histogram
