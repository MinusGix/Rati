/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LetterIndicators
import Rati.Condensation.MomentSampler

/-!
# Reusing Boolean inversion on the feasible indicator sets

If a correction is zero on impossible moments, the inverse never
uses the decoding of an impossible set. Duplicate rows in the
initial reserve are harmless.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open BitMoments

namespace Frame
variable {D : Type} [DecidableEq D] {n k r : ℕ} {F : Frame D n k}

theorem Legal.inverse {a : Small k r} (h : F.Legal a.val) (j : Small k r) :
    ∑ u : Small k r, coeff a.val u.val * F.test j.val (F.decode (bits u.val)) =
      if a = j then 1 else 0 := by
  refine Eq.trans (sum_congr rfl fun u _ => ?_) (BitMoments.inverse a j)
  by_cases b : u.val ⊆ a.val
  · rw [test,(h.subset b).decode]
  · rw [coeff,ite_eq_right b,zero_mul,zero_mul]

theorem adjust_identity {u : Small k r → ℝ}
    (h : ∀ i, ¬F.Legal i.val → u i = 0) (j : Small k r) :
    ∑ s, adjust u s * F.test j.val (F.decode (bits s.val)) = u j := by
  simp only [adjust,sum_mul,mul_assoc]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun i _ => ?_)
    (show (∑ i, u i * if i = j then 1 else 0) = u j by simp [mul_ite])
  by_cases b : F.Legal i.val
  · rw [← mul_sum,b.inverse j]
  · simp only [h _ b,zero_mul,sum_const_zero]

variable (F)

theorem test_degree (s : Small k r) : Degree r (F.test s.val) :=
  .term ((F.card_sites _).trans (size s)) (F.uses _)

theorem flat [Fintype D] (κ : Law D) (s : Finset (Fin k)) (x : Fin n → D)
    (a : ∀ i ∈ s, F.encode x i = true) :
    (κ.iid n).p.expect (F.test s) = ∏ i ∈ F.sites s, κ.p (x i) := by
  let f (i : Fin n) (d : D) : ℝ :=
    if i ∈ F.sites s then (if d = x i then 1 else 0) else 1
  have e : F.test s = fun w => ∏ i, f i (w i) := by
    funext w
    unfold f
    rw [Fintype.prod_ite_mem (F.sites s) (fun i => if w i = x i then (1:ℝ) else 0),test,
      allOn,prod_boole,prod_boole]
    have l : (∀ i ∈ s, F.encode w i = true) ↔ (∀ i ∈ F.sites s, w i = x i) := by
      constructor
      · intro b i m
        obtain ⟨j,h,rfl⟩ := mem_image.mp m
        exact (of_decide_eq_true (b j h)).2.trans (of_decide_eq_true (a j h)).2.symm
      · intro b j m
        have d := b _ (mem_image_of_mem (fun j => (F.index.symm j).1) m)
        rw [encode,d]
        exact a j m
    split_ifs <;> first | rfl | tauto
  have v (i) : κ.p.expect (f i) = if i ∈ F.sites s then κ.p (x i) else 1 := by
    by_cases u : i ∈ F.sites s
    · simp [f,u,ProbDist.expect]
    simp [f,u]
  rw [e,iid_factor]
  simp_rw [v]
  rw [Fintype.prod_ite_mem]

end Frame

end Rati.Condensation.Law.Marginal.Table
