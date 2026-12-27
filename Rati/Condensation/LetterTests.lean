/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LetterInverse
import Rati.Condensation.MomentBasis
import Rati.Condensation.ProductEstimates

/-!
# Product moments determine the tests on a finite alphabet

Each letter uses at most one light per possible label. It suffices
to protect that many Boolean coordinates for each observed letter.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open BitMoments Consensus

/-- A table indexed by an auxiliary draw. Average over the index
before testing orthogonality to the inspected input coordinates. -/
def Plan {D E Z : Type} [Fintype D] [Fintype E] [Fintype Z]
    {n m : ℕ} (μ : Law E) (κ : Law D) (α : Law Z) (r s : ℕ)
    (f : (Fin m → E) → Z → Fin n → D) : Prop :=
  ∀ ⦃A : Finset (Fin n)⦄, A.card ≤ s → ∀ g, Uses A g →
    OrthogonalBelow μ (r+1) (fun w =>
      α.p.expect (fun z => g (f w z)) - (κ.iid n).p.expect g)

namespace Frame

variable {D E : Type} [Fintype D] [Fintype E] {n k m r s : ℕ} (F : Frame D n k)
    {μ : Law E} {κ : Law D}

theorem pull {A : Finset (Fin n)} {g : (Fin n → D) → ℝ} (a : Uses A g) :
    Uses ((A ×ˢ univ).image F.index) (fun x => g (F.decode x)) := by
  classical
  intro x y e
  refine a fun i h => ?_
  have q : (fun d => x (F.index (i,d))) = (fun d => y (F.index (i,d))) :=
    funext fun d => e _ (mem_image_of_mem _ (mem_product.mpr ⟨h,mem_univ d⟩))
  let f := fun b : D → Bool => @dite D (∃ d, b d = true) (Classical.propDecidable _)
    (fun p => p.choose) (fun _ => F.base)
  exact congrArg f q

variable [DecidableEq D]
theorem Legal.product {F : Frame D n k} {a : Finset (Fin k)} (h : F.Legal a) :
    ∃ d : Fin (F.sites a).card → D, ∀ κ : Law D,
      (κ.iid n).p.expect (F.test a) = target κ d := by
  obtain ⟨w,b⟩ := h
  let S := F.sites a
  refine ⟨fun i => w (S.equivFin.symm i).val,fun κ => ?_⟩
  rw [F.flat κ a w b]
  exact ((Equiv.prod_comp S.equivFin.symm (fun i => κ.p (w i.val))).trans
    (S.prod_attach (fun j => κ.p (w j)))).symm

theorem complete {Z : Type} [Fintype Z] {α : Law Z} {f : (Fin m → E) → Z → Fin n → D}
    (h : ∀ a : Small k (s * Fintype.card D), OrthogonalBelow μ (r+1)
      (fun w => α.p.expect (fun z => F.test a.val (f w z)) - (κ.iid n).p.expect (F.test a.val))) :
    Plan μ κ α r s f := by
  let P (g : (Fin k → Bool) → ℝ) := OrthogonalBelow μ (r+1)
    (fun w => α.p.expect (fun z => g (F.encode (f w z))) -
      (κ.iid n).p.expect fun x => g (F.encode x))
  have base (a : Finset (Fin k)) (l : a.card ≤ s * Fintype.card D) (c : ℝ) :
      P (fun w => c * allOn a w) := by
    unfold P
    simp only [ProbDist.expect_const_mul]
    simpa only [mul_sub,test] using!
      (h ⟨a,mem_filter.mpr ⟨mem_univ _,l⟩⟩).scale c
  have add (g j) (x : P g) (y : P j) : P (fun w => g w + j w) := by
    intro t l v u
    simp only [ProbDist.expect_add,add_sub_add_comm,add_mul,x l v u,y l v u,add_zero]
  intro A l g a
  have size : ((A ×ˢ univ).image F.index).card + (∅ : Finset (Fin k)).card ≤
      s * Fintype.card D := by
    rw [card_empty,add_zero]
    exact card_image_le.trans (by rw [card_product,card_univ]; exact Nat.mul_le_mul_right _ l)
  have q := BitMoments.expand base add (by simp) size (F.pull a)
  simp only [P,allOn,prod_empty,mul_one,F.decode_encode] at q
  exact q

end Frame

end Rati.Condensation.Law.Marginal.Table
