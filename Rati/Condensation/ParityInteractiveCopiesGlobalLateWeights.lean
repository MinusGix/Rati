/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateLaw

/-!
# Spending uncertain prior mass on one of four rows
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData)

/-- Weights under all contaminations of the given size. -/
def weights := (fun w : ProbDist Quad ℝ => w.prob) '' Uncertain.contamination l.n l.c

theorem basic (u o : Bool) (i : Quad) :
    (1-l.c)*(square l.n).p (state u o i) = four l.a l.b l.b l.a i := by
  obtain ⟨x,y⟩ := i
  cases x <;> cases y <;> cases u <;> cases o <;> simp [four,a,b,state,face,square,cell]

theorem error_bound {f : Quad → ℝ} {δ : ℝ} (u o : Bool) (cap : ∀ i, f i ≤ δ)
    {w : Quad → ℝ} (h : w ∈ l.weights) :
    ∑ i, w (state u o i) * f i ≤
      l.a*(f (false, false)+f (true, true)) + l.b*(f (false, true)+f (true, false)) + l.c*δ := by
  obtain ⟨w,⟨v,r⟩,rfl⟩ := h
  have t : ∑ i, v (state u o i)*f i ≤ δ := by
    have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (cap i) (v.nonneg (state u o i)))
    rwa [← Finset.sum_mul,← sum_states u o v.prob,v.sum_eq_one,one_mul] at a
  change ∑ i, w (state u o i) * f i ≤ _
  simp only [r,basic,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left t l.c0)).trans_eq ?_
  rw [sum_four]
  simp only [four]
  ring

variable {S T : Type} [Fintype S] [Fintype T] {K : Channel Quad S ℝ}
  {L : Channel Quad T ℝ} {G : Channel S T ℝ}

theorem simulate {f : Quad → ℝ} {δ ε : ℝ} (u o : Bool) (cap : ∀ i, f i ≤ δ)
    (err : ∀ i, tvDist (L (state u o i)) (G.comp K (state u o i)) ≤ f i)
    (e : l.a * (f (false, false) + f (true, true)) + l.b * (f (false, true) + f (true, false)) +
      l.c * δ ≤ ε) : K.SimulatesOn L l.weights ε := by
  refine ⟨G,fun w h => ?_⟩
  have p : ∀ x, 0 ≤ w x := by obtain ⟨w,_,rfl⟩ := h; exact w.nonneg
  rw [Channel.meanError,sum_states u o]
  exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (err i) (p _))).trans
    ((l.error_bound u o cap h).trans e)

/-- A lower-bound task can allocate the entire uncertain fraction
to the two agreement states. -/
theorem assign {A D : ℝ} (u o : Bool) (x : l.a ≤ A) (y : l.a ≤ D)
    (s : A + D = 2 * l.a + l.c) :
    ∃ w ∈ l.weights, ∀ i, w (state u o i) = four A l.b l.b D i := by
  obtain ⟨z,f,h⟩ : ∃ z ∈ Icc (0 : ℝ) 1, A-l.a = l.c*z := by
    rcases l.c0.eq_or_lt with a|a
    · exact ⟨0,by norm_num,by linarith only [x,y,a,s]⟩
    exact ⟨(A-l.a)/l.c,⟨div_nonneg (sub_nonneg.mpr x) a.le,
      (div_le_one a).mpr (by linarith only [s,y])⟩,(mul_div_cancel₀ _ a.ne').symm⟩
  let v : ProbDist Quad ℝ := ProbDist.mix z f.1 f.2 (ProbDist.dirac (state u o (true,true)))
    (ProbDist.dirac (state u o (false,false)))
  let w := ProbDist.mix l.c l.c0 l.range.2 (square l.n).p v
  refine ⟨w.prob,⟨w,⟨v,fun _ => rfl⟩,rfl⟩,?_⟩
  have e := (show Function.Involutive (state u o) from involution u o).injective
  rintro ⟨i,j⟩
  cases i <;> cases j <;>
    simp only [w,v,ProbDist.mix_apply,ProbDist.dirac_apply,e.eq_iff,basic,four,Prod.mk.injEq,
      Bool.false_eq_true,Bool.true_eq_false,and_self,false_and,true_and,↓reduceIte] <;>
    linarith only [s,h]

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
