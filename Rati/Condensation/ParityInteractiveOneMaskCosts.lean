/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskQuestions
import Rati.Condensation.ParityInteractiveOneOrder
import Rati.Condensation.ParityDialogueTests
import Rati.Condensation.ParityParallelHeavyRect

/-!
# The costs of answering on a hit, on a miss, or never
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

open Local

variable {U : Type} [Fintype U] {μ : Law U} {n : Noise} {q : ℝ}
  {u : Bool × U → Bool}

/-- Work on the original, possibly very large first mask. -/
abbrev raw (n : Noise) (μ : Law U) {S : Type} (s : World U Unit → S) :=
  tableCosts n (Axis.ofMask μ) (Axis.ofMask (uniform Unit)) s

private theorem residual_hit (p a b : ℝ) (e : a = 0 ∨ b = 0) :
    residual p (1-a) (1-b) 0 1 = rect p (1-a) (1-b) 1 1 := by
  simp only [Local.residual,sub_sub_cancel,pure_row p a b _ _ e,add_zero]

theorem hit_costs (n : Noise) (k : Pure (Axis.ofMask μ) u q) :
    raw n μ (record u false true) =
      (q/2 * binEntropy n.p,side n.p q,joint n.p q 0) := by
  let x := Axis.ofMask μ
  let y := Axis.ofMask (uniform Unit)
  have a : rate y Prod.fst false = 0 := (rate_zero y).mpr fun _ e => e
  have b : rate y Prod.fst true = 1 := (rate_one y).mpr fun _ e => e
  have c : rect n.p 1 (1-q) 1 1 = joint n.p q 0 := by
    simpa only [sub_zero] using rect_joint n.p q 0
  have d : Local.single n.p q 0 = side n.p q := by
    rw [← single_pure]
    unfold Local.single
    ring
  refine (tableCosts_congr n x y (hit_eq u)).trans ?_
  simp only [tableCosts,Local.given_left,Local.given_right,Local.H_eq,← residual_eq,a,b,
    rate_compl]
  rw [single_compl]
  rcases k with ⟨l,h⟩|⟨l,h⟩
  · rw [l,h,residual_hit _ _ _ (.inl rfl),sub_zero,c,single_pure]
    simp [follow,mix,binEntropy_one_sub]
    ring
  rw [l,h,residual_hit _ _ _ (.inr rfl),sub_zero,rect_symm,c,d]
  simp [follow,mix,binEntropy_one_sub]
  ring

theorem miss_costs (n : Noise) (k : Pure (Axis.ofMask μ) u q) :
    raw n μ (record u true false) =
      (Priority.left n.p q 1,side n.p q,0) := by
  let y := Axis.ofMask (uniform Unit)
  have b : Pure y Prod.fst 1 :=
    .inl ⟨(rate_zero y).mpr (fun _ e => e),(rate_one y).mpr (fun _ e => e)⟩
  rw [miss_eq]
  have h := Dialogue.ordered_one _ y (s := flags u Prod.fst) k b (fun _ _ => Iff.rfl)
  exact (h.costs n _ _).trans (reply_costs n _)

theorem stop_costs (n : Noise) (k : Pure (Axis.ofMask μ) u q) :
    raw n μ (record u false false) = (0,side n.p q,joint n.p q 0) := by
  have a : OneWay.Test (Axis.ofMask μ) (record u false false) q := ⟨_,k,stop_eq u⟩
  rw [raw,a.costs n,markCosts,show side n.p 0 = 0 by simp [side]]

theorem always_cost (n : Noise) (μ : Law U) (u : Bool × U → Bool) :
    (raw n μ (record u true true)).1 = binEntropy n.p := by
  have h : Bit (Axis.ofMask (uniform Unit)) Prod.fst := fun _ _ => Iff.rfl
  rw [both_eq,raw,Parallel.first_cost,h.price n _ _]

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
