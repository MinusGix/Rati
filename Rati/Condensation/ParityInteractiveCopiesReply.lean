/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesOpening
import Rati.Condensation.ParityDialogueTests

/-!
# The two possible widths of an optimal reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Parallel Function
variable {S : Type} [Finite S] {n : Noise} {μ : Law Bool} {i j : Binary.Report}
  {g : Bool → Binary.Report → S} {z : S}

theorem bit_ceiling (n : Noise) : value n ≤ Priority.left n.p (rate n) 1 :=
  (below_full n).trans (Dialogue.full_le n (min_le_left _ _))

theorem only_early (h : Priority.left n.p (rate n) 1 ≤ value n) :
    n.p ≤ switchNoise.p := by
  by_contra! a
  exact (cheaper_pair a).not_ge ((Dialogue.full_le n (show rate n ≤ _ from min_le_left _ _)).trans
    (h.trans_eq (late a.le)))

theorem only_late (h : joint n.p (rate n) (rate n) ≤ value n) :
    switchNoise.p ≤ n.p := by
  by_contra! a
  have k := (balance_sign n (unit n)).1.mpr ((before a.le).trans_lt (rates_lt a))
  exact (sub_neg.mp k).not_ge h

theorem short (n : Noise) : rate n < 1 :=
  (rate_mem n).2.trans (by norm_num)

theorem miss_false (u : Binary.Report → Bool) : miss u false = u := by
  funext j
  cases e : u j <;> simp [miss,hit,e]

/-- The most frequent response after a miss can exclude either
the whole bit or just one report. Joint dependence precludes
silence. The entropy cost precludes all intermediate widths. -/
theorem replies (a : μ.p i.2 = rate n)
    (cheap : Axis.cost n (Axis.ofMask μ) (Axis.ofMask μ)
      (Dialogue.talk (Binary.event i) g) ≤ value n) :
    ∃ z, (n.p ≤ switchNoise.p ∧ width (Axis.ofMask μ) (miss (g false) z) = 1) ∨
      (switchNoise.p ≤ n.p ∧ ∃ j, μ.p j.2 = rate n ∧ miss (g false) z = Binary.event j) := by
  let x := Axis.ofMask μ
  let u := Binary.event i
  let s := Dialogue.talk u g
  have e : width x u = rate n := (event_width μ i).trans a
  have w : width x (miss u false) = rate n := by rw [miss_false,e]
  obtain ⟨z,pop⟩ := Dialogue.reply_popular n x x u g false (w.trans_lt (short n))
    ((cost_fst n x x s).trans (cheap.trans (by rw [w]; exact bit_ceiling n)))
  let v := miss (g false) z
  have k : width x v ≤ 1 := by unfold v; rw [miss_mass]; linarith only [pop]
  have l := w.trans_le (unit n).2
  have A := (Dialogue.focus_cost n x x u g false z l k).trans ((cost_fst n x x s).trans cheap)
  have J := (Dialogue.focus_joint n x x u g false z l k).trans
    ((show (Local.tableCosts n x x s).2.2 ≤ Axis.cost n x x s from le_max_right _ _).trans cheap)
  rw [w] at A J
  refine ⟨z,?_⟩
  rcases k.eq_or_lt with r|r
  · exact .inl ⟨only_early (by rwa [show width x (miss (g false) z) = 1 from r] at A),r⟩
  have small : width x v < 1 / 2 := by
    by_contra! h
    rcases h.eq_or_lt with t|t
    · exact (half n).not_ge ((congrArg (Priority.left n.p (rate n)) t).trans_le A)
    exact (left_between n (unit n).2 (by norm_num : (0:ℝ) ≤ 1/2) t r).not_ge
      (A.trans (le_min (half n).le (bit_ceiling n)))
  have h : Weak.HasEvent μ (rate n) := by
    refine ⟨fun b => decide (b = i.2),?_⟩
    simp [Law.mass,a]
  have read : Reads s u v := by
    intro b hb j k eq
    apply miss_factors (g false) z
    simpa [s,Dialogue.talk,hb] using eq
  have live : Live n μ (value n) (width x u) := ⟨e.le,fun _ => ⟨le_rfl,h⟩⟩
  have b := (later (binary μ) live ((rate_mem n).1.trans_eq e.symm) small read cheap).1
  have eq : width x v = rate n := b.eq_or_lt.resolve_right fun m =>
    (below_joint n).not_gt ((joint_strict_right n (short n) k (unit n).2 m).trans_le J)
  refine .inr ⟨only_late (by simpa only [← eq] using J),?_⟩
  exact singleton h b ((rate_mem n).1.trans_eq eq.symm)

omit [Finite S] in
theorem full_reply (a : μ.p i.2 = rate n)
    (cheap : Axis.cost n (Axis.ofMask μ) (Axis.ofMask μ)
      (Dialogue.talk (Binary.event i) g) ≤ value n)
    (h : width (Axis.ofMask μ) (miss (g false) z) = 1) :
    ∀ w v, Dialogue.talk (Binary.event i) g w = Dialogue.talk (Binary.event i) g v ↔
      Local.flags (Binary.event i) Prod.fst w = Local.flags (Binary.event i) Prod.fst v := by
  let x := Axis.ofMask μ
  let u := Binary.event i
  let v := miss (g false) z
  let s := Dialogue.talk u g
  have e : width x u = rate n := (event_width μ i).trans a
  have k : width x v = 1 := h
  have split : FactorsThrough (Local.flags u v) s := by
    simpa only [miss_false] using Dialogue.focused u g false z
  have c : (Local.tableCosts n x x s).1 ≤ Priority.left n.p (width x u) (width x v) :=
    (cost_fst n x x s).trans (cheap.trans (by rw [e,k]; exact bit_ceiling n))
  have r := Dialogue.rigid n x x (e.trans_le (unit n).2) k.le split c
    ((cost_snd n x x s).trans (cheap.trans_eq (congrArg (side n.p) e.symm)))
  have p := Dialogue.reply_pure n x x (e.trans_lt (short n)) k.le
    (((Axis.table n x x).given_refine Prod.fst split).1.trans c)
  rw [k] at p
  have t : ∀ a b, v a = v b ↔ a.1 = b.1 := p.bit x
  intro w y
  rw [r w y]
  change Local.flags u v w = Local.flags u v y ↔ Local.flags u Prod.fst w = Local.flags u Prod.fst y
  cases b : u w.1 <;> cases d : u y.1 <;> simp [Local.flags,Local.reply,b,d,t]

/-- If the two small tests disagree about which bit to mark,
the single double-miss rectangle already exceeds the budget. -/
theorem aligned_reply (a : μ.p i.2 = rate n) (b : μ.p j.2 = rate n)
    (cheap : Axis.cost n (Axis.ofMask μ) (Axis.ofMask μ)
      (Dialogue.talk (Binary.event i) g) ≤ value n)
    (h : miss (g false) z = Binary.event j) : i = j := by
  apply Prod.ext _ (face_unique a b)
  by_contra ne
  let x := Axis.ofMask μ
  let u := Binary.event i
  let v := Binary.event j
  let s := Dialogue.talk u g
  have c (w) : s w = (false,z) ↔ Parallel.send u v w = (false,false) := by
    simp only [s,Dialogue.talk,Parallel.send,Prod.mk.injEq,v,← h]
    cases u w.1 <;> simp [miss,hit]
  have e := term_bound n x x u v s (false,z) (false,false) c
  have k : term n x x u v (false,false) ≤ value n :=
    e.trans ((show (Local.tableCosts n x x s).2.2 ≤ Axis.cost n x x s from
      le_max_right _ _).trans cheap)
  have flip (w : Binary.Report → Bool) : hit w false = fun l => !w l := by
    funext l
    cases r : w l <;> simp [hit,r]
  have q : rate n ∈ Ioo (0 : ℝ) 1 := ⟨(rate_mem n).1,short n⟩
  have bound := (below_joint n).trans_lt (joint_lt_opposite n q q)
  simp only [term,flip,Local.rate_compl,u,v,x,Local.rate_ofMask,Binary.event_rate,a,b] at k
  revert ne k
  cases i.1 <;> cases j.1
  · simp
  · simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte, Bool.true_eq_false,
      sub_zero, imp_false, not_le, forall_const]
    rw [Local.rect_flip,Local.rect_joint]
    exact bound
  · simp only [Bool.true_eq_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte,
      sub_zero, imp_false, not_le, forall_const]
    rw [Local.rect_swap,Local.rect_flip,Local.rect_joint]
    exact bound
  simp

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
