/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesEntropy
import Rati.Condensation.ParityInteractiveCopiesReply

/-!
# An entropy budget characterizes all optimal replies
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Parallel
variable {S : Type} {n : Noise} {μ : Law Bool} {i : Binary.Report} {m : Mode}
  {s : World Bool Bool → S}

abbrev raw (n : Noise) (μ : Law Bool) (s : World Bool Bool → S) :=
  Local.tableCosts n (Axis.ofMask μ) (Axis.ofMask μ) s

theorem full_ordered (a : μ.p i.2 = rate n) :
    Dialogue.Ordered (Axis.ofMask μ) (Axis.ofMask μ) (record i .full) (rate n) 1 := by
  let x := Axis.ofMask μ
  have l : Pure x (Binary.event i) (rate n) := by
    simp only [Parallel.Pure,x,Local.rate_ofMask,Binary.event_rate,a]
    cases i.1 <;> simp
  have b : Pure x Prod.fst 1 :=
    .inl ⟨(rate_zero x).mpr (fun _ e => e),(rate_one x).mpr (fun _ e => e)⟩
  exact Dialogue.ordered_one x x l b (record_full i)

theorem full_costs (a : μ.p i.2 = rate n) :
    raw n μ (record i .full) = (Priority.left n.p (rate n) 1,value n,0) :=
  ((full_ordered a).costs n _ _).trans (OneMask.reply_costs n _)

theorem repeat_costs [Finite S] {g : Bool → Binary.Report → S}
    (a : μ.p i.2 = rate n)
    (k : ∀ w z, g false w = g false z ↔ Binary.event i w = Binary.event i z) :
    raw n μ (Dialogue.talk (Binary.event i) g) =
    (Priority.left n.p (rate n) (rate n) + rate n / 2 * (row n μ i).H (g true),
      value n,joint n.p (rate n) (rate n)) := by
  let x := Axis.ofMask μ
  have c : raw n μ (Local.flags (Binary.event i) (Binary.event i)) =
      Dialogue.prices n (rate n) (rate n) := by
    apply Dialogue.aligned_costs
    simp only [Local.Aligned,Local.rate_ofMask,Binary.event_rate,a]
    cases i.1 <;> simp
  refine (extra n x x (show ∀ j, Binary.event i j = true ↔ j = i by simp [Binary.event])
    k).trans ?_
  rw [show Local.tableCosts n x x (Local.flags (Binary.event i) (Binary.event i)) = _
    from c,show x.marginal.p i = μ.p i.2 / 2 from weight μ i,a]
  rfl

theorem mark_costs (a : μ.p i.2 = rate n) (h : m ≠ .full) :
    raw n μ (record i m) =
    (Priority.left n.p (rate n) (rate n) + rate n / 2 * entropy n m,
      value n,joint n.p (rate n) (rate n)) := by
  rw [record,repeat_costs a (on_miss i h),show reply i m true = probe i m by rfl,
    probe_entropy a]

theorem budget {x : ℝ} :
    Priority.left n.p (rate n) (rate n) + rate n / 2 * x ≤ value n ↔ x ≤ allowance n := by
  have k : value n = Priority.left n.p (rate n) (rate n) + rate n / 2 * allowance n := by
    unfold value Priority.left side allowance
    ring
  rw [k,add_le_add_iff_left,mul_le_mul_iff_right₀ (half_pos (rate_mem n).1)]

theorem exact_costs (a : μ.p i.2 = rate n) (h : Allowed n m) :
    let c := raw n μ (record i m)
    c.2.1 = value n ∧
      ((c.1 = value n ∧ c.2.2 = 0) ∨ (c.1 ≤ value n ∧ c.2.2 = value n)) := by
  dsimp only
  rcases h with ⟨rfl,p⟩|⟨l,p,k⟩
  · rw [full_costs a]
    exact ⟨rfl,.inl ⟨by rw [early p,before p,Dialogue.full_eq],rfl⟩⟩
  rw [mark_costs a l]
  exact ⟨rfl,.inr ⟨budget.mpr k,by change joint _ _ _ = side _ _; rw [after p,balanced_joint]⟩⟩

theorem price_iff (a : μ.p i.2 = rate n) :
    maxExcess (raw n μ (record i m)) = value n ↔ Allowed n m := by
  constructor
  · intro c
    have k := maxExcess_le.mp c.le
    by_cases h : m = .full
    · subst m
      rw [full_costs a] at k
      exact .inl ⟨rfl,only_early k.1⟩
    rw [mark_costs a h] at k
    exact .inr ⟨h,only_late k.2.2,budget.mp k.1⟩
  intro h
  obtain ⟨t,l|r⟩ := exact_costs a h
  · have p : 0 ≤ value n := side_nn n (unit n)
    rw [maxExcess,t,l.1,l.2,max_self,max_eq_left p]
  rw [maxExcess,t,r.2,max_eq_right r.1,max_self]

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
