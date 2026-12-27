/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesLosses
import Rati.Condensation.ParityInteractiveCopiesPhase

/-!
# Choosing an optimal reply before the future decision is known
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure

/-- Keep the first speaker, marked report and repeat-on-miss rule
fixed. Only change the reply on a hit. -/
def Repeats (n : Noise) (m : Mode) := m ≠ .full ∧ Allowed n m

/-- The smallest possible worst-case Bayes loss against the other
price-optimal answers with that same opening and miss rule. -/
def regret (n : Noise) :=
  if n.p ≤ Disclosure.bit.limit.p then 0 else
  if n.p ≤ heavy.limit.p then heavyLoss (rate n) else rareLoss (rate n)

/-- Among the available replies, these minimize worst decision loss. -/
def Robust (n : Noise) (m : Mode) :=
  if n.p ≤ Disclosure.bit.limit.p then m = .bit ∨ m = .split else
  if n.p ≤ heavy.limit.p then m = .heavy else m = .rare ∨ m = .both

variable {n : Noise} {m k : Mode}

theorem Repeats.interval (a : Repeats n m) : switchNoise.p ≤ n.p := by
  obtain ⟨h,p⟩ := a
  rw [allowed_iff] at p
  cases m <;> first | exact (h rfl).elim | exact p | exact p.1

theorem allowed_late (h : Disclosure.bit.limit.p < n.p) (a : Repeats n m) :
    m = .stop ∨ m = .both ∨ m = .rare ∨ m = .heavy ∧ n.p ≤ heavy.limit.p := by
  have e := (order_limits.2.1.trans h).not_ge
  obtain ⟨t,u⟩ := a
  rw [allowed_iff] at u
  cases m
  · exact (t rfl).elim
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr ⟨rfl,u.2⟩))
  · exact (h.not_ge u.2).elim
  exact (e u.2).elim

theorem regret_upper (a : Repeats n m) (r : Robust n m) (v : Repeats n k) :
    penalty (rate n) m k ≤ regret n := by
  have z := penalty_zero (rate_mem n) a.1 v.1
  have l := loss_order (rate_mem n)
  unfold Robust at r
  unfold regret
  split
  · rename_i b
    rw [ite_eq_left b] at r
    exact (z.mpr (by unfold Mode.covers; tauto)).le
  rename_i p
  have e := allowed_late (lt_of_not_ge p) v
  rw [ite_eq_right p] at r
  split
  · rename_i h
    rw [ite_eq_left h] at r
    subst m
    by_cases d : k = .both
    · subst k
      exact (heavy_both (rate_mem n)).le
    exact (z.mpr (by unfold Mode.covers; tauto)).trans_le l.1.le
  rename_i h
  rw [ite_eq_right h] at r
  rcases r with rfl|rfl
  · by_cases d : k = .both
    · subst k
      exact (rare_both (rate_mem n)).le
    exact (z.mpr (by unfold Mode.covers; tauto)).trans_le (l.1.trans l.2.1).le
  by_cases d : k = .rare
  · subst k
    exact (both_rare (rate_mem n)).le
  exact (z.mpr (by unfold Mode.covers; tauto)).trans_le (l.1.trans l.2.1).le

theorem regret_lower (a : Repeats n m) :
    ∃ k, Repeats n k ∧ regret n ≤ penalty (rate n) m k ∧
      (penalty (rate n) m k ≤ regret n → Robust n m) := by
  have b := a.interval
  have v : Repeats n .both := ⟨by decide,allowed_iff.mpr b⟩
  have u : Repeats n .rare := ⟨by decide,allowed_iff.mpr b⟩
  obtain ⟨_,l,t⟩ := loss_order (rate_mem n)
  by_cases h : n.p ≤ Disclosure.bit.limit.p
  · refine ⟨.bit,⟨by decide,allowed_iff.mpr ⟨b,h⟩⟩,?_,?_⟩
    · rw [regret,ite_eq_left h]
      exact penalty_nonneg (rate_mem n).1.le _ _
    rw [Robust,regret,ite_eq_left h,ite_eq_left h]
    intro k
    have j := (penalty_zero (rate_mem n) a.1 (show Mode.bit ≠ .full by decide)).mp
      (le_antisymm k (penalty_nonneg (rate_mem n).1.le _ _))
    simp [Mode.covers] at j
    tauto
  rcases allowed_late (lt_of_not_ge h) a with rfl|rfl|rfl|⟨rfl,x⟩
  · refine ⟨.both,v,?_⟩
    rw [stop_both (rate_mem n)]
    by_cases j : n.p ≤ heavy.limit.p <;>
      simp [regret,Robust,h,j,t.le,t.not_ge,(l.trans t).le,(l.trans t).not_ge]
  · refine ⟨.rare,u,?_⟩
    rw [both_rare (rate_mem n)]
    by_cases j : n.p ≤ heavy.limit.p <;> simp [regret,Robust,h,j,l.le,l.not_ge]
  · refine ⟨.both,v,?_⟩
    rw [rare_both (rate_mem n)]
    by_cases j : n.p ≤ heavy.limit.p <;> simp [regret,Robust,h,j,l.le,l.not_ge]
  exact ⟨.both,v,by simp [regret,Robust,h,x,heavy_both (rate_mem n)]⟩

theorem exists_robust (b : switchNoise.p ≤ n.p) : ∃ m, Repeats n m ∧ Robust n m := by
  by_cases h : n.p ≤ Disclosure.bit.limit.p
  · exact ⟨.bit,⟨by decide,allowed_iff.mpr ⟨b,h⟩⟩,by simp [Robust,h]⟩
  by_cases j : n.p ≤ heavy.limit.p
  · exact ⟨.heavy,⟨by decide,allowed_iff.mpr ⟨b,j⟩⟩,by simp [Robust,h,j]⟩
  exact ⟨.rare,⟨by decide,allowed_iff.mpr b⟩,by simp [Robust,h,j]⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
