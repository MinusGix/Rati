/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPhase
import Rati.Condensation.ParityInteractiveCopiesCaps

/-!
# Optimal replies with partial knowledge of the prior
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure

/-- Keep the first speaker, marked report and repeat-on-miss rule
fixed. Only change the reply on a hit. -/
def Repeats (n : Noise) (m : Mode) := m ≠ .full ∧ Allowed n m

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

namespace Uncertain

/-- The smallest possible worst-case Bayes loss against the other
price-optimal answers with that same opening and miss rule. -/
def regret (n : Noise) (t d : ℝ) :=
  if n.p ≤ Disclosure.bit.limit.p then 0 else
  if n.p ≤ heavy.limit.p then heavyCap (rate n) t d else rareCap (rate n) t d

/-- Among the available replies, these minimize worst decision loss. -/
def Robust (n : Noise) (t d : ℝ) (m : Mode) :=
  if n.p ≤ Disclosure.bit.limit.p then m = .bit ∨ m = .split else
  if n.p ≤ heavy.limit.p then m = .heavy else m = .rare ∨ m = .both ∧ t / (2-rate n) ≤ d

variable {t d : ℝ} (x : 0 < t) (y : 0 < d)

include x y

theorem regret_upper (a : Repeats n m) (r : Robust n t d m) (v : Repeats n k) :
    cost (rate n) t d m k ≤ regret n t d := by
  have z := cost_zero (n := n) x y a.1 v.1
  have l := order x y (rate_mem n)
  unfold Robust at r
  unfold regret
  split
  · rename_i b
    rw [ite_eq_left b] at r
    rcases r with rfl|rfl <;> exact (z.mpr (by simp [Mode.covers])).le
  rename_i p
  have e := allowed_late (lt_of_not_ge p) v
  rw [ite_eq_right p] at r
  split
  · rename_i h
    rw [ite_eq_left h] at r
    subst m
    by_cases hit : k = .both
    · subst k
      exact ((directions (t := t) (d := d) (rate_mem n)).1).le
    refine (z.mpr ?_).trans_le l.1.le
    rcases e with rfl|rfl|rfl|⟨rfl,_⟩ <;> first | decide | exact (hit rfl).elim
  rename_i h
  rw [ite_eq_right h] at r
  rcases r with rfl|⟨rfl,tie⟩
  · by_cases hit : k = .both
    · subst k
      exact ((directions (t := t) (d := d) (rate_mem n)).2.1).le
    refine (z.mpr ?_).trans_le (l.1.trans l.2.1).le
    rcases e with rfl|rfl|rfl|⟨rfl,w⟩ <;> first | decide | exact (hit rfl).elim | exact (h w).elim
  by_cases hit : k = .rare
  · subst k
    rw [(directions (rate_mem n)).2.2.1]
    exact l.2.2.2.2.mpr tie
  refine (z.mpr ?_).trans_le (l.1.trans l.2.1).le
  rcases e with rfl|rfl|rfl|⟨rfl,w⟩ <;> first | decide | exact (hit rfl).elim | exact (h w).elim

theorem regret_lower (a : Repeats n m) :
    ∃ k, Repeats n k ∧ regret n t d ≤ cost (rate n) t d m k ∧
      (cost (rate n) t d m k ≤ regret n t d → Robust n t d m) := by
  have b := a.interval
  have v : Repeats n .both := ⟨by decide,allowed_iff.mpr b⟩
  have u : Repeats n .rare := ⟨by decide,allowed_iff.mpr b⟩
  obtain ⟨_,l,s,r,z⟩ := order x y (rate_mem n)
  by_cases h : n.p ≤ Disclosure.bit.limit.p
  · refine ⟨.bit,⟨by decide,allowed_iff.mpr ⟨b,h⟩⟩,?_,?_⟩
    · rw [regret,ite_eq_left h]
      exact cost_nonneg (n := n) x y a.1 (show Mode.bit ≠ .full by decide)
    rw [Robust,regret,ite_eq_left h,ite_eq_left h]
    intro k
    have j := (cost_zero (n := n) x y a.1 (show Mode.bit ≠ .full by decide)).mp
      (le_antisymm k (cost_nonneg (n := n) x y a.1 (show Mode.bit ≠ .full by decide)))
    simpa [Mode.covers] using j
  rcases allowed_late (lt_of_not_ge h) a with rfl|rfl|rfl|⟨rfl,ok⟩
  · refine ⟨.both,v,?_⟩
    rw [(directions (rate_mem n)).2.2.2]
    by_cases j : n.p ≤ heavy.limit.p <;>
      simp [regret,Robust,h,j,s.le,s.not_ge,(l.trans s).le,(l.trans s).not_ge]
  · refine ⟨.rare,u,?_⟩
    rw [(directions (rate_mem n)).2.2.1]
    by_cases j : n.p ≤ heavy.limit.p
    · simp [regret,Robust,h,j,(l.trans_le r).le,(l.trans_le r).not_ge]
    simp [regret,Robust,h,j,r,z]
  · refine ⟨.both,v,?_⟩
    rw [(directions (t := t) (d := d) (rate_mem n)).2.1]
    by_cases j : n.p ≤ heavy.limit.p <;> simp [regret,Robust,h,j,l.le,l.not_ge]
  exact ⟨.both,v,by simp [regret,Robust,h,ok,(directions (t := t) (d := d) (rate_mem n)).1]⟩

omit x y in
theorem exists_robust (b : switchNoise.p ≤ n.p) : ∃ m, Repeats n m ∧ Robust n t d m := by
  by_cases h : n.p ≤ Disclosure.bit.limit.p
  · exact ⟨.bit,⟨by decide,allowed_iff.mpr ⟨b,h⟩⟩,by simp [Robust,h]⟩
  by_cases j : n.p ≤ heavy.limit.p
  · exact ⟨.heavy,⟨by decide,allowed_iff.mpr ⟨b,j⟩⟩,by simp [Robust,h,j]⟩
  exact ⟨.rare,⟨by decide,allowed_iff.mpr b⟩,by simp [Robust,h,j]⟩

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
