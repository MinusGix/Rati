/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPreference

/-!
# The best fixed reply when the two-bit prior is known
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure
namespace Prior

/-- The sharp worst loss with a specified prior. Only the mass
of agreement a and disagreement b on the marked row occur. -/
def regret (n : Noise) (a b : ℝ) :=
  let q := rate n
  if n.p ≤ Disclosure.bit.limit.p then 0 else
  if n.p ≤ heavy.limit.p then q^2 * min a (b*q) else q^2 * (1-q) * min a b

/-- After the heavy mark is lost, mark the less likely state. -/
def Robust (n : Noise) (a b : ℝ) (m : Mode) :=
  if n.p ≤ Disclosure.bit.limit.p then m = .bit ∨ m = .split else
  if n.p ≤ heavy.limit.p then m = .heavy else m = .rare ∧ b ≤ a ∨ m = .both ∧ a ≤ b

variable {n : Noise} {m k : Mode} {a b : ℝ} (x : 0 < a) (y : 0 < b)

include x y

theorem upper (h : Repeats n m) (r : Robust n a b m) (u : Repeats n k) :
    priorCost (rate n) a b m k ≤ regret n a b := by
  have z := (cost_zero (rate_mem n) x y h.1 u.1).mpr
  have p := (rate_mem n).1
  have e := sub_pos.mpr ((rate_mem n).2.trans (by norm_num : (1 : ℝ)/2 < 1))
  simp only [Robust,regret] at r ⊢
  split
  · rename_i d
    rw [ite_eq_left d] at r
    exact (z (by unfold Mode.covers; tauto)).le
  rename_i d
  rw [ite_eq_right d] at r
  have l := allowed_late (lt_of_not_ge d) u
  split
  · rename_i g
    rw [ite_eq_left g] at r
    subst m
    by_cases v : k = .both
    · subst k
      exact (price_heavy (rate_mem n) a b).le
    exact (z (by unfold Mode.covers; tauto)).trans_le (by positivity)
  rename_i g
  rw [ite_eq_right g] at r
  rcases r with ⟨rfl,f⟩|⟨rfl,f⟩
  · by_cases v : k = .both
    · subst k
      rw [price_rare (rate_mem n)]
      exact (preferred (rate_mem n) x y).2.mpr f
    exact (z (by unfold Mode.covers; tauto)).trans_le (by positivity)
  by_cases v : k = .rare
  · subst k
    rw [price_both (rate_mem n),min_comm (a * _),min_comm a]
    exact (preferred (rate_mem n) y x).2.mpr f
  exact (z (by unfold Mode.covers; tauto)).trans_le (by positivity)

theorem lower (h : Repeats n m) :
    ∃ k, Repeats n k ∧ regret n a b ≤ priorCost (rate n) a b m k ∧
      (priorCost (rate n) a b m k ≤ regret n a b → Robust n a b m) := by
  have v := h.interval
  have c : Repeats n .both := ⟨by decide,allowed_iff.mpr v⟩
  have u : Repeats n .rare := ⟨by decide,allowed_iff.mpr v⟩
  by_cases d : n.p ≤ Disclosure.bit.limit.p
  · have l : Repeats n .bit := ⟨by decide,allowed_iff.mpr ⟨v,d⟩⟩
    have r := cost_nonneg (rate_mem n) x y h.1 l.1
    refine ⟨.bit,l,by simpa [regret,d] using r,?_⟩
    simp only [Robust,regret,ite_eq_left d]
    intro t
    have j := (cost_zero (rate_mem n) x y h.1 l.1).mp (le_antisymm t r)
    simp [Mode.covers] at j
    tauto
  have l := allowed_late (lt_of_not_ge d) h
  by_cases g : n.p ≤ heavy.limit.p
  · by_cases r : m = .heavy
    · subst m
      exact ⟨.both,c,by simp [regret,Robust,d,g,price_heavy (rate_mem n)]⟩
    have e := early_challenge (rate_mem n) x y (small_rate v)
      (show m = .stop ∨ m = .both ∨ m = .rare by tauto)
    exact ⟨.heavy,⟨by decide,allowed_iff.mpr ⟨v,g⟩⟩,by
      simp only [regret,ite_eq_right d,ite_eq_left g]
      exact ⟨e.le,fun z => (e.not_ge z).elim⟩⟩
  rcases l with rfl|rfl|rfl|⟨_,t⟩
  · have e : rate n^2 * (1-rate n) * min a b < rate n^2 * min a b :=
      mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right (sq_pos_of_pos (rate_mem n).1)
        (sub_lt_self 1 (rate_mem n).1)) (lt_min x y)
    exact ⟨.both,c,by simp [regret,Robust,d,g,price_stop (rate_mem n),e.le,e.not_ge]⟩
  · refine ⟨.rare,u,?_⟩
    have z := preferred (rate_mem n) y x
    simpa [regret,Robust,d,g,price_both (rate_mem n),min_comm] using And.intro z.1 z.2.mp
  · refine ⟨.both,c,?_⟩
    have z := preferred (rate_mem n) x y
    simpa [regret,Robust,d,g,price_rare (rate_mem n)] using And.intro z.1 z.2.mp
  exact (g t).elim

omit x y in
theorem exists_robust (v : switchNoise.p ≤ n.p) : ∃ m, Repeats n m ∧ Robust n a b m := by
  by_cases d : n.p ≤ Disclosure.bit.limit.p
  · exact ⟨.bit,⟨by decide,allowed_iff.mpr ⟨v,d⟩⟩,by simp [Robust,d]⟩
  by_cases g : n.p ≤ heavy.limit.p
  · exact ⟨.heavy,⟨by decide,allowed_iff.mpr ⟨v,g⟩⟩,by simp [Robust,d,g]⟩
  rcases le_total a b with t|t
  · exact ⟨.both,⟨by decide,allowed_iff.mpr v⟩,by simp [Robust,d,g,t]⟩
  exact ⟨.rare,⟨by decide,allowed_iff.mpr v⟩,by simp [Robust,d,g,t]⟩

end Prior

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
