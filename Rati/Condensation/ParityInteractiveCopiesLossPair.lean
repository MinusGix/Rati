/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesTasks

/-!
# The two losses that set the optimal randomization
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning Disclosure
namespace Uncertain

variable {q t d : ℝ} {n : Noise} (r : q ∈ Ioo (0 : ℝ) (1 / 2))

include r in
theorem reverse_heavy :
    cost q t d .both .heavy = (1-q)/q * bothCap q t d := by
  have p := r.1
  have a : (1-q)*q ≤ 1 := by nlinarith only [r.2,sq_nonneg q]
  have b : 0 < 2-q := by linarith only [r.2]
  have z : penalty q .both .heavy = (1-q)/q * penalty q .both .rare := by
    rw [both_rare r]
    simp only [penalty,silencePair,silence,↓reduceIte,Bool.true_eq_false,mul_one,min_eq_right a]
    rw [show 1-q+1 = 2-q by ring,show 1-q-(1-q)*q = (1-q)^2 by ring,
      max_eq_right (by positivity),rareLoss]
    field_simp
  rw [← (directions r).2.2.1,cost,cost,z,mul_left_comm]

/-- Losses of the two candidates against each other, in order
mark versus both, then both versus mark. -/
def losses (n : Noise) (t d : ℝ) :=
  let q := rate n
  if n.p ≤ heavy.limit.p then (heavyCap q t d,(1-q)/q * bothCap q t d)
  else (rareCap q t d,bothCap q t d)

theorem losses_eq (n : Noise) (t d : ℝ) :
    losses n t d =
      (cost (rate n) t d (mark n) .both,cost (rate n) t d .both (mark n)) := by
  obtain ⟨a,b,c,_⟩ := directions (t := t) (d := d) (rate_mem n)
  unfold losses mark
  dsimp only
  split
  · rw [a,reverse_heavy (rate_mem n)]
  rw [b,c]

variable (x : 0 < t) (y : 0 < d)
include x y

theorem reverse_lt (n : Noise) :
    cost (rate n) t d .both .rare < cost (rate n) t d .both .heavy := by
  have u := rate_mem n
  obtain ⟨p,g,_,a,_⟩ := order x y u
  rw [(directions u).2.2.1,reverse_heavy u]
  exact lt_mul_of_one_lt_left ((p.trans g).trans_le a)
    ((one_lt_div u.1).mpr (by linarith only [u.2]))

theorem losses_first (z : Disclosure.bit.limit.p < n.p) :
    (losses n t d).1 = regret n t d ∧ 0 < (losses n t d).1 ∧
      (losses n t d).1 ≤ (losses n t d).2 ∧
      ((losses n t d).1 = (losses n t d).2 ↔
       heavy.limit.p < n.p ∧ t/(2-rate n) ≤ d) := by
  have u := rate_mem n
  obtain ⟨p,g,_,a,e⟩ := order x y u
  have b := reverse_lt x y n
  rw [(directions u).2.2.1,reverse_heavy u] at b
  simp only [losses,regret,ite_eq_right z.not_ge]
  split
  · rename_i v
    have l := (g.trans_le a).trans b
    exact ⟨rfl,p,l.le,iff_of_false l.ne (fun f => v.not_gt f.1)⟩
  rename_i v
  exact ⟨rfl,p.trans g,a,⟨fun j => ⟨lt_of_not_ge v,e.mp j.ge⟩,
    fun j => a.antisymm (e.mpr j.2)⟩⟩

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
