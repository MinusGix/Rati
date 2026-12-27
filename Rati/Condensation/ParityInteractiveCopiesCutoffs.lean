/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesDisclosure
import Rati.Condensation.ParityNoiseInterval
import Rati.Condensation.ParityTrialCosts

/-!
# Three certified cutoffs for optional replies
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

namespace Disclosure

open Rati.Condensation.Bracket
variable {n : Noise} {p q : ℚ} (u : Disclosure)

def lo : ℚ := match u with
  | .split => 0.121721854747892565
  | .bit => 0.135021745992304925
  | .heavy => 0.144604596197151414

def hi : ℚ := match u with
  | .split => 0.121721854747892572
  | .bit => 0.135021745992304932
  | .heavy => 0.144604596197151421

private def width : ℚ := match u with
  | .split => 0.173261555181472414
  | .bit => 0.156098428332400296
  | .heavy => 0.144604596197151417

private def estimate (p q : ℚ) : Bounds :=
  match u with
  | .split => add (Bracket.binary ((1-p)*q))
      (neg (add (Bracket.binary p) (scale p (Bracket.binary q))))
  | .bit => ⟨(1-p)*q-p,(1-p)*q-p⟩
  | .heavy => ⟨q-p,q-p⟩

private theorem holds (a : n.p = p) (b : q ∈ Ioo (0 : ℚ) 1) :
    Holds (u.estimate p q) (u.margin n.p q) := by
  have c := Trial.noise_mem a
  rw [a]
  cases u
  · have d : (1-p)*q ∈ Ioo (0 : ℚ) 1 := ⟨mul_pos (sub_pos.mpr c.2) b.1,
      (mul_le_of_le_one_left b.1.le (sub_le_self _ c.1.le)).trans_lt b.2⟩
    simpa only [margin,estimate,sub_eq_add_neg,Rat.cast_mul,Rat.cast_add,Rat.cast_neg,
      Rat.cast_one] using
        (binary_spec d).add ((binary_spec c).add ((binary_spec b).scale c.1.le)).neg
  · simp [Holds,estimate,margin]
  simp [Holds,estimate,margin]

private theorem sample {m : Noise} (a : n.p = u.lo) (b : m.p = u.hi) :
    0 < u.slack n ∧ u.slack m < 0 := by
  have w : u.width ∈ Ioo (0 : ℚ) 1 := by cases u <;> decide +kernel
  have small : (u.width : ℝ) < 1/2 := by
    cases u <;> norm_num [width]
  have t := Trial.unit w
  obtain ⟨_,s,h,_⟩ := Trial.cost_estimates a w w
  obtain ⟨_,f,g,_⟩ := Trial.cost_estimates b w w
  rw [← a] at s h
  rw [← b] at f g
  have l := (balance_sign n t).1.mp (sub_neg.mpr (s.lt h (by cases u <;> decide +kernel)))
  have r := (balance_sign m t).2.2.mp (sub_pos.mpr (g.lt f (by cases u <;> decide +kernel)))
  have z : Holds ⟨0,0⟩ 0 := by simp [Holds]
  exact ⟨(z.lt (u.holds a w) (by cases u <;> decide +kernel)).trans
      (u.rises n (Rat.cast_pos.mpr w.1) l (balanced_mem n).2),
    (u.rises m (balanced_mem m).1 r small).trans
      ((u.holds b w).lt z (by cases u <;> decide +kernel))⟩

theorem exists_zero : ∃ n : Noise, n.p ∈ Ioo (u.lo : ℝ) u.hi ∧ u.slack n = 0 := by
  let x : Noise := ⟨u.lo,by cases u <;> norm_num [lo],by cases u <;> norm_num [lo]⟩
  let y : Noise := ⟨u.hi,by cases u <;> norm_num [hi],by cases u <;> norm_num [hi]⟩
  have k : x.p < y.p := Rat.cast_lt.mpr (show u.lo < u.hi by cases u <;> decide +kernel)
  have a := u.sample (n := x) (m := y) rfl rfl
  exact Noise.meet (fun _ => 0) u.slack k a.1 a.2
    (fun f hf _ => ⟨continuous_const,u.continuous_slack f hf⟩) |>.imp
      (fun _ z => ⟨z.1,z.2.symm⟩)

/-- Last noise at which this disclosure still fits. -/
def limit := u.exists_zero.choose

theorem bracket : u.limit.p ∈ Ioo (u.lo : ℝ) u.hi := u.exists_zero.choose_spec.1

theorem zero : u.slack u.limit = 0 := u.exists_zero.choose_spec.2

theorem affordable : 0 ≤ u.slack n ↔ n.p ≤ u.limit.p := by
  rcases lt_trichotomy n.p u.limit.p with l|e|h
  · exact iff_of_true (u.zero.symm.trans_le (u.decreases l).le) l.le
  · rw [Noise.p_injective e,u.zero]
    simp
  exact iff_of_false ((u.decreases h).trans_eq u.zero).not_ge h.not_ge

theorem unique (e : u.slack n = 0) : n = u.limit := by
  rcases (u.affordable.mp e.ge).eq_or_lt with k|l
  · exact Noise.p_injective k
  exact False.elim ((u.decreases l).ne (u.zero.trans e.symm))

end Disclosure

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
