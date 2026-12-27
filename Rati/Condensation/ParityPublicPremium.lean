/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicRisk

/-!
# The largest amount two actions can miss

At the actual prior every decision gain is at most the best
binary gain plus a constant depending only on the source noise.
The bound is simultaneous over all attainable observations.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState Rati.Math

variable (n : Noise) {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z]
    (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ)
    {ε : ℝ}

def bonus := Tent.premium (max 0 (room n))

theorem bonus_nonneg : 0 ≤ bonus n := Tent.premium_nonneg (le_max_left _ _)

theorem bonus_eq :
    bonus n = (max 0 (1 - 3 * n.p)) ^ 2 / (8 * (2 - 3 * n.p)) := by
  rw [bonus,Tent.premium,room]
  rcases le_total 0 (1 - 3 * n.p) with h|h
  · rw [max_eq_right h,max_eq_right (div_nonneg h zero_le_two)]
    have m : 0 < 2 - 3 * n.p := by linarith only [h]
    have l : 0 < 1 + 2 * ((1 - 3 * n.p) / 2) := by linarith only [h]
    field_simp
    ring
  rw [max_eq_left h,max_eq_left (by linarith only [h] : (1 - 3 * n.p) / 2 ≤ 0)]
  simp

private theorem two_guesses (h : ε ∈ upperBounds (binarySet n K L)) (f : 0 < room n)
    {a b t u : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (i : t ∈ Icc 0 1) (j : u ∈ Icc 0 1)
    (o : t ≤ u) (s : a + b = 1 - n.p)
    (x : a * t + b * u ≤ 1 / 2) (y : a * (1 - t) + b * (1 - u) ≤ 1 / 2) :
    a * diff n K L t + b * diff n K L u ≤ ε + bonus n := by
  rcases le_or_gt (diff n K L t) 0 with c|c
  · have r := scale_bound n K L h j q (by linarith only [s,p])
      (by linarith only [x,mul_nonneg p i.1])
      (by linarith only [y,mul_nonneg p (sub_nonneg.mpr i.2)])
    linarith only [r,mul_nonpos_of_nonneg_of_nonpos p c,bonus_nonneg n]
  rcases le_or_gt (diff n K L u) 0 with d|d
  · have r := scale_bound n K L h i p (by linarith only [s,q])
      (by linarith only [x,mul_nonneg q j.1])
      (by linarith only [y,mul_nonneg q (sub_nonneg.mpr j.2)])
    linarith only [r,mul_nonpos_of_nonneg_of_nonpos q d,bonus_nonneg n]
  have m := mass_pos n
  have e : a / (1 - n.p) + b / (1 - n.p) = 1 := by rw [← add_div,s,div_self m.ne']
  have g : shift n t ≤ shift n u := by
    exact sub_le_sub (mul_le_mul_of_nonneg_left o m.le) le_rfl
  have r : a / (1 - n.p) * shift n t + b / (1 - n.p) * shift n u ∈
      Icc (room n) (span n - room n) := by
    have w : a / (1 - n.p) * shift n t + b / (1 - n.p) * shift n u =
        a * t + b * u - n.p / 2 := by
      unfold shift
      rw [mul_sub,mul_sub (b / _),← mul_assoc,← mul_assoc (b / _) (1 - n.p),
        div_mul_cancel₀ _ m.ne',div_mul_cancel₀ _ m.ne']
      linarith only [congrArg (· * (n.p / 2)) e]
    rw [w,room,span]
    constructor <;> linarith only [s,x,y]
  have l := Tent.chord f (by linarith only [room_lt n]) (room_le n)
    (informative n K L c).1 g (informative n K L d).2
    (div_nonneg p m.le) (div_nonneg q m.le) e r
    (risk_profile K _) (risk_profile L _) (risk_bound n K L h)
  rw [← scaled_diff,← scaled_diff,← mul_assoc,← mul_assoc (b / _) (1 - n.p),
    div_mul_cancel₀ _ m.ne',div_mul_cancel₀ _ m.ne'] at l
  rwa [bonus,max_eq_right f.le]

theorem full_bound (h : ε ∈ upperBounds (binarySet n K L)) :
    ε + bonus n ∈ upperBounds
      ((K.comp (bitChannel n)).gains (L.comp (bitChannel n)) (prior n).prob) := by
  rcases le_or_gt (room n) 0 with f|f
  · have u := high n (available n K) (available n L)
      (by unfold room at f; linarith only [f])
    exact fun _ b => (u.2.2 b).trans ((h u.1).trans (le_add_of_nonneg_right (bonus_nonneg n)))
  rw [← fixed_iff _ (prior n).nonneg,mean_iff n (available n K) (available n L),
    diagonal_readout,diagonal_readout]
  apply (family_iff _ _ (Band.convex _ _ _) (band_nonneg n)).mpr
  intro w d i j o a b p q x y
  exact two_guesses n K L h f p q (knot_mem _ i) (knot_mem _ j) o
    (by linarith only [x,y,d.2]) (x.trans_le (band_le n d false)) (y.trans_le (band_le n d true))

theorem bound {K : Channel (Bool × Bool) Y ℝ} {L : Channel (Bool × Bool) Z ℝ}
    (k : Available n K) (l : Available n L) (h : ε ∈ upperBounds (values n Bool K L)) :
    ε + bonus n ∈ upperBounds (K.gains L (prior n).prob) := by
  obtain ⟨G,rfl⟩ := (attainable_iff_bit n _).mp k
  obtain ⟨H,rfl⟩ := (attainable_iff_bit n _).mp l
  exact full_bound n G H h

end Rati.Condensation.NoisyParity.Words.Public
