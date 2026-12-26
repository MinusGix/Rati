/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySweep
import Rati.Condensation.ParityPeakCertificate

/-!
# A kernel-checked rational iteration for the crossing

The computed decimal fixed point and its accuracy as an approximation
to the real crossing are separate theorems. The latter follows directly
from a single enclosure of the four costs.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Sweep
open Real Set Rati.Condensation.Bracket

namespace Decimal
open Trial

/-- Rational proposals use twenty decimal places. -/
abbrev Triple := ℚ × ℚ × ℚ

def realPoint (z : Triple) : Point := (z.1,z.2.1,z.2.2)

def nearest (q : ℚ) : ℚ :=
  let s : ℚ := 10^20
  ((s*q + 1/2).floor : ℚ) / s

def midpoint (b : Bounds) := (b.lo+b.hi)/2

/-- The same correction as in the real iteration. Take midpoints of
outward estimates, then round each coordinate to the nearest decimal. -/
def next (z : Triple) : Triple :=
  let p := z.1
  let x := z.2.1
  let y := z.2.2
  let a := midpoint (Bracket.binary p)/2
  let b := midpoint (otherB p x)
  let c := midpoint (firstB p x y)
  let j := midpoint (ln 2) - 2*a + c + b - midpoint (totalB p x y)
  let e := correction a b c j
  (nearest (p+e.1),nearest (x+e.2.1),nearest (y+e.2.2))

def run (k : ℕ) : Triple := next^[k] (0.16,1/8,1/7)

/-- These are proposed digits. The equality below checks
all sixteen updates, starting from the original rational example. -/
def proposed : Triple :=
  (0.15895568287411615723,0.12673699299473831725,0.14718598574409702332)

theorem run_sixteen : run 16 = proposed := by decide +kernel

theorem stable : next proposed = proposed := by decide +kernel

theorem stable_after {k : ℕ} (h : 16 ≤ k) : run k = proposed := by
  induction k, h using Nat.le_induction with
  | base => exact run_sixteen
  | succ k _ ih =>
    rw [run,Function.iterate_succ_apply',← run,ih,stable]

/-- Any in-box triple can be checked without trusting the iteration.
The four costs enclose the peak, all three parameters, and the result
of one further exact update. -/
theorem enclose {z : Triple} {l u : ℚ} (h : InBox (realPoint z))
    (ok : checkPeak z.1 z.2.1 z.2.2 l u) :
    binEntropy star.p / 2 ∈ Icc (l : ℝ) u ∧
    dist (realPoint z) root ≤ 10/9 * ((u : ℝ)-l) ∧
    dist (step (realPoint z)) root ≤ ((u : ℝ)-l)/9 := by
  refine ⟨(peak_bound ok).1,?_⟩
  rw [checkPeak,decide_eq_true_eq] at ok
  obtain ⟨hp,hq,hr,ll,hh⟩ := ok
  let n : Noise := ⟨z.1,Rat.cast_pos.mpr hp.1,by simpa using (Rat.cast_lt (K := ℝ)).mpr hp.2⟩
  have k := peakEstimate_spec (n := n) (p := z.1) rfl hq hr
  have w : peakSpread n z.2.1 z.2.2 ≤ (u : ℝ) - l :=
    sub_le_sub (k.2.trans (Rat.cast_le.mpr hh)) ((Rat.cast_le.mpr ll).trans k.1)
  have b := spread_bound n z.2.1 z.2.2 h
  exact ⟨b.1.trans (mul_le_mul_of_nonneg_left w (by norm_num)),
    b.2.trans (div_le_div_of_nonneg_right w (by norm_num))⟩

/-- The printed triple is within 9·10⁻¹⁹ of the real answer in every
coordinate, even without using the fixed point of the rounded map. -/
theorem precise :
    binEntropy star.p / 2 ∈ Icc (0.21896704948339120325 : ℝ) 0.21896704948339120405 ∧
    dist (realPoint proposed) root < 0.0000000000000000009 ∧
    dist (step (realPoint proposed)) root < 0.00000000000000000009 := by
  have t := enclose (z := proposed) (l := 0.21896704948339120325)
    (u := 0.21896704948339120405) (by norm_num [box_iff,realPoint,proposed])
    (by decide +kernel)
  norm_num at t ⊢
  exact ⟨t.1,t.2.1.trans_lt (by norm_num),t.2.2.trans_lt (by norm_num)⟩

/-- The actual rational calculation inherits the exact certificate. -/
theorem accuracy {k : ℕ} (h : 16 ≤ k) :
    dist (realPoint (run k)) root < 0.0000000000000000009 := by
  rw [stable_after h]
  exact precise.2.1

end Decimal

/-- The global noise error bar does not extend to all coordinates.
Even twice the spread can miss the second mark on the half-square. -/
theorem outside_box (n : Noise) (p : n.p = 0.119) :
    2 * peakSpread n 0.287 0.5 < |0.5 - star.r| := by
  have e := Trial.peakEstimate_spec (n := n) (p := 0.119) (q := 0.287) (r := 0.5)
    (by rw [p]; norm_num) (by decide +kernel) (by decide +kernel)
  have l := (Rat.cast_le (K := ℝ)).mpr (show
    0.182 ≤ (Trial.peakEstimate 0.119 0.287 0.5).lo by decide +kernel)
  have u := (Rat.cast_le (K := ℝ)).mpr (show
    (Trial.peakEstimate 0.119 0.287 0.5).hi ≤ 0.358 by decide +kernel)
  have a := l.trans e.1
  have b := e.2.trans u
  norm_num at a b
  have r : star.r ≤ 0.1475 := star.other.2.le.trans (by norm_num [rHi])
  unfold peakSpread
  linarith only [a,b,r,le_abs_self (0.5-star.r)]

end Rati.Condensation.NoisyParity.Masks.Priority.Sweep
