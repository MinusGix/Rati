/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagContactTest
import Rati.Condensation.ParityFlagTrialCheck
import Rati.Condensation.ParityPeak

/-!
# Pinning the first width on a noise interval

A lower bound comes from the AND cost at the left endpoint or from
the least of three trial costs at the right endpoint. An upper bound
comes from the affine score majorant. Only singleton costs need to be
inverted, and we do that by rational inequalities at two proposed widths.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
open Real Set Rati.Learning

open Rati.Condensation.Bracket

open Priority

variable {l n m : Noise} {u v x y w : ℝ}

private theorem side_noise (up : n.p ≤ m.p) (hx : x ∈ Icc (0 : ℝ) 1) :
    side n.p x ≤ side m.p x := by
  simpa only [left_zero] using left_noise up (q := 0) ⟨le_rfl,zero_le_one⟩ hx

theorem trial_floor (lo : l.p ≤ n.p) (hi : n.p ≤ m.p)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (andCost : w ≤ binEntropy l.p / 2) (follow : w ≤ Priority.left m.p x y)
    (firstCost : w ≤ side m.p x) (last : w ≤ joint m.p x y) : w ≤ pinScore n := by
  rcases le_total n.p star.p with a|a
  · rw [pinScore_before n a]
    exact andCost.trans (div_le_div_of_nonneg_right (binEntropy_strictMonoOn.monotoneOn
      ⟨l.pos.le,by linarith only [l.small]⟩ ⟨n.pos.le,by linarith only [n.small]⟩ lo) zero_le_two)
  have b := (pinScore_pinned m (a.trans hi)).sandwich hx hy
  apply le_trans ((le_min (le_min follow firstCost) last).trans b.1)
  rcases hi.eq_or_lt with eq | lt
  · have e : n = m := by cases n; cases m; cases eq; rfl
    rw [e]
  exact (pinScore_falls a lt).le

theorem pin_between (lo : l.p ≤ n.p) (hi : n.p ≤ m.p)
    (hu : 2 * u ∈ Icc (0 : ℝ) 1) (hv : 2 * v ∈ Icc (0 : ℝ) 1)
    (left : side m.p (2 * u) ≤ pinScore n) (right : pinScore n ≤ side l.p (2 * v)) :
    pinMass n ∈ Icc u v := by
  have t := pinScore_budget n
  have h := (marks_le n t hu (y := 0) ⟨le_rfl,zero_le_one⟩
    ((side_noise hi hu).trans left) (by simpa [Priority.left] using t.1)).1
  have e : firstMark n (pinScore n) ≤ 2*v :=
    (fill_le_iff n t zero_lt_one hv).mpr (by
      rw [left_zero]
      exact right.trans (side_noise lo hv))
  rw [pinMass_eq] at h e
  constructor <;> linarith only [h,e]

theorem band_ceiling {p q t r a b : ℝ}
    (hs : Band p q t r a b) (m : n.p ∈ Icc p q) (l : t ≤ w) (u : r ≤ w) : pinScore n ≤ w := by
  obtain ⟨s,v,f,g⟩ := mix_exists m
  exact (hs n s v f g).1.trans ((f.mono l u).trans_eq (f.same w))

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
