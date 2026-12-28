/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RestartSupport

/-! # Decisions controlled by a common score

The sign of each price comparison is fixed outside any arbitrarily
small neighborhood of its score cutoff, eventually. Local support
yields long intervals of agreement and of strict reversal.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}

/-- Below the cutoff, cost U is strictly below price V. -/
def RealizesCutoff (Y : ℕ → ℝ) (b : ℝ) (U V : ℕ → ℝ) :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    (Y n < b - ε → U n < V n) ∧ (b + ε < Y n → V n < U n)

theorem LocalSupport.abs_sub (h : LocalSupport (fun n => S n - D n) T)
    (ht : Monotone T) (hd : Tendsto D atTop atTop) :
    LocalSupport (fun n => |S n| - D n) T := by
  intro C hc f hf ε he
  obtain ⟨b, hb⟩ := (isCompact_Icc.image_of_continuousOn hf).bddBelow
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hd.eventually (eventually_ge_atTop (ε - b)))
  refine ((h C hc f hf ε he).and_eventually (eventually_ge_atTop k)).mono fun i hi n hn hu => ?_
  have hv := hi.1 n hn hu
  have hl : b ≤ f (T n - T i) :=
    hb (mem_image_of_mem f ⟨sub_nonneg.mpr (ht hn), sub_le_iff_le_add'.mpr hu⟩)
  have hp : 0 ≤ S n := by linarith only [hk n (hi.2.trans hn), hl, (abs_lt.mp hv).1]
  simpa only [abs_of_nonneg hp] using hv

namespace RealizesCutoff
variable (h : RealizesCutoff Y b U V)
include h

theorem ordered (h' : RealizesCutoff Y c W Z) (hbc : b < c) :
    ∀ᶠ n in atTop, U n ≤ V n → W n < Z n := by
  have he : 0 < (c - b) / 3 := by linarith only [hbc]
  filter_upwards [h _ he, h' _ he] with n hn hm hu
  have hy := not_lt.mp (mt hn.2 hu.not_gt)
  exact hm.1 (by linarith only [hy, hbc])

theorem below (h' : RealizesCutoff Y c W Z) (hs : LocalSupport Y T) :
    Dwell T (fun n => U n < V n ∧ W n < Z n) := by
  apply (hs.dwell (min b c - 3) zero_lt_one).mono
  filter_upwards [h _ zero_lt_one, h' _ zero_lt_one] with n hn hm hh
  have hy := (abs_lt.mp hh).2
  exact ⟨hn.1 (by linarith only [hy, min_le_left b c]),
    hm.1 (by linarith only [hy, min_le_right b c])⟩

theorem between (h' : RealizesCutoff Y c W Z) (hbc : b < c) (hs : LocalSupport Y T) :
    Dwell T (fun n => V n < U n ∧ W n < Z n) := by
  have he : 0 < (c - b) / 5 := by linarith only [hbc]
  apply (hs.dwell ((b + c) / 2) he).mono
  filter_upwards [h _ he, h' _ he] with n hn hm hh
  rw [abs_lt] at hh
  exact ⟨hn.2 (by linarith only [hh.1, hbc]), hm.1 (by linarith only [hh.2, hbc])⟩

/-- Covers strict reversal, weak reversal, and any tie policy in between. -/
theorem counts (h' : RealizesCutoff Y c W Z) (hbc : b < c) (hs : LocalSupport Y T)
    (ht : Clock T) (hg : BoundedGain T)
    (yes : ∀ n, V n < U n → W n < Z n → p n)
    (no : ∀ n, U n < V n → W n < Z n → ¬p n) :
    Occupation.AllFrequencies Occupation.count p := by
  have hp := (h.between h' hbc hs).mono
    (Eventually.of_forall fun n hn => yes n hn.1 hn.2)
  have hn := (h.below h' hs).mono
    (Eventually.of_forall fun n hn => no n hn.1 hn.2)
  exact hp.all hn ht hg

theorem above (h' : RealizesCutoff Y c W Z) (hs : LocalSupport Y T) :
    Dwell T (fun n => V n < U n ∧ Z n < W n) := by
  apply (hs.dwell (max b c + 3) zero_lt_one).mono
  filter_upwards [h _ zero_lt_one, h' _ zero_lt_one] with n hn hm hh
  have hy := (abs_lt.mp hh).1
  exact ⟨hn.2 (by linarith only [hy, le_max_left b c]),
    hm.2 (by linarith only [hy, le_max_right b c])⟩

end RealizesCutoff
end Rati.Learning.Tube
