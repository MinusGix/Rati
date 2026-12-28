/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCommonBudget

/-!
# Converting the entropy threshold to bits

Use rational enclosures for the peak mark and the logarithms.
The comparison checks the full expressions before division by log 2.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

open Priority EventGrid Rati.Condensation.Bracket

def reserveEstimate (x : ℚ) :=
  add (Bracket.binary x) (scale (2*x) (ln 2))

theorem reserveEstimate_spec {x : ℚ} (h : x ∈ Ioo (0 : ℚ) 1) :
    Holds (reserveEstimate x) (reserveCost x) := by
  have a := (binary_spec h).add (Trial.two.scale (mul_nonneg zero_le_two h.1.le))
  rw [Rat.cast_mul,Rat.cast_ofNat,mul_comm (2:ℝ),mul_assoc] at a
  exact a

theorem reserve_bits {t : ℝ} {a b lo hi : ℚ} (ht : t ∈ Icc (a : ℝ) b)
    (ha : 0 < a) (hb : b ≤ 1 / 2) (hl : 0 ≤ lo) (hu : 0 ≤ hi)
    (lower : (scale lo (ln 2)).hi < (reserveEstimate a).lo)
    (upper : (reserveEstimate b).hi < (scale hi (ln 2)).lo) :
    reserveCost t / log 2 ∈ Ioo (lo : ℝ) hi := by
  have h : (b:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hb
  have p : 0 < (a:ℝ) := Rat.cast_pos.mpr ha
  have l : a ≤ b := Rat.cast_le.mp (ht.1.trans ht.2)
  have a1 : a < 1 := l.trans_lt (hb.trans_lt (by norm_num))
  have b0 : 0 < b := ha.trans_le l
  have aB := reserveEstimate_spec (show a ∈ Ioo 0 1 from ⟨ha,a1⟩)
  have bB := reserveEstimate_spec (show b ∈ Ioo 0 1 from ⟨b0,hb.trans_lt (by norm_num)⟩)
  have middle : t ∈ Icc (0:ℝ) (1/2) := ⟨p.le.trans ht.1,ht.2.trans h⟩
  have r : 0 < log 2 := log_pos (by norm_num)
  exact ⟨(lt_div_iff₀ r).mpr (((Trial.two.scale hl).lt aB lower).trans_le
      (reserveCost_mono.monotoneOn ⟨p.le,ht.1.trans middle.2⟩ middle ht.1)),
    (div_lt_iff₀ r).mpr ((reserveCost_mono.monotoneOn middle
      ⟨middle.1.trans ht.2,h⟩ ht.2).trans_lt (bB.lt (Trial.two.scale hu) upper))⟩

/-- Certified per-reader threshold in bits. -/
theorem common_bits :
    reserveCost star.r / log 2 ∈ Ioo (0.89712517066110472 : ℝ) 0.89712517066110474 := by
  have a := reserve_bits (t := star.r) (a := 0.14718598574409702232)
    (b := 0.14718598574409702432) (lo := 0.89712517066110472) (hi := 0.89712517066110474)
    (by have t := Trial.peak_marks_precise.2; norm_num at t ⊢; exact t)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at a ⊢
  exact a

end Rati.Condensation.NoisyParity.Masks.Stability
