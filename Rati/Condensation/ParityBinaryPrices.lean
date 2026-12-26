/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryLine
import Rati.Condensation.ParityFlagRational

/-!
# Checking the proposed prices on marked lines
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Rati.Condensation.Bracket

namespace Bound

def low : ℚ := 0.16010956
def high : ℚ := 0.16011
def gate : ℚ := 0.21992612
def saving : ℚ := 0.03336882
def off : ℚ := 2 * high
def on : ℚ := 2 * (1 - low)

end Bound

open Binary.Bound

def Span (n : Noise) := n.p ∈ Icc (low : ℝ) high

variable {n : Noise}

theorem Span.high_lt (h : Span n) : n.p < 0.17 :=
  h.2.trans_lt (by norm_num [high])

theorem Span.entropy (h : Span n) : binEntropy n.p ≤ 2 * (gate : ℝ) := by
  have a := (Fast.bit_spec (show high ∈ Ioo (0 : ℚ) 1 by decide +kernel)).2
  have b : (Fast.binaryLog high).hi ≤ 2 * gate := by decide +kernel
  have c := a.trans (Rat.cast_le.mpr b)
  push_cast at c
  exact (binEntropy_strictMonoOn.monotoneOn
    ⟨n.pos.le,by linarith only [n.small]⟩ (by norm_num [high]) h.2).trans c

theorem Span.budget (h : Span n) : n.target ≤ (gate : ℝ) := by
  unfold Noise.target
  exact (min_le_left _ _).trans (by linarith only [h.entropy])

theorem Span.saving (h : Span n) : (Bound.saving : ℝ) < information n - n.target := by
  have a := (Fast.logs_spec (show (0 : ℚ) < 2 by decide +kernel)).1
  have b : Bound.saving + 3 * gate < (Fast.logs 2).lo := by decide +kernel
  have c := (Rat.cast_lt.mpr b).trans_le a
  push_cast at c
  rw [information]
  linarith only [h.entropy,h.budget,c]

theorem Span.off (h : Span n) : 2 * n.p ≤ (Bound.off : ℝ) := by
  unfold Bound.off
  push_cast
  linarith only [h.2]

theorem Span.on (h : Span n) : 2 * (1 - n.p) ≤ (Bound.on : ℝ) := by
  unfold Bound.on
  push_cast
  linarith only [h.1]

/-- Rates and full-line lower bound, with unscaled credits. -/
structure Prices where
  rate : ℚ
  base : ℚ
  off : ℚ
  on : ℚ
  lower : ℚ

def Prices.real (A : Prices) : Side := ⟨A.rate,A.base,A.off,A.on,A.lower⟩

namespace Bound

variable {l : Line} {A : Prices} {w : ℚ}

def fee (l : Line) (r w : ℚ) : ℚ :=
  if w = 0 then r * l.add + l.cash else
    (Fast.atomLog w).lo + r * (l.k * (Fast.binaryLog w).lo + l.add) + l.cash

theorem fee_le (hk : 0 ≤ l.k) (hr : 0 ≤ A.rate) (hw : w ∈ Ico (0 : ℚ) 1) :
    (fee l A.rate w : ℝ) ≤ l.fee A.real.rate w := by
  rcases hw.1.eq_or_lt with eq|p
  · simp [← eq,fee,Line.fee,Prices.real]
  rw [fee,ite_eq_right p.ne']
  simp only [Line.fee,Prices.real]
  push_cast
  have h := mul_le_mul_of_nonneg_left (Fast.bit_spec ⟨p,hw.2⟩).1
    ((Rat.cast_nonneg (K := ℝ)).mpr hk)
  exact add_le_add (add_le_add (Fast.part_spec p).1 (mul_le_mul_of_nonneg_left
    (add_le_add h le_rfl) (Rat.cast_nonneg.mpr hr))) le_rfl

def full (A : Prices) (p : ℚ) := p * A.off + (1 - p) * A.on

theorem full_le (h : Span n) :
    ((min (full A low) (full A high) : ℚ) : ℝ) ≤
      n.p * A.real.off + (1-n.p) * A.real.on := by
  simp only [full,Prices.real]
  push_cast
  rcases le_total (A.on:ℝ) A.off with le|le
  · exact (min_le_left _ _).trans (by
      linarith only [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr le)])
  exact (min_le_right _ _).trans (by
    linarith only [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr le)])

def pays (l : Line) (A : Prices) (w : ℚ) : Bool :=
  decide (A.lower ≤ fee l A.rate w + min (full A low) (full A high) -
    (w * A.on + min w high * max 0 (A.off - A.on)))

theorem pays_ok (h : Span n) (hk : 0 ≤ l.k) (hr : 0 ≤ A.rate) (hw : w ∈ Ico (0 : ℚ) 1)
    (ok : pays l A w) : At l A.real n.p high w := by
  have a := Rat.cast_le (K := ℝ) |>.mpr (of_decide_eq_true ok)
  rw [At,deduction]
  rw [Rat.cast_sub,Rat.cast_add] at a
  apply a.trans
  refine sub_le_sub (add_le_add (fee_le hk hr hw) (full_le h)) ?_
  simp only [Prices.real]
  push_cast
  exact le_rfl

def line (l : Line) (A : Prices) : Bool :=
  decide (0 ≤ l.lo) && decide (l.lo ≤ l.hi) && decide (l.hi < 1) && decide (0 ≤ l.k) &&
    decide (0 ≤ A.rate) && decide (A.rate ≤ l.limit) &&
    pays l A l.lo && pays l A l.hi && pays l A (max l.lo (min high l.hi))

theorem line_ok {I J S : Type} [Fintype I] [Fintype J] [Fintype S] {T : Channel n I J S}
    {a : ℝ} (h : Span n) (pay : T.Pays l a) (ok : line l A) :
    T.Marked (1 / 2) A.real a := by
  simp only [line,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨lo,le⟩,hi⟩,k⟩,r⟩,limit⟩,fst⟩,last⟩,mid⟩ := ok
  have x := pays_ok h k r ⟨lo,le.trans_lt hi⟩ fst
  have y := pays_ok h k r ⟨lo.trans le,hi⟩ last
  have z := pays_ok h k r ⟨lo.trans (le_max_left _ _),
    (max_le le (min_le_right _ _)).trans_lt hi⟩ mid
  rw [Rat.cast_max,Rat.cast_min] at z
  exact T.payment_of_edges pay h.2 lo hi.le k ⟨Rat.cast_nonneg.mpr r,Rat.cast_le.mpr limit⟩ x y z

end Bound

end Rati.Condensation.NoisyParity.Masks.Binary
