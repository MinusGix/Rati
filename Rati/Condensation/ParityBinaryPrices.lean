/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryLine
import Rati.Condensation.ParityFlagBox

/-!
# Checking the proposed prices on marked lines
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Rati.Condensation.Bracket
open Check (Slice)

namespace Bound

def low : ℚ := 0.16010956
def high : ℚ := 0.16011
def gate : ℚ := 0.21992612
def saving : ℚ := 0.03336882
def initial : Slice := ⟨low,high,1/2,gate,gate,saving,saving⟩

def mismatch (b : Slice) := 2 * b.q
def matchUp (b : Slice) := 2 * (1 - b.p)

/-- Use a common interpolation parameter for the two endpoint bounds.
For each total price, only the smaller net credit can be used. -/
def credit (b : Slice) (r : ℚ) := min (b.a - r * b.t) (b.b - r * b.u)

structure Covers (b : Slice) (n : Noise) (t : ℝ) : Prop where
  range : n.p ∈ Icc (b.p : ℝ) b.q
  budget : ∀ r : ℚ, 0 ≤ r → (credit b r : ℝ) ≤ information n - t - r * t

variable {b : Slice} {n : Noise} {t : ℝ}

theorem Covers.off (h : Covers b n t) : 2 * n.p ≤ (mismatch b : ℝ) := by
  unfold mismatch
  push_cast
  linarith only [h.range.2]

theorem Covers.on (h : Covers b n t) : 2 * (1 - n.p) ≤ (matchUp b : ℝ) := by
  unfold matchUp
  push_cast
  linarith only [h.range.1]

theorem covers {score : Noise → ℝ} (h : b.Valid score) (m : n.p ∈ Icc (b.p : ℝ) b.q) :
    Covers b n (score n) := by
  obtain ⟨u,v,mix,e⟩ := mix_exists m
  obtain ⟨l,r⟩ := h.band n _ _ mix e
  refine ⟨m,fun c hc => ?_⟩
  have d := mix.mono (min_le_left ((b.a:ℝ) - c * b.t) ((b.b:ℝ) - c * b.u))
    (min_le_right ((b.a:ℝ) - c * b.t) ((b.b:ℝ) - c * b.u))
  rw [mix.same] at d
  unfold credit
  push_cast
  linarith only [d,r,mul_le_mul_of_nonneg_left l ((Rat.cast_nonneg (K := ℝ)).mpr hc)]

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

theorem Span.initial (h : Span n) : Covers Bound.initial n n.target := by
  refine ⟨h,fun r hr => ?_⟩
  simp only [Bound.credit,Bound.initial,min_self,Rat.cast_sub,Rat.cast_mul]
  linarith only [h.saving,mul_le_mul_of_nonneg_left h.budget
    ((Rat.cast_nonneg (K := ℝ)).mpr hr)]

/-- Rates and full-line lower bound, with unscaled credits. -/
structure Prices where
  rate : ℚ
  base : ℚ
  off : ℚ
  on : ℚ
  lower : ℚ

def Prices.real (A : Prices) : Side := ⟨A.rate,A.base,A.off,A.on,A.lower⟩

namespace Bound

variable {b : Slice} {t : ℝ} {l : Line} {A : Prices} {w : ℚ}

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

theorem full_le (h : Covers b n t) :
    ((min (full A b.p) (full A b.q) : ℚ) : ℝ) ≤
      n.p * A.real.off + (1-n.p) * A.real.on := by
  simp only [full,Prices.real]
  push_cast
  rcases le_total (A.on:ℝ) A.off with le|le
  · exact (min_le_left _ _).trans (by
      linarith only [mul_nonneg (sub_nonneg.mpr h.range.1) (sub_nonneg.mpr le)])
  exact (min_le_right _ _).trans (by
    linarith only [mul_nonneg (sub_nonneg.mpr h.range.2) (sub_nonneg.mpr le)])

def pays (b : Slice) (l : Line) (A : Prices) (w : ℚ) : Bool :=
  decide (A.lower ≤ fee l A.rate w + min (full A b.p) (full A b.q) -
    (w * A.on + min w b.q * max 0 (A.off - A.on)))

theorem pays_ok (h : Covers b n t) (hk : 0 ≤ l.k) (hr : 0 ≤ A.rate) (hw : w ∈ Ico (0 : ℚ) 1)
    (ok : pays b l A w) : At l A.real n.p b.q w := by
  have a := Rat.cast_le (K := ℝ) |>.mpr (of_decide_eq_true ok)
  rw [At,deduction]
  rw [Rat.cast_sub,Rat.cast_add] at a
  apply a.trans
  refine sub_le_sub (add_le_add (fee_le hk hr hw) (full_le h)) ?_
  simp only [Prices.real]
  push_cast
  exact le_rfl

def line (b : Slice) (l : Line) (A : Prices) : Bool :=
  decide (0 ≤ l.lo) && decide (l.lo ≤ l.hi) && decide (l.hi < 1) && decide (0 ≤ l.k) &&
    decide (0 ≤ A.rate) && decide (A.rate ≤ l.limit) &&
    pays b l A l.lo && pays b l A l.hi && pays b l A (max l.lo (min b.q l.hi))

theorem line_ok {I J S : Type} [Fintype I] [Fintype J] [Fintype S] {T : Channel n I J S}
    {a : ℝ} (h : Covers b n t) (pay : T.Pays l a) (ok : line b l A) :
    T.Marked (1 / 2) A.real a := by
  simp only [line,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨lo,le⟩,hi⟩,k⟩,r⟩,limit⟩,fst⟩,last⟩,mid⟩ := ok
  have x := pays_ok h k r ⟨lo,le.trans_lt hi⟩ fst
  have y := pays_ok h k r ⟨lo.trans le,hi⟩ last
  have z := pays_ok h k r ⟨lo.trans (le_max_left _ _),
    (max_le le (min_le_right _ _)).trans_lt hi⟩ mid
  rw [Rat.cast_max,Rat.cast_min] at z
  exact T.payment_of_edges pay h.range.2 lo hi.le k
    ⟨Rat.cast_nonneg.mpr r,Rat.cast_le.mpr limit⟩ x y z

end Bound

end Rati.Condensation.NoisyParity.Masks.Binary
