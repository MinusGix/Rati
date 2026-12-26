/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryChord

/-!
# Rational checks at the two ends of the final bias interval
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority Priority.Diagonal Rati.Condensation.Bracket

namespace Anchor

def qLo : ℚ := 0.127427698752478337
def qHi : ℚ := 0.127427698752478343

private def l : Noise :=
  ⟨Diagonal.lo,by norm_num [Diagonal.lo],by norm_num [Diagonal.lo]⟩
private def u : Noise :=
  ⟨Diagonal.hi,by norm_num [Diagonal.hi],by norm_num [Diagonal.hi]⟩

/-- Locate the critical bias separately from the critical noise. -/
theorem bracket : rate ∈ Ioo (qLo : ℝ) qHi := by
  have a : qLo ∈ Ioo (0:ℚ) 1 := by decide +kernel
  have b : qHi ∈ Ioo (0:ℚ) 1 := by decide +kernel
  obtain ⟨_,s,_,g⟩ := Trial.cost_estimates (n := l) (p := Diagonal.lo) rfl a a
  obtain ⟨_,t,_,h⟩ := Trial.cost_estimates (n := u) (p := Diagonal.hi) rfl b b
  have left : (qLo:ℝ) ≤ gateMark l :=
    le_first l (end_mem l) (Trial.unit a) (s.lt g (by decide +kernel)).le
  have right : gateMark u ≤ (qHi:ℝ) :=
    (first_le_iff u (end_mem u) (Trial.unit b)).mpr (h.lt t (by decide +kernel)).le
  exact ⟨left.trans_lt (gateMark_strict l (m := crossing) Diagonal.bracket.1),
    (gateMark_strict crossing (m := u) Diagonal.bracket.2).trans_le right⟩

variable {n : Noise}
private def top : Noise := ⟨Bound.high,by norm_num [Bound.high],by norm_num [Bound.high]⟩

private def J (a b : ℚ) := (Trial.jointB Bound.high a b).lo
private def H (a : ℚ) := (Trial.otherB Diagonal.lo a).lo

private theorem joint_lower (band : Band n) {a b : ℚ} (ha : a ∈ Ioc (0 : ℚ) (1 / 2))
    (hb : b ∈ Ioc (0 : ℚ) (1 / 2)) :
    (J a b : ℝ) ≤ joint n.p a b := by
  have e := Trial.cost_estimates (n := top) (p := Bound.high) rfl
    (show a ∈ Ioo (0:ℚ) 1 from ⟨ha.1,by linarith [ha.2]⟩)
    (show b ∈ Ioo (0:ℚ) 1 from ⟨hb.1,by linarith [hb.2]⟩)
  exact e.2.2.1.1.trans (joint_noise (m := top) band.span.2
    ⟨Rat.cast_nonneg.mpr ha.1.le,by simpa using (Rat.cast_le (K := ℝ)).mpr ha.2⟩
    ⟨Rat.cast_nonneg.mpr hb.1.le,by simpa using (Rat.cast_le (K := ℝ)).mpr hb.2⟩)

theorem Band.floor (band : Band n) : 0.127 ≤ bias n := by
  have t := (Diagonal.le_target n).trans band.span.budget
  have b : Bound.gate < J 0.127 0.127 := by decide +kernel
  have c := ((Rat.cast_lt (K := ℝ)).mpr b).trans_le (joint_lower band
    (by decide +kernel) (by decide +kernel))
  norm_num at c
  by_contra! h
  have u : bias n ≤ 1 := (bias_mem n).2.le
  have a := joint_strict_left n (by norm_num : (0.127:ℝ) < 1) u (by norm_num) h
  have d := joint_strict_right n (bias_mem n).2 u (by norm_num) h
  rw [joint_bias n band.1] at d
  exact c.not_ge (by norm_num at a d; exact a.le.trans (d.le.trans t))

private theorem side_lower (band : Band n) {a : ℚ} (ha : a ∈ Ioo (0 : ℚ) 1) :
    (H a : ℝ) ≤ side n.p a := by
  have e := Trial.cost_estimates (n := l) (p := Diagonal.lo) rfl ha ha
  refine e.2.1.1.trans ?_
  simpa only [left_zero,l] using left_noise (n := l) (m := n) (Diagonal.bracket.1.le.trans band.1)
    (q := 0) ⟨le_rfl,zero_le_one⟩ (Trial.unit ha)

/-- The two cross terms may move in opposite directions. Adding them
uses the same chord weight on both sides of the square. -/
private theorem check (band : Band n) {a δ d : ℚ} (ha : a ∈ Ioc (0 : ℚ) (1 / 2))
    (hd : 0 ≤ δ) (width : max (0.128 - a) (a - 0.127) ≤ d)
    (diag : (1 + δ) * Bound.gate + (1 + δ) / 64 * d ≤ J a a + δ * H a)
    (mixed : (2 + δ) * Bound.gate + (1 + δ) / 64 * d ≤ J a qHi + δ * H a + J qHi a) :
    Good n a δ := by
  have hu : qHi ∈ Ioc (0:ℚ) (1/2) := by decide +kernel
  have a' : a ∈ Ioo (0:ℚ) 1 := ⟨ha.1,by linarith [ha.2]⟩
  have h : (a:ℝ) < 1 := by exact_mod_cast a'.2
  have m : (qHi:ℝ) < 1 := by norm_num [qHi]
  have cap := (ceiling band.1).trans bracket.2.le
  have p := joint_lower band ha ha
  have r := (joint_lower band ha hu).trans
    ((joint_strict_right n h).antitoneOn (bias_mem n).2.le m.le cap)
  have s := (joint_lower band hu ha).trans
    ((joint_strict_left n h).antitoneOn (bias_mem n).2.le m.le cap)
  have q := mul_le_mul_of_nonneg_left (side_lower band a') ((Rat.cast_nonneg (K := ℝ)).mpr hd)
  have t := (Diagonal.le_target n).trans band.span.budget
  have b := mul_le_mul_of_nonneg_left t ((Rat.cast_nonneg (K := ℝ)).mpr hd)
  have low := (Rat.cast_le (K := ℝ)).mpr ((le_max_left _ _).trans width)
  have high := (Rat.cast_le (K := ℝ)).mpr ((le_max_right _ _).trans width)
  have hδ := (Rat.cast_nonneg (K := ℝ)).mpr hd
  have i := (Rat.cast_le (K := ℝ)).mpr diag
  have j := (Rat.cast_le (K := ℝ)).mpr mixed
  push_cast at i j low high
  have dist : |(a:ℝ) - bias n| ≤ d := by
    have up := cap.trans (by norm_num [qHi] : (qHi:ℝ) ≤ 0.128)
    norm_num at low high up
    exact abs_le.mpr ⟨by linarith only [low,up],by linarith only [high,band.floor]⟩
  have u := mul_le_mul_of_nonneg_left dist (by positivity : (0:ℝ) ≤ (1 + (δ:ℝ)) / 64)
  have k := side_bias n
  simp only [Good,cost,weighted,k]
  constructor
  · linarith only [p,q,i,t,b,u]
  linarith only [j,t,b,k,r,s,q,u]

theorem lower (band : Band n) : Good n 0.12 0.2 := by
  have h := check band (a := 0.12) (δ := 0.2) (d := 0.008)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem upper (band : Band n) : Good n 0.14 0.25 := by
  have h := check band (a := 0.14) (δ := 0.25) (d := 0.013)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end Anchor

end Rati.Condensation.NoisyParity.Masks.Binary
