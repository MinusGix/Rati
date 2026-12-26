/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPoint

/-!
# Interpolating the prices in one marginal

At fixed noise, interpolate a flag's mass and both of its scaled
credits together. The marked report tests are linear. For the
unmarked reports use the convexity of the quiet condition.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

variable {s t p θ K z r L g x y a b c d u v : ℝ} {A B : Tariff} {X Y W : Bid}

structure Mix (s t : ℝ) : Prop where
  fst : 0 ≤ s
  snd : 0 ≤ t
  sum : s + t = 1

theorem mix_exists (h : u ∈ Icc x y) : ∃ s t, Mix s t ∧ u = s * x + t * y := by
  rw [← segment_eq_Icc (h.1.trans h.2)] at h
  obtain ⟨s,t,hs,ht,e,rfl⟩ := h
  exact ⟨s,t,⟨hs,ht,e⟩,rfl⟩

namespace Mix

theorem mono (m : Mix s t) (h : x ≤ a) (k : y ≤ b) : s * x + t * y ≤ s * a + t * b :=
  add_le_add (mul_le_mul_of_nonneg_left h m.fst) (mul_le_mul_of_nonneg_left k m.snd)

theorem same (m : Mix s t) (x : ℝ) : s * x + t * x = x := by rw [← add_mul,m.sum,one_mul]

theorem interval (m : Mix s t) (h : x ∈ Icc a b) (k : y ∈ Icc a b) :
    s * x + t * y ∈ Icc a b :=
  ⟨(m.same a).symm.trans_le (m.mono h.1 k.1),(m.mono h.2 k.2).trans_eq (m.same b)⟩

theorem strict (m : Mix s t) (h : x < a) (k : y < b) : s * x + t * y < s * a + t * b := by
  rcases m.fst.eq_or_lt with zero|pos
  · have one : t = 1 := by linarith only [m.sum,zero]
    simpa [← zero,one] using k
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h pos)
    (mul_le_mul_of_nonneg_left k.le m.snd)

end Mix

theorem Quiet.mix (m : Mix s t) (hr : 0 ≤ r) (ht : θ ≤ 1)
    (h : Quiet r L θ x a) (k : Quiet r L θ y b) :
    Quiet r L θ (s * x + t * y) (s * a + t * b) := by
  obtain ⟨ha,w,hw,l,cw⟩ := h
  obtain ⟨hb,v,hv,u,cv⟩ := k
  refine ⟨(m.mono ha hb).trans_eq (m.same _),s * w + t * v,m.interval hw hv,
    m.mono l u,(m.mono cw cv).trans ?_⟩
  exact (residual_concave hr L).2 ⟨hw.1,hw.2.trans ht⟩ ⟨hv.1,hv.2.trans ht⟩ m.fst m.snd m.sum

def mix (s t : ℝ) (X W : Bid) : Bid :=
  ⟨s * X.mass + t * W.mass,s * X.off + t * W.off,s * X.on + t * W.on⟩

theorem Bid.Valid.mix (m : Mix s t) (hx : X.Valid) (hw : W.Valid) :
    (FlagBound.mix s t X W).Valid := by
  have a := mul_nonneg m.fst hx.1
  have b := mul_nonneg m.snd hw.1
  refine ⟨add_nonneg a b,?_⟩
  intro zero
  change s * X.mass + t * W.mass = 0 at zero
  have l := mul_eq_zero.mp (show s * X.mass = 0 by linarith)
  have u := mul_eq_zero.mp (show t * W.mass = 0 by linarith)
  rcases l with ls|lx <;> rcases u with ut|uw
  · simp [FlagBound.mix,ls,ut]
  · simp [FlagBound.mix,ls,(hw.2 uw).1,(hw.2 uw).2]
  · simp [FlagBound.mix,ut,(hx.2 lx).1,(hx.2 lx).2]
  simp [FlagBound.mix,(hx.2 lx).1,(hx.2 lx).2,(hw.2 uw).1,(hw.2 uw).2]

theorem Allows.mix (m : Mix s t) (h : Allows θ K A g x a) (k : Allows θ K A g y b)
    (hA : 0 ≤ A.rate) (ht : θ ≤ 1) :
    Allows θ K A g (s * x + t * y) (s * a + t * b) := by
  unfold Allows at h k ⊢
  convert Quiet.mix m hA ht h k using 1 <;> ring

theorem Corners.mix (m : Mix s t) (h : Corners p θ r x a c u) (k : Corners p θ r y b d v) :
    Corners p θ r (s * x + t * y) (s * a + t * b) (s * c + t * d) (s * u + t * v) := by
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [m.mono h.1 k.1]
  · linarith only [m.mono h.2.1 k.2.1]
  · linarith only [m.mono h.2.2.1 k.2.2.1]
  linarith only [m.mono h.2.2.2 k.2.2.2]

variable {rowOn colOn : ℝ}

theorem Point.mix_left (m : Mix s t) (hB : 0 ≤ B.rate) (ht : θ ≤ 1)
    (h : Point p θ K A B X Y z rowOn colOn) (k : Point p θ K A B W Y z rowOn colOn) :
    Point p θ K A B (mix s t X W) Y z rowOn colOn := by
  obtain ⟨i,j,ci,cj,hz,ho,hp⟩ := h.gap
  obtain ⟨l,o,cl,co,kz,ko,kp⟩ := k.gap
  refine ⟨Bid.Valid.mix m h.left k.left,h.right,h.rows,
    ⟨Allows.mix m h.cols.1 k.cols.1 hB ht,Allows.mix m h.cols.2 k.cols.2 hB ht⟩,
    s * i + t * l,s * j + t * o,Corners.mix m ci cl,?_,?_,?_,?_⟩
  · simpa only [m.same] using Corners.mix m cj co
  · linarith only [m.strict hz kz,m.same z]
  · unfold Fits at ho ko ⊢
    simp only [mix]
    linarith only [m.strict ho ko,m.same z]
  unfold Fits at hp kp ⊢
  simp only [mix]
  linarith only [m.strict hp kp,m.same z]

theorem Point.mix_right (m : Mix s t) (hA : 0 ≤ A.rate) (ht : θ ≤ 1)
    (h : Point p θ K A B X Y z rowOn colOn) (k : Point p θ K A B X W z rowOn colOn) :
    Point p θ K A B X (mix s t Y W) z rowOn colOn := (mix_left m hA ht h.flip k.flip).flip

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
