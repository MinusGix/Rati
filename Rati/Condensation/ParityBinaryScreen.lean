/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryPrices

/-!
# Rational checks on quiet lines
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

variable {A B : Side} {z u v : ℝ}

/-- It suffices to check the largest possible argument. Reduce any
smaller argument by taking a convex combination with the origin. -/
theorem quiet_below (a : 0 ≤ A.rate) (b : 0 ≤ FlagBound.residual A.rate A.base (1 / 2))
    (hz : z ∈ Icc (0 : ℝ) (1 / 2))
    (atHalf : z * u ≤ FlagBound.residual A.rate A.base (1 / 2))
    (atEnd : z * u ≤ FlagBound.residual A.rate A.base z)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) z) (le : v ≤ u) :
    Quiet A.rate A.base (1 / 2) s (s * v) := by
  have h := Quiet.of_min (by norm_num : (0:ℝ) ≤ 1/2) hz.1 atHalf
    (by rw [min_eq_left hz.2]; exact atEnd)
  obtain ⟨x,y,m,e⟩ := mix_exists hs
  have l := Quiet.mix m a (by norm_num : (1:ℝ)/2 ≤ 1)
    (Quiet.zero (by norm_num) b) h
  rw [← e,show x*0+y*(z*u) = s*u by rw [e]; ring] at l
  exact l.lower (mul_le_mul_of_nonneg_left le hs.1)

namespace Bound

variable {X Y : Prices} {n : Noise} {flat : Bool} {K y r c : ℚ} {t w : ℝ}

def single (flat : Bool) (X : Prices) (K y r c : ℚ) : Bool :=
  let z := y * (if flat then 1 else r)
  let fee := z * (K + (Fast.logs r).hi + c - X.base)
  decide (z ≤ 1 / 2) && decide (fee ≤ Check.reserve X.rate X.base (1 / 2)) &&
    decide (fee ≤ Check.reserve X.rate X.base z)

private theorem single_ok (hr : 0 < r) (ht : t ∈ Ioc (0 : ℝ) r)
    (hw : w ∈ Icc (0 : ℝ) y) (a : 0 ≤ X.rate)
    (b : 0 ≤ FlagBound.residual X.real.rate X.real.base (1 / 2))
    (h : single flat X K y r c) : screen flat (1 / 2) K w t c X.real := by
  let z := y * (if flat then 1 else r)
  have zz : w * scale flat t ∈ Icc (0 : ℝ) z := by
    unfold z
    cases flat
    · simp only [scale,Bool.false_eq_true,↓reduceIte,Rat.cast_mul]
      exact ⟨mul_nonneg hw.1 ht.1.le,mul_le_mul hw.2 ht.2 ht.1.le (hw.1.trans hw.2)⟩
    simpa [scale] using hw
  simp only [single,Bool.and_eq_true,decide_eq_true_eq] at h
  have zp : 0 ≤ z := Rat.cast_nonneg (K := ℝ) |>.mp (zz.1.trans zz.2)
  have zh : z ≤ 1/2 := h.1.1
  have zk : z ∈ Ico (0:ℚ) 1 := ⟨zp,zh.trans_lt (by norm_num)⟩
  have lo := (Rat.cast_le (K := ℝ) |>.mpr h.1.2).trans
    (Check.reserve_le a (show (1:ℚ)/2 ∈ Ico 0 1 by norm_num))
  have hi := (Rat.cast_le (K := ℝ) |>.mpr h.2).trans (Check.reserve_le a zk)
  change ((z * (K + (Fast.logs r).hi + c - X.base) : ℚ) : ℝ) ≤ _ at lo hi
  push_cast at lo hi
  have z' : (z:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ) |>.mpr zh)
  have k := (log_le_log ht.1 ht.2).trans (Fast.logs_spec hr).2
  exact quiet_below (A := X.real) (Rat.cast_nonneg.mpr a) b ⟨Rat.cast_nonneg.mpr zp,z'⟩
    lo hi zz (by change (_:ℝ) + log t + _ - (X.base:ℝ) ≤ _; linarith only [k])

def quiet (s : Check.Slice) (flat : Bool) (X Y : Prices) (K y : ℚ) : Bool :=
  decide (0 ≤ X.rate) && decide (0 ≤ Check.reserve X.rate X.base (1 / 2)) &&
    single flat X K y (mismatch s) Y.off && single flat X K y (matchUp s) Y.on

theorem quiet_ok {s : Check.Slice} {u : ℝ} (hn : Covers s n u)
    (hw : w ∈ Icc (0 : ℝ) y) (h : quiet s flat X Y K y) :
    Binary.Screens flat n.p (1 / 2) K w X.real Y.real := by
  simp only [quiet,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨r,b⟩,u⟩,v⟩ := h
  have base := (Rat.cast_nonneg (K := ℝ) |>.mpr b).trans
    (Check.reserve_le r (by norm_num))
  push_cast at base
  refine ⟨Rat.cast_nonneg.mpr r,base,?_,?_⟩
  · have h : 2 * n.p ∈ Ioc (0:ℝ) (mismatch s) := ⟨by linarith [n.pos],hn.off⟩
    exact single_ok (Rat.cast_pos.mp (h.1.trans_le h.2)) h hw r base u
  have h : 2 * (1 - n.p) ∈ Ioc (0:ℝ) (matchUp s) := ⟨by linarith [n.small],hn.on⟩
  exact single_ok (Rat.cast_pos.mp (h.1.trans_le h.2)) h hw r base v

end Bound

end Rati.Condensation.NoisyParity.Masks.Binary
