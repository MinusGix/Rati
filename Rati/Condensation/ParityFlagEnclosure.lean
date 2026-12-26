/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagContrast
import Rati.Condensation.ParityFlagInterval

/-!
# Enclosing the small corrections

The flags use unconditional probabilities up to one quarter, so even
the higher density gives a binary probability at most one half.
Logarithms of the small complementary losses can be skipped entirely.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
open Real Set Rati.Learning

open Rati.Condensation.Bracket

open Contact

def Thin (a : Bounds) := 0 < a.lo ∧ a.hi ≤ 1 / 4
def Half (a : Bounds) := 0 < a.lo ∧ a.hi ≤ 1 / 2
def Density (a : Bounds) := 0 < a.lo ∧ a.hi ≤ 2

def bias (p : Bounds) := 1 - 2*p
def low (p : Bounds) := 1 - bias p
def high (p : Bounds) := 1 + bias p
def info (p : Bounds) := lg 2 - bits p

variable {a b p : Bounds} {n : Noise} {x : ℝ}

theorem Thin.half (h : Thin a) : Half a := ⟨h.1,by linarith only [h.2]⟩

theorem Thin.real (h : Thin a) (t : Bound a x) : x ∈ Ioc (0 : ℝ) (1 / 4) :=
  ⟨t.pos h.1,t.2.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr h.2)⟩

theorem Half.lt (h : Half a) : a.hi < 1 := by linarith only [h.2]

theorem Density.mul (d : Density a) (s : Thin b) (hb : b.lo ≤ b.hi) : Half (a*b) := by
  rw [Half,lo_mul d.1.le s.1.le,hi_mul d.1.le s.1.le]
  refine ⟨mul_pos d.1 s.1,?_⟩
  linarith only [s.2,mul_le_mul_of_nonneg_right d.2 (s.1.le.trans hb)]

theorem bias_lo (h : Half p) : (bias p).lo = 1 - 2*p.hi := by
  rw [bias,lo_diff,hi_mul (by decide +kernel) h.1.le]
  rfl

theorem bias_hi (h : Half p) : (bias p).hi = 1 - 2*p.lo := by
  rw [bias,hi_diff,lo_mul (by decide +kernel) h.1.le]
  rfl

theorem Half.low (h : Half p) : Density (low p) := by
  rw [Density,Interval.low,lo_diff,hi_diff,bias_lo h,bias_hi h]
  change 0 < (1:ℚ)-(1-2*p.lo) ∧ (1:ℚ)-(1-2*p.hi) ≤ 2
  constructor <;> linarith only [h.1,h.2]

theorem Half.unit (h : Half p) : 1 ≤ (high p).lo := by
  change 1 ≤ (1:ℚ) + (bias p).lo
  rw [bias_lo h]
  linarith only [h.2]

theorem Half.high (h : Half p) : Density (high p) := by
  refine ⟨zero_lt_one.trans_le h.unit,?_⟩
  change (1:ℚ) + (bias p).hi ≤ 2
  rw [bias_hi h]
  linarith only [h.1]

theorem bias_spec (h : Bound p n.p) : Bound (bias p) (corr n) := one.sub (two.mul h)
theorem low_spec (h : Bound p n.p) : Bound (low p) (1 - corr n) := one.sub (bias_spec h)
theorem high_spec (h : Bound p n.p) : Bound (high p) (1 + corr n) := one.add (bias_spec h)
theorem info_spec (h : Bound p n.p) (hp : Half p) : Bound (info p) (information n) :=
  (two.lg (by decide +kernel)).sub (h.bits hp.1 hp.2)

/-- Remainder on positive arguments. -/
def quadratic (a : Bounds) : Bounds :=
  ⟨a.lo^2/2,a.hi^2/(2*(1-a.hi))⟩

theorem Bound.quadratic (h : Bound a x) (d : Half a) : Bound (quadratic a) (rem x) := by
  have u := Rat.cast_lt (K := ℝ) |>.mpr d.lt
  rw [Rat.cast_one] at u
  have t := h.pos d.1
  have l := Rat.cast_pos (K := ℝ) |>.mpr d.1
  have v := t.le.trans h.2
  simp only [Bound,Holds,Interval.quadratic]
  push_cast
  refine ⟨le_trans ?_ (rem_lower t.le (h.2.trans_lt u)),(rem_upper h.2 v u).trans ?_⟩
  · gcongr
    exact h.1
  gcongr
  exact h.2

/-- An error with either sign of the argument. -/
def signed (a b : Bounds) : Bounds := ⟨0,(a*a).hi/(2*(1-b.hi))⟩

theorem Bound.signed (h : Bound a x) (d : Half b) (hb : b.lo ≤ b.hi) (le : x ≤ b.hi) :
    Bound (signed a b) (rem x) := by
  have u : (b.hi:ℝ) < 1 := by exact_mod_cast d.lt
  have v : (0:ℝ) ≤ b.hi := (Rat.cast_pos.mpr (d.1.trans_le hb)).le
  simp only [Bound,Holds,Interval.signed]
  push_cast
  exact ⟨rem_nonneg (le.trans_lt u),(rem_upper le v u).trans
    (div_le_div_of_nonneg_right h.sq.2 (mul_nonneg zero_le_two (sub_nonneg.mpr u.le)))⟩

def mean (a : Bounds) : Bounds := ⟨1-a.hi/2-a.hi^2/2,1-a.lo/2⟩

theorem Bound.mean (h : Bound a x) (d : Half a) : Bound (mean a) (meanLoss x) := by
  have u : (a.hi:ℝ) < 1 := by exact_mod_cast d.lt
  have t := h.pos d.1
  have b := meanLoss_bounds t (h.2.trans_lt u)
  simp only [Bound,Holds,Interval.mean]
  push_cast
  constructor
  · linarith only [h.2,b.1,pow_le_pow_left₀ t.le h.2 2]
  linarith only [h.1,b.2]

def cost (a : Bounds) : Bounds :=
  ⟨a.lo*(Fast.logs a.lo).lo-a.lo+1,a.hi*(Fast.logs a.hi).hi-a.hi+1⟩

theorem Bound.cost (h : Bound a x) (d : 1 ≤ a.lo) : Bound (cost a) (excess x) := by
  have l := zero_lt_one.trans_le d
  have r := l.trans_le h.order
  have u : (1:ℝ) ≤ a.lo := by exact_mod_cast d
  have t := u.trans h.1
  have p := mul_le_mul_of_nonneg_left (Fast.logs_spec l).1 (Rat.cast_pos.mpr l).le
  have q := mul_le_mul_of_nonneg_left (Fast.logs_spec r).2 (Rat.cast_pos.mpr r).le
  simp only [Bound,Holds,Interval.cost]
  push_cast
  constructor
  · exact (add_le_add (sub_le_sub p le_rfl) le_rfl).trans (excess_mono u h.1)
  exact (excess_mono t h.2).trans (add_le_add (sub_le_sub q le_rfl) le_rfl)

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
