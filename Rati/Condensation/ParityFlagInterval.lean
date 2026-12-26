/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagFastLog

/-!
# Rational intervals for the contact test

Only logarithms use rounded endpoints. Products and quotients have
exact rational endpoints. Division is used with a positive denominator.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
open Real Set Rati.Learning

open Rati.Condensation.Bracket

def point (q : ℚ) : Bounds := ⟨q,q⟩

private def product (a b : Bounds) : Bounds :=
  if 0 ≤ a.lo ∧ 0 ≤ b.lo then ⟨a.lo*b.lo,a.hi*b.hi⟩
  else
    let l := a.lo*b.lo
    let r := a.lo*b.hi
    let s := a.hi*b.lo
    let t := a.hi*b.hi
    ⟨min (min l r) (min s t), max (max l r) (max s t)⟩

scoped instance : Add Bounds := ⟨Bracket.add⟩
scoped instance : Neg Bounds := ⟨Bracket.neg⟩
scoped instance : Sub Bounds := ⟨fun a b => a + -b⟩
scoped instance : Mul Bounds := ⟨product⟩
scoped instance : Inv Bounds := ⟨fun a => ⟨a.hi⁻¹,a.lo⁻¹⟩⟩
scoped instance : Div Bounds := ⟨fun a b => a * b⁻¹⟩
scoped instance (n : ℕ) : OfNat Bounds n := ⟨point n⟩

def Bound (a : Bounds) (x : ℝ) := Holds a x

variable {a b : Bounds} {x y : ℝ}

theorem exact_point (q : ℚ) : Bound (point q) q := ⟨le_rfl,le_rfl⟩

theorem one : Bound 1 1 := by change Bound (point 1) 1; simpa using exact_point 1
theorem two : Bound 2 2 := by change Bound (point 2) 2; simpa using exact_point 2
theorem three : Bound 3 3 := by change Bound (point 3) 3; simpa using exact_point 3
theorem six : Bound 6 6 := by change Bound (point 6) 6; simpa using exact_point 6

namespace Bound

theorem order (h : Bound a x) : a.lo ≤ a.hi := Rat.cast_le.mp (h.1.trans h.2)

theorem lt (h : Bound a x) (g : Bound b y) (le : a.hi < b.lo) : x < y :=
  Holds.lt h g le

theorem le (h : Bound a x) (g : Bound b y) (le : a.hi ≤ b.lo) : x ≤ y :=
  h.2.trans ((Rat.cast_le.mpr le).trans g.1)

theorem pos (h : Bound a x) (p : 0 < a.lo) : 0 < x := (Rat.cast_pos.mpr p).trans_le h.1

theorem neg (h : Bound a x) : Bound (-a) (-x) := Holds.neg h
theorem add (h : Bound a x) (g : Bound b y) : Bound (a + b) (x + y) := Holds.add h g
theorem sub (h : Bound a x) (g : Bound b y) : Bound (a - b) (x - y) := by
  rw [sub_eq_add_neg x y]
  exact h.add g.neg

private theorem between {l r w u v : ℝ} (hl : l ≤ w) (hr : w ≤ r)
    (h : u ≤ x * l) (i : x * l ≤ v) (j : u ≤ x * r) (k : x * r ≤ v) :
    u ≤ x*w ∧ x*w ≤ v := by
  rcases le_total 0 x with p|p
  · exact ⟨h.trans (mul_le_mul_of_nonneg_left hl p),(mul_le_mul_of_nonneg_left hr p).trans k⟩
  exact ⟨j.trans (mul_le_mul_of_nonpos_left hr p),(mul_le_mul_of_nonpos_left hl p).trans i⟩

theorem mul (h : Bound a x) (g : Bound b y) : Bound (a * b) (x * y) := by
  change Holds (product a b) _
  unfold product
  split
  next p =>
    have u : (0:ℝ) ≤ a.lo := Rat.cast_nonneg.mpr p.1
    have v : (0:ℝ) ≤ b.lo := Rat.cast_nonneg.mpr p.2
    simp only [Holds,Rat.cast_mul]
    exact ⟨mul_le_mul h.1 g.1 v (u.trans h.1),mul_le_mul h.2 g.2 (v.trans g.1)
      (u.trans (h.1.trans h.2))⟩
  simp only [Holds,Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  let l := min (min ((a.lo:ℝ)*b.lo) (a.lo*b.hi : ℝ)) (min (a.hi*b.lo : ℝ) (a.hi*b.hi : ℝ))
  let r := max (max ((a.lo:ℝ)*b.lo) (a.lo*b.hi : ℝ)) (max (a.hi*b.lo : ℝ) (a.hi*b.hi : ℝ))
  have lo : l ≤ (b.lo:ℝ)*x ∧ (b.lo:ℝ)*x ≤ r := by
    apply between h.1 h.2
    all_goals rw [mul_comm (b.lo:ℝ)]; simp only [l,r]; grind
  have hi : l ≤ (b.hi:ℝ)*x ∧ (b.hi:ℝ)*x ≤ r := by
    apply between h.1 h.2
    all_goals rw [mul_comm (b.hi:ℝ)]; simp only [l,r]; grind
  rw [mul_comm _ x] at lo hi
  exact between g.1 g.2 lo.1 lo.2 hi.1 hi.2

theorem inv (h : Bound a x) (p : 0 < a.lo) : Bound (a⁻¹) x⁻¹ := by
  change ((a.hi⁻¹ : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((a.lo⁻¹ : ℚ) : ℝ)
  push_cast
  exact ⟨by simpa using one_div_le_one_div_of_le (h.pos p) h.2,
    by simpa using one_div_le_one_div_of_le (Rat.cast_pos.mpr p) h.1⟩

theorem div (h : Bound a x) (g : Bound b y) (p : 0 < b.lo) : Bound (a / b) (x / y) := by
  rw [div_eq_mul_inv]
  exact h.mul (g.inv p)

theorem half (h : Bound a x) : Bound (a / 2) (x / 2) := h.div two (by decide +kernel)
theorem sixth (h : Bound a x) : Bound (a / 6) (x / 6) := h.div six (by decide +kernel)

end Bound

theorem lo_mul (l : 0 ≤ a.lo) (r : 0 ≤ b.lo) : (a*b).lo = a.lo*b.lo := by
  change (product a b).lo = _
  rw [product,ite_eq_left ⟨l,r⟩]

theorem hi_mul (l : 0 ≤ a.lo) (r : 0 ≤ b.lo) : (a*b).hi = a.hi*b.hi := by
  change (product a b).hi = _
  rw [product,ite_eq_left ⟨l,r⟩]

theorem lo_diff (a b : Bounds) : (a-b).lo = a.lo - b.hi := by
  rw [sub_eq_add_neg a.lo]
  rfl

theorem hi_diff (a b : Bounds) : (a-b).hi = a.hi - b.lo := by
  rw [sub_eq_add_neg a.hi]
  rfl

theorem miss (lt : a.hi < 1) : 0 < (1-a).lo := by
  rw [lo_diff]
  exact sub_pos.mpr lt

def lg (a : Bounds) : Bounds := ⟨(Fast.logs a.lo).lo,(Fast.logs a.hi).hi⟩

def bits (a : Bounds) : Bounds := ⟨(Fast.binaryLog a.lo).lo,(Fast.binaryLog a.hi).hi⟩

theorem Bound.lg (h : Bound a x) (l : 0 < a.lo) : Bound (lg a) (log x) :=
  ⟨(Fast.logs_spec l).1.trans (log_le_log (Rat.cast_pos.mpr l) h.1),
    (log_le_log (h.pos l) h.2).trans (Fast.logs_spec (l.trans_le h.order)).2⟩

theorem Bound.bits (h : Bound a x) (l : 0 < a.lo) (r : a.hi ≤ 1 / 2) :
    Bound (bits a) (binEntropy x) := by
  have u := l.trans_le h.order
  have m : (a.hi:ℝ) ≤ 2⁻¹ := by
    rw [← one_div]
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr r
  have p := Rat.cast_pos (K := ℝ) |>.mpr l
  have h₀ : (a.lo:ℝ) ∈ Icc (0:ℝ) 2⁻¹ := ⟨p.le,h.1.trans (h.2.trans m)⟩
  have h₁ : (a.hi:ℝ) ∈ Icc (0:ℝ) 2⁻¹ := ⟨(Rat.cast_pos.mpr u).le,m⟩
  have k : x ∈ Icc (0:ℝ) 2⁻¹ := ⟨p.le.trans h.1,h.2.trans m⟩
  have lt : a.hi < 1 := by linarith
  exact ⟨(Fast.bit_spec ⟨l,h.order.trans_lt lt⟩).1.trans
      (binEntropy_strictMonoOn.monotoneOn h₀ k h.1),
    (binEntropy_strictMonoOn.monotoneOn k h₁ h.2).trans (Fast.bit_spec ⟨u,lt⟩).2⟩

theorem Bound.sq (h : Bound a x) : Bound (a*a) (x^2) := by
  rw [pow_two]
  exact h.mul h

theorem Bound.cube (h : Bound a x) : Bound (a*a*a) (x^3) := by
  rw [pow_succ]
  exact h.sq.mul h

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
