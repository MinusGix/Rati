/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagRegions
import Rati.Condensation.ParityFlagFastLog

/-!
# Rational bounds for flag prices

Round payment down and the density times its log up. A certificate
can use negative credits. Only nonnegative quantities multiply
an inexact logarithm. All other scalar operations are exact.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
open Real Set Rati.Learning
open Rati.Condensation.Bracket

variable {p θ K r L x g a b t : ℚ}

/-- A lower bound. A width of zero uses the exact endpoint. -/
def fee (r x : ℚ) : ℚ := if x = 0 then 0 else (Fast.atomLog (1 - x)).lo + r * (Fast.binaryLog x).lo

theorem fee_le (hr : 0 ≤ r) (hx : x ∈ Ico (0 : ℚ) 1) :
    (fee r x : ℝ) ≤ payment r x := by
  by_cases z : x = 0
  · simp [fee,z,payment]
  rw [fee,ite_eq_right z]
  have h := (Fast.part_spec (sub_pos.mpr hx.2)).1
  have g := (Fast.bit_spec (show x ∈ Ioo (0 : ℚ) 1 from ⟨lt_of_le_of_ne hx.1 (Ne.symm z),hx.2⟩)).1
  push_cast at h ⊢
  exact add_le_add h (mul_le_mul_of_nonneg_left g (Rat.cast_nonneg.mpr hr))

def reserve (r L x : ℚ) := fee r x - L * x

theorem reserve_le (hr : 0 ≤ r) (hx : x ∈ Ico (0 : ℚ) 1) :
    (reserve r L x : ℝ) ≤ residual r L x := by
  simp only [reserve,Rat.cast_sub,Rat.cast_mul,residual]
  exact sub_le_sub (fee_le hr hx) le_rfl

/-- Price and base for one axis. -/
structure Rate where
  price : ℚ
  base : ℚ

def Rate.real (A : Rate) : Tariff := ⟨A.price,A.base⟩

def Rate.ok (A : Rate) (θ : ℚ) : Bool :=
  decide (0 ≤ A.price) && decide (0 ≤ reserve A.price A.base θ)

/-- The two scaled cell credits on an endpoint of the width interval. -/
structure Mark where
  mass : ℚ
  off : ℚ
  on : ℚ

def Mark.real (X : Mark) : Bid := ⟨X.mass,X.off,X.on⟩

def Mark.ok (X : Mark) : Bool :=
  decide (0 ≤ X.mass) && decide (X.mass = 0 → X.off = 0 ∧ X.on = 0)

variable {A B : Rate} {X Y : Mark}

theorem Rate.valid (ht : θ ∈ Ico (0 : ℚ) 1) (v : A.ok θ) : A.real.Valid θ := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at v
  exact ⟨Rat.cast_nonneg.mpr v.1,(Rat.cast_nonneg.mpr v.2).trans (reserve_le v.1 ht)⟩

theorem Mark.valid (e : X.ok) : X.real.Valid := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at e
  simpa [Bid.Valid,real] using e

def testRate (θ K : ℚ) (A : Rate) (g x a : ℚ) : Bool :=
  decide (g * (x * (K + (Fast.logs g).hi - A.base) + a) ≤
    min (reserve A.price A.base θ) (reserve A.price A.base (min (x * g) θ)))

theorem testRate_sound (ht : θ ∈ Ico (0 : ℚ) 1) (hr : 0 ≤ A.price) (hg : 0 < g)
    (hx : 0 ≤ x) (h : testRate θ K A g x a) :
    Allows θ K A.real g x a := by
  have u : min (x * g) θ ∈ Ico (0 : ℚ) 1 :=
    ⟨le_min (mul_nonneg hx hg.le) ht.1,lt_of_le_of_lt (min_le_right _ _) ht.2⟩
  simp only [testRate,decide_eq_true_eq] at h
  have v := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_min] at v
  have lg := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Fast.logs_spec hg).2 (Rat.cast_nonneg (K := ℝ) |>.mpr hx))
    (Rat.cast_nonneg (K := ℝ) |>.mpr hg.le)
  have l := (le_min_iff.mp v).1.trans (reserve_le hr ht)
  have r := (le_min_iff.mp v).2.trans (reserve_le hr u)
  push_cast at l r
  unfold Allows Rate.real
  dsimp only
  exact Quiet.of_min (Rat.cast_nonneg.mpr ht.1) (mul_nonneg (Rat.cast_nonneg.mpr hx)
    (Rat.cast_nonneg.mpr hg.le)) (by linarith only [l,lg]) (by linarith only [r,lg])

def checks (p θ K : ℚ) (A : Rate) (X : Mark) (on : ℚ := K) : Bool :=
  testRate θ K A (2 * p) X.mass X.off && testRate θ on A (2 * (1 - p)) X.mass X.on

theorem screens {on : ℚ} (hp : p ∈ Ioo (0 : ℚ) 1) (ht : θ ∈ Ico (0 : ℚ) 1)
    (hr : 0 ≤ A.price) (hx : 0 ≤ X.mass) (h : checks p θ K A X on) :
    Screens p θ K A.real X.real on := by
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp h
  have f := testRate_sound ht hr (mul_pos (by decide +kernel : (0 : ℚ) < 2) hp.1) hx l
  have k := testRate_sound ht hr (mul_pos (by decide +kernel : (0 : ℚ) < 2)
    (sub_pos.mpr hp.2)) hx u
  push_cast at f k
  exact ⟨f,k⟩

def floorCost (p θ : ℚ) (A : Rate) (X : Mark) : ℚ :=
  min (min (p * X.off + (1 - p) * X.on)
    (X.mass * fee A.price (1 - p) + (1 - p) * X.on))
    (min (X.mass * fee A.price θ + θ * X.on)
    (X.mass * fee A.price θ + p * X.off + (θ - p) * X.on))

theorem corners (hp : p ∈ Ioo (0 : ℚ) 1) (ht : θ ∈ Ico (0 : ℚ) 1)
    (hr : 0 ≤ A.price) (hx : 0 ≤ X.mass) :
    Corners p θ A.real.rate X.real.mass X.real.off X.real.on (floorCost p θ A X) := by
  have s := Rat.cast_nonneg (K := ℝ) |>.mpr hx
  have lo := mul_le_mul_of_nonneg_left (fee_le hr ht) s
  have hi := mul_le_mul_of_nonneg_left
    (fee_le hr (show 1 - p ∈ Ico (0 : ℚ) 1 from
      ⟨sub_nonneg.mpr hp.2.le,sub_lt_self _ hp.1⟩)) s
  push_cast at hi
  simp only [floorCost,Corners,Rate.real,Mark.real,Rat.cast_min,Rat.cast_add,Rat.cast_sub,
    Rat.cast_one,Rat.cast_mul]
  exact ⟨(min_le_left _ _).trans (min_le_left _ _),
    ((min_le_left _ _).trans (min_le_right _ _)).trans (add_le_add_left hi _),
    ((min_le_right _ _).trans (min_le_left _ _)).trans (add_le_add_left lo _),
    ((min_le_right _ _).trans (min_le_right _ _)).trans (add_le_add_left (add_le_add_left lo _) _)⟩

def collision (K g : ℚ) (X Y : Mark) (a b : ℚ) :=
  g * (Y.mass * a + X.mass * b + X.mass * Y.mass * (K + (Fast.logs g).hi))

theorem fits (hg : 0 < g) (hx : 0 ≤ X.mass) (hy : 0 ≤ Y.mass)
    (h : collision K g X Y a b < t) :
    FlagBound.Fits K g X.real.mass Y.real.mass a b t := by
  have le := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Fast.logs_spec hg).2
    (mul_nonneg (Rat.cast_nonneg.mpr hx) (Rat.cast_nonneg.mpr hy))) (Rat.cast_nonneg.mpr hg.le)
  have e := (Rat.cast_lt (K := ℝ)).mpr h
  unfold collision at e
  push_cast at e
  unfold FlagBound.Fits Mark.real
  dsimp only
  linarith only [e,le]

def gap (p θ K : ℚ) (A B : Rate) (X Y : Mark) (z : ℚ) : Bool :=
  let m := z + floorCost p θ A X + floorCost p θ B Y
  decide (0 < m) && decide (collision K (2 * p) X Y X.off Y.off < m) &&
    decide (collision K (2 * (1 - p)) X Y X.on Y.on < m)

variable {z rowOn colOn : ℚ} {X' Y' : Mark}

theorem point (hp : p ∈ Ioo (0 : ℚ) 1) (ht : θ ∈ Ico (0 : ℚ) 1)
    (ha : 0 ≤ A.price) (hb : 0 ≤ B.price)
    (hx : X.ok) (hy : Y.ok) (l : checks p θ K A Y rowOn) (r : checks p θ K B X colOn)
    (h : gap p θ K A B X Y z) : Point p θ K A.real B.real X.real Y.real z rowOn colOn := by
  have e := (Bool.and_eq_true_iff.mp hx).1
  have f := (Bool.and_eq_true_iff.mp hy).1
  have nx : 0 ≤ X.mass := of_decide_eq_true e
  have ny : 0 ≤ Y.mass := of_decide_eq_true f
  simp only [gap,Bool.and_eq_true,decide_eq_true_eq] at h
  have pos := (Rat.cast_pos (K := ℝ)).mpr h.1.1
  have off := fits (mul_pos (by decide +kernel : (0 : ℚ) < 2) hp.1) nx ny h.1.2
  have on := fits (mul_pos (by decide +kernel : (0 : ℚ) < 2) (sub_pos.mpr hp.2)) nx ny h.2
  push_cast at pos off on
  exact ⟨Mark.valid hx,Mark.valid hy,screens hp ht ha ny l,screens hp ht hb nx r,
    _,_,corners hp ht ha nx,corners hp ht hb ny,pos,off,on⟩

def plane (p θ K : ℚ) (A B : Rate) (X X' Y Y' : Mark) (z : ℚ)
    (rowOn : ℚ := K) (colOn : ℚ := K) : Bool :=
  (checks p θ K A Y rowOn && checks p θ K A Y' rowOn &&
    checks p θ K B X colOn && checks p θ K B X' colOn) &&
  (gap p θ K A B X Y z && gap p θ K A B X Y' z &&
   gap p θ K A B X' Y z && gap p θ K A B X' Y' z)

theorem plane_sound (hp : p ∈ Ioo (0 : ℚ) 1) (ht : θ ∈ Ico (0 : ℚ) 1)
    (ha : 0 ≤ A.price) (hb : 0 ≤ B.price)
    (a : X.ok) (b : X'.ok) (c : Y.ok) (d : Y'.ok)
    (h : plane p θ K A B X X' Y Y' z rowOn colOn) :
    Plane p θ K A.real B.real X.real X'.real Y.real Y'.real z rowOn colOn := by
  simp only [plane,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨l,r⟩,u⟩,v⟩,⟨⟨⟨i,j⟩,k⟩,w⟩⟩ := h
  exact ⟨point hp ht ha hb a c l u i,point hp ht ha hb a d r u j,
    point hp ht ha hb b c l v k,point hp ht ha hb b d r v w⟩

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
