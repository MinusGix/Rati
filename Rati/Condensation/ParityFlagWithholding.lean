/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPriceGap

/-!
# Verifying the five withholding tests on an interval

At the moving kink p factor out p itself. The remaining entropy of the
third atom is bounded below at the two noise endpoints by concavity.
For the fixed kinks use the most expensive allocation of hidden mass.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
open Real Set Rati.Learning

open Rati.Condensation.Bracket

open Contact

variable {p A B R G : Bounds} {θ c w : ℚ} {r a b z g : ℝ}

def residualAtom (t : ℚ) : ℚ := if 0 < t then (Fast.atomLog t).lo else 0

private theorem atom_le (q : ℚ) :
    (residualAtom q : ℝ) ≤ negMulLog (max (q : ℝ) 0) := by
  unfold residualAtom
  split
  next u =>
    rw [max_eq_left (Rat.cast_nonneg.mpr u.le)]
    exact (Fast.part_spec u).1
  next u =>
    rw [max_eq_right (Rat.cast_nonpos.mpr (le_of_not_gt u))]
    simp

def extraAtom (p : Bounds) (c : ℚ) : ℚ :=
  min (residualAtom (1-c-p.lo)) (residualAtom (1-c-p.hi))

theorem extraAtom_le (h : Bound p z) (hp : Half p) (hc : 0 < c) :
    (extraAtom p c : ℝ) ≤ negMulLog (max (1-c-z) 0) := by
  have t := atom_le (1-c-p.hi)
  have s := atom_le (1-c-p.lo)
  have e := Rat.cast_pos (K := ℝ) |>.mpr hp.1
  have f := Rat.cast_pos (K := ℝ) |>.mpr hc
  unfold extraAtom
  push_cast at t s ⊢
  have lo := max_le_max (sub_le_sub_left h.2 (1-(c:ℝ))) (le_refl 0)
  have hi := max_le_max (sub_le_sub_left h.1 (1-(c:ℝ))) (le_refl 0)
  exact between (concaveOn_negMulLog.subset Icc_subset_Ici_self (convex_Icc _ _))
    (le_max_right _ _) (max_le (by linarith) zero_le_one) ⟨lo,hi⟩
    ((min_le_right _ _).trans t) ((min_le_left _ _).trans s)

def hidden (p A B : Bounds) (w : ℚ) :=
  min p.hi w * A.hi + (w-min p.hi w) * B.hi

private theorem hidden_le (h : Bound p z) (hz : 0 ≤ z) (ha : Bound A a) (hb : Bound B b)
    (ord : B.hi ≤ A.hi) (hw : 0 ≤ w) :
    lost z a b w ≤ (hidden p A B w : ℝ) := by
  unfold hidden lost
  push_cast
  have t := Rat.cast_nonneg (K := ℝ) |>.mpr hw
  have l := mul_le_mul_of_nonneg_left ha.2 (le_min hz t)
  have m := mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.mpr (min_le_right z (w:ℝ)))
  have u := sub_nonneg.mpr (min_le_min h.2 (le_refl (w:ℝ)))
  have v := sub_nonneg.mpr ((Rat.cast_le (K := ℝ)).mpr ord)
  linarith only [l,m,mul_nonneg u v]

def credit (p R A : Bounds) := p*((1+R)*(-lg p)-A)

def fixed (p R A B G : Bounds) (w : ℚ) :=
  decide (hidden p A B w ≤ (Fast.atomLog w + R*(Fast.binaryLog w-G)).lo)

def clear (p R A B G : Bounds) (θ c : ℚ) :=
  let m := credit p R A
  (decide (B.hi ≤ A.hi) && decide (0 ≤ m.lo)) &&
    decide (hidden p A B (1-c) ≤ ((1+R)*Fast.atomLog (1-c)).lo) &&
    decide (0 ≤ (m+R*(Fast.atomLog c+point (extraAtom p c)-G)).lo) &&
    fixed p R A B G (1-c) && fixed p R A B G (1-θ)

private theorem fixed_ok (h : Bound p z) (hz : 0 ≤ z) (hr : Bound R r)
    (ha : Bound A a) (hb : Bound B b) (ord : B.hi ≤ A.hi)
    (hg : Bound G g) (hw : w ∈ Ioo (0 : ℚ) 1) (ok : fixed p R A B G w) :
    lost z a b w + r*g ≤ FlagBound.binary r w := by
  have bit : Bound (Fast.binaryLog w) (binEntropy w) := Fast.bit_spec hw
  have cost : Bound (Fast.atomLog w) (negMulLog w) := Fast.part_spec hw.1
  have t := cost.add (hr.mul (bit.sub hg))
  have u := (hidden_le h hz ha hb ord hw.1.le).trans
    ((Rat.cast_le.mpr (of_decide_eq_true ok)).trans t.1)
  unfold FlagBound.binary
  linarith only [u]

theorem Bound.nonneg (h : Bound A a) (e : 0 ≤ A.lo) : 0 ≤ a :=
  (Rat.cast_nonneg.mpr e).trans h.1

theorem one_sub_mem (h : w ∈ Ioo (0 : ℚ) 1) : 1-w ∈ Ioo (0 : ℚ) 1 :=
  ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩

theorem clear_ok {y : ℝ} (h : Bound p z) (hp : Half p) (hr : Bound R r) (pos : 0 ≤ r)
    (ha : Bound A a) (hb : Bound B b) (hg : Bound G (binEntropy (2 * (1 - z) * y)))
    (ht : θ ∈ Ioo (0 : ℚ) 1) (hc : c ∈ Ioo (0 : ℚ) 1) (ok : clear p R A B G θ c) :
    Clearance z θ c y r a b := by
  simp only [clear,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ord,u⟩,v⟩,t⟩,f⟩,j⟩ := ok
  have l := (h.pos hp.1).le
  have m := h.mul (((one.add hr).mul (h.lg hp.1).neg).sub ha)
  have d := m.nonneg u
  have c₁ := one_sub_mem hc
  have e₁ : Bound (Fast.atomLog (1-c)) (negMulLog ((1-c:ℚ):ℝ)) := Fast.part_spec c₁.1
  have e := (hidden_le h l ha hb ord c₁.1.le).trans
    ((Rat.cast_le.mpr v).trans ((one.add hr).mul e₁).1)
  have a₁ : Bound (Fast.atomLog c) (negMulLog c) := Fast.part_spec hc.1
  have i := (m.add (hr.mul ((a₁.add (exact_point (extraAtom p c))).sub hg))).nonneg t
  have w := mul_le_mul_of_nonneg_left (extraAtom_le h hp hc.1) pos
  have g := fixed_ok h l hr ha hb ord hg c₁ f
  have k := fixed_ok h l hr ha hb ord hg (one_sub_mem ht) j
  push_cast at e g k
  refine ⟨?_,e,?_,g,k⟩
  · rw [dominant,negMulLog]
    linarith only [d]
  rw [crowded,negMulLog]
  linarith only [w,i]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
