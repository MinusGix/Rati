/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveTarget

/-!
# Entropy bounds for marks of probability at most one third
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Dialogue TwoReader

open Rati.Condensation.Bracket

theorem log_floor : 0.69 ≤ log 2 := by
  have h := ln_spec (show (0 : ℚ) < 2 by norm_num)
  have k : ((0.69 : ℚ) : ℝ) < (ln 2).lo := Rat.cast_lt.mpr (by decide +kernel)
  norm_num at k h ⊢
  exact k.le.trans h.1

private theorem third : binEntropy (1 / 3 : ℝ) ≤ 0.64 := by
  have h := binary_spec (show (1 / 3 : ℚ) ∈ Ioo 0 1 by decide +kernel)
  have k : ((Bracket.binary (1 / 3)).hi : ℝ) < (0.64 : ℚ) := Rat.cast_lt.mpr (by decide +kernel)
  norm_num at k h ⊢
  exact h.2.trans k.le

private theorem sixth : binEntropy (1/6 : ℝ) ≤ 0.46 := by
  have h := binary_spec (show (1/6 : ℚ) ∈ Ioo 0 1 by decide +kernel)
  have k : ((Bracket.binary (1/6)).hi : ℝ) < (0.46 : ℚ) := Rat.cast_lt.mpr (by decide +kernel)
  norm_num at k h ⊢
  exact h.2.trans k.le

variable {x y q r : ℝ}

/-- The slope at the right endpoint of the small interval. -/
theorem third_slope (a : 0 ≤ x) (l : x ≤ y) (b : y ≤ 1 / 3) :
    log 2 * (y-x) ≤ binEntropy y - binEntropy x := by
  rcases l.eq_or_lt with rfl|lt
  · simp
  have u := a.trans_lt lt
  have v : y < 1 := by linarith only [b]
  have k := strictConcave_binEntropy.concaveOn.le_slope_of_hasDerivAt
    ⟨a,lt.le.trans v.le⟩ ⟨u.le,v.le⟩ lt (hasDerivAt_binEntropy u.ne' v.ne)
  rw [slope_def_field,← log_div (sub_pos.mpr v).ne' u.ne'] at k
  exact (le_div_iff₀ (sub_pos.mpr lt)).mp ((log_le_log (by norm_num)
    ((le_div_iff₀ u).mpr (by linarith only [b]))).trans k)

theorem side_slope (n : Noise) (a : 0 ≤ x) (l : x ≤ y) (b : y ≤ 1 / 3) :
    log 2 * (y-x) ≤ 2*(side n.p y - side n.p x) := by
  have m (t : ℝ) (p : 0 ≤ t) (u : t ≤ 1) := third_slope (mul_nonneg p a)
    (mul_le_mul_of_nonneg_left l p) ((mul_le_of_le_one_left (a.trans l) u).trans b)
  unfold side
  linarith only [m _ n.pos.le (by linarith only [n.small]),
    m (1-n.p) (by linarith only [n.small]) (by linarith only [n.pos])]

theorem side_concave (n : Noise) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (side n.p) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb e
  have aux {t : ℝ} (p : 0 ≤ t) (u : t ≤ 1) :
      a*binEntropy (t*x)+b*binEntropy (t*y) ≤ binEntropy (t*(a*x+b*y)) := by
    have m {z : ℝ} (h : z ∈ Icc (0:ℝ) 1) : t*z ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg p h.1,(mul_le_of_le_one_right p h.2).trans u⟩
    rw [show t*(a*x+b*y) = a*(t*x)+b*(t*y) by ring]
    exact strictConcave_binEntropy.concaveOn.2 (m hx) (m hy) ha hb e
  simp only [smul_eq_mul,side]
  linarith only [aux n.pos.le (by linarith only [n.small]),
    aux (t := 1-n.p) (by linarith only [n.small]) (by linarith only [n.pos])]

theorem side_sum (n : Noise) (a : 0 < q) (b : q < r) (c : r ≤ 1 / 3)
    (u : q ≤ x) (v : q ≤ y) (k : x ≤ 1 / 3) (l : y ≤ 1 / 3) (s : q + r ≤ x + y) :
    side n.p r - side n.p y ≤ side n.p x - side n.p q := by
  have m {w z : ℝ} (p : 0 ≤ w) (h : w ≤ z) (t : z ≤ 1 / 3) : side n.p w ≤ side n.p z :=
    (Diagonal.side_rises n).monotoneOn ⟨p,by linarith⟩ ⟨p.trans h,by linarith⟩ h
  rcases le_or_gt r x with h|h
  · linarith only [m (a.trans b).le h k,m a.le v l]
  let α := (r-x)/(r-q)
  let β := (x-q)/(r-q)
  have p : 0 ≤ α := div_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr b.le)
  have t : 0 ≤ β := div_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr b.le)
  have e : α+β = 1 := by
    unfold α β
    rw [← add_div,sub_add_sub_cancel,div_self (sub_ne_zero.mpr b.ne')]
  have q1 : q ∈ Icc (0:ℝ) 1 := ⟨a.le,by linarith⟩
  have r1 : r ∈ Icc (0:ℝ) 1 := ⟨(a.trans b).le,by linarith⟩
  have i := (side_concave n).2 q1 r1 p t e
  have j := (side_concave n).2 r1 q1 p t e
  simp only [smul_eq_mul] at i j
  rw [show α*q+β*r = x by unfold α β; field_simp; ring] at i
  rw [show α*r+β*q = q+r-x by unfold α β; field_simp; ring] at j
  linarith only [i,j,m (w := q+r-x) (by linarith) (by linarith) l,
    congrArg (· * (side n.p q + side n.p r)) e]

/-- Entropy of the larger conditional probability of a single mark. -/
def peakH (n : Noise) (x : ℝ) := binEntropy ((1-n.p)*x)

theorem peakH_bounds (n : Noise) (h : x ∈ Icc (0 : ℝ) (1 / 3)) :
    0 ≤ peakH n x ∧ peakH n x ≤ 0.64 := by
  have p := mul_nonneg (show 0 ≤ 1-n.p by linarith only [n.small]) h.1
  have u := (mul_le_of_le_one_left h.1 (sub_le_self 1 n.pos.le)).trans h.2
  exact ⟨binEntropy_nonneg p (by linarith only [u]),
    (binEntropy_strictMonoOn.monotoneOn ⟨p,by linarith only [u]⟩ (by norm_num) u).trans third⟩

theorem peakH_small (n : Noise) (h : x ∈ Icc (0 : ℝ) (1 / 3)) :
    peakH n x ≤ 0.46 ∨ peakH n x ≤ 2.76*x := by
  have k : peakH n x ≤ binEntropy x :=
    binEntropy_strictMonoOn.monotoneOn
      ⟨mul_nonneg (by linarith only [n.small]) h.1,by nlinarith only [n.pos,h.1,h.2]⟩
      ⟨h.1,by linarith only [h.2]⟩ (mul_le_of_le_one_left h.1 (sub_le_self 1 n.pos.le))
  rcases le_or_gt x (1/6) with l|p
  · exact .inl (k.trans ((binEntropy_strictMonoOn.monotoneOn
      ⟨h.1,by linarith only [h.2]⟩ (by norm_num) l).trans sixth))
  right
  have a : 0 < x := by linarith only [p]
  have b := strictConcave_binEntropy.concaveOn.2
    (show x ∈ Icc (0:ℝ) 1 from ⟨h.1,by linarith only [h.2]⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp)
    (div_nonneg (by norm_num : (0:ℝ) ≤ 1/6) a.le)
    (sub_nonneg.mpr ((div_le_one a).mpr p.le)) (by ring)
  simp only [smul_eq_mul,mul_zero,binEntropy_zero,add_zero,div_mul_cancel₀ _ a.ne'] at b
  have c := mul_le_mul_of_nonneg_right (b.trans sixth) a.le
  rw [mul_right_comm,div_mul_cancel₀ _ a.ne'] at c
  linarith only [k,c]

end Rati.Condensation.NoisyParity.Masks.Interactive
