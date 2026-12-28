/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCalculus
import RatiSLTExamples.Schedules

/-!
# Two ages separate power laws

Write the predictor as i^(-1/2) times x i^p, with p = 1/2 - α ≥ 0.
If x ≥ y, then either the first rescaled signal exceeds the second
throughout [1,m], or the reverse holds throughout [m²,∞). In the
chosen interval the difference is at least (x-y)/3.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Set

variable {x y p q m M h : ℝ}

/-- Extrapolate a power from the gap between log ages.
The slopes of the exponential increase between successive intervals. -/
theorem power_growth (hm : 1 ≤ m) (hM : m ≤ M) (hh : 0 < h)
    (hs : Real.log m ≤ h * (Real.log M - Real.log m)) {d : ℝ} (hd : 0 ≤ d) :
    m ^ d - 1 ≤ h * (M ^ d - m ^ d) := by
  have hp := zero_lt_one.trans_le hm
  have hp' := hp.trans_le hM
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp']
  have hl := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(Real.log m * d)))
    (Real.exp_pos (Real.log m * d)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hl
  have hu := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (Real.log M * d - Real.log m * d)) (Real.exp_pos (Real.log m * d)).le
  rw [← Real.exp_add, sub_add_cancel] at hu
  linarith only [hl, mul_le_mul_of_nonneg_left hu hh.le,
    mul_le_mul_of_nonneg_right hs (mul_nonneg hd (Real.exp_pos (Real.log m * d)).le)]

private theorem positive_split (hy : 0 ≤ y) (hxy : y ≤ x) (hp : 0 ≤ p)
    (hm : 1 ≤ m) (hM : m ≤ M) (hh : 0 < h)
    (hs : Real.log m ≤ h * (Real.log M - Real.log m)) :
    (∀ t ∈ Icc 1 m, (x - y) / (1 + 2 * h) ≤ t ^ p * x - t ^ q * y) ∨
    (∀ t ≥ M, (x - y) / (1 + 2 * h) ≤ t ^ q * y - t ^ p * x) := by
  let r := (x - y) / (1 + 2 * h)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
  have heq : r * (1 + 2 * h) = x - y := div_mul_cancel₀ _ (by positivity)
  rcases le_total q p with hq | hq
  · left
    intro t ht
    have he := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht.1 hq) hy
    have hu := le_mul_of_one_le_left (sub_nonneg.mpr hxy)
      (Real.one_le_rpow ht.1 hp)
    change r ≤ _
    linarith only [he, hu, heq, mul_nonneg hr hh.le]
  let d := q - p
  have hd : 0 ≤ d := sub_nonneg.mpr hq
  have he (t : ℝ) (ht : 1 ≤ t) : t ^ q = t ^ p * t ^ d := by
    rw [← Real.rpow_add (zero_lt_one.trans_le ht), show p + d = q by unfold d; ring]
  rcases le_total (m ^ d * y) (x - r) with hl | hl
  · left
    intro t ht
    rw [he t ht.1, mul_assoc, ← mul_sub]
    have hu := (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (zero_le_one.trans ht.1) ht.2 hd) hy).trans hl
    have hi : r ≤ x - t ^ d * y := by linarith only [hu]
    exact hi.trans (le_mul_of_one_le_left (hr.trans hi) (Real.one_le_rpow ht.1 hp))
  · right
    intro t ht
    have ht' := (hm.trans hM).trans ht
    rw [he t ht', mul_assoc, ← mul_sub]
    have hu := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (zero_le_one.trans (hm.trans hM)) ht hd) hy
    have hg := mul_le_mul_of_nonneg_right (power_growth hm hM hh hs hd) hy
    have hi : r ≤ t ^ d * y - x := by
      apply (mul_le_mul_iff_right₀ hh).mp
      linarith only [heq, hl, hg, mul_le_mul_of_nonneg_left hu hh.le,
        mul_le_mul_of_nonneg_left hl hh.le]
    exact hi.trans (le_mul_of_one_le_left (hr.trans hi) (Real.one_le_rpow ht' hp))

/-- Use the same two windows to separate every pair of rescaled powers.
The loss depends on the ratio of the early log age to the gap. -/
theorem power_split_of_log (hxy : y ≤ x) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hm : 1 ≤ m) (hM : m ≤ M) (hh : 0 < h)
    (hs : Real.log m ≤ h * (Real.log M - Real.log m)) :
    (∀ t ∈ Icc 1 m, (x - y) / (1 + 2 * h) ≤ t ^ p * x - t ^ q * y) ∨
    (∀ t ≥ M, (x - y) / (1 + 2 * h) ≤ t ^ q * y - t ^ p * x) := by
  rcases le_total 0 y with hy | hy
  · exact positive_split hy hxy hp hm hM hh hs
  rcases le_total x 0 with hx | hx
  · have h' := positive_split (q := p) (neg_nonneg.mpr hx) (neg_le_neg hxy) hq hm hM hh hs
    rcases h' with hl | hl
    · exact Or.inl fun t ht => by
        have hu := hl t ht
        rwa [neg_sub_neg, mul_neg, mul_neg, neg_sub_neg] at hu
    · exact Or.inr fun t ht => by
        have hu := hl t ht
        rwa [neg_sub_neg, mul_neg, mul_neg, neg_sub_neg] at hu
  · left
    intro t ht
    have h₁ := le_mul_of_one_le_left hx (Real.one_le_rpow ht.1 hp)
    have h₂ := mul_le_mul_of_nonpos_right (Real.one_le_rpow ht.1 hq) hy
    exact (div_le_self (sub_nonneg.mpr hxy) (by linarith : 1 ≤ 1 + 2 * h)).trans
      (by linarith only [h₁, h₂])

theorem power_split (hxy : y ≤ x) (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 1 ≤ m) :
    (∀ t ∈ Icc 1 m, (x - y) / 3 ≤ t ^ p * x - t ^ q * y) ∨
    (∀ t ≥ m ^ 2, (x - y) / 3 ≤ t ^ q * y - t ^ p * x) := by
  have he : m ≤ m ^ 2 := by nlinarith
  have hs : Real.log m ≤ 1 * (Real.log (m ^ 2) - Real.log m) := by
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  simpa only [show (1 : ℝ) + 2 * 1 = 3 by norm_num] using
    power_split_of_log hxy hp hq hm he zero_lt_one hs

theorem tanh_slope {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (h : v ≤ u) :
    2 * curvature * (u - v) ≤ Real.tanh u - Real.tanh v := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have ht := score_decrease (d := fun _ : Unit => 1) (by simp) hv hu (fun _ => false)
  simp [score, scoreTerm, strength] at ht
  apply (mul_le_mul_iff_left₀ (sub_pos.mpr h)).mp
  linarith only [ht]

/-- Reward and speed are both unknown to the learner. -/
def domain := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)

def predictor (n : ℕ) (w : ℝ × ℝ) (i : Fin n) := decay w.2 (i.val + 1) * w.1

def exposure (n : ℕ) := cumulative (decay (1 / 2)) n

variable {n : ℕ} {w : ℝ × ℝ}

theorem predictor_mem (hw : w ∈ domain) (i : Fin n) : |predictor n w i| ≤ 1 := by
  rw [predictor, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hw.1)).trans
    (abs_decay_le_one hw.2.1 (Nat.succ_pos _))

theorem exposure_pos (i : Fin n) : 0 < exposure n i :=
  Real.rpow_pos_of_pos (by positivity) _

theorem predictor_factor (w : ℝ × ℝ) (i : Fin n) :
    predictor n w i = exposure n i * ((i.val + 1 : ℝ) ^ (1 / 2 - w.2) * w.1) := by
  unfold predictor exposure cumulative decay
  rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, ← Real.rpow_add (by positivity),
    show -(1 / 2 : ℝ) + (1 / 2 - w.2) = -w.2 by ring]

end Rati.SLT.DiscountProbe.Ages
