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

variable {x y p q m : ℝ}

private theorem positive_split (hy : 0 ≤ y) (hxy : y ≤ x)
    (hp : 0 ≤ p) (hm : 1 ≤ m) :
    (∀ t ∈ Icc 1 m, (x - y) / 3 ≤ t ^ p * x - t ^ q * y) ∨
    (∀ t ≥ m ^ 2, (x - y) / 3 ≤ t ^ q * y - t ^ p * x) := by
  rcases le_total q p with h | h
  · left
    intro t ht
    have he := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht.1 h) hy
    have hu := le_mul_of_one_le_left (sub_nonneg.mpr hxy)
      (Real.one_le_rpow ht.1 hp)
    linarith only [he, hu, hxy]
  let d := q - p
  have hd : 0 ≤ d := sub_nonneg.mpr h
  have he (t : ℝ) (ht : 1 ≤ t) : t ^ q = t ^ p * t ^ d := by
    rw [← Real.rpow_add (zero_lt_one.trans_le ht), show p + d = q by unfold d; ring]
  rcases le_total (m ^ d * y) (x - (x - y) / 3) with hl | hl
  · left
    intro t ht
    rw [he t ht.1, mul_assoc, ← mul_sub]
    have hh := (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (zero_le_one.trans ht.1) ht.2 hd) hy).trans hl
    have hi : (x - y) / 3 ≤ x - t ^ d * y := by linarith
    exact hi.trans (le_mul_of_one_le_left (by linarith) (Real.one_le_rpow ht.1 hp))
  · right
    intro t ht
    have ht' := (one_le_pow₀ (n := 2) hm).trans ht
    rw [he t ht', mul_assoc, ← mul_sub]
    have hh := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sq_nonneg m) ht hd) hy
    rw [← Real.rpow_natCast_mul (zero_le_one.trans hm),
      mul_comm (↑(2 : ℕ) : ℝ) d, Real.rpow_mul_natCast (zero_le_one.trans hm)] at hh
    have hq' := mul_nonneg (sq_nonneg (m ^ d - 1)) hy
    have hi : (x - y) / 3 ≤ t ^ d * y - x := by linarith only [hh, hq', hl]
    exact hi.trans (le_mul_of_one_le_left (by linarith) (Real.one_le_rpow ht' hp))

theorem power_split (hxy : y ≤ x) (hp : 0 ≤ p) (hq : 0 ≤ q) (hm : 1 ≤ m) :
    (∀ t ∈ Icc 1 m, (x - y) / 3 ≤ t ^ p * x - t ^ q * y) ∨
    (∀ t ≥ m ^ 2, (x - y) / 3 ≤ t ^ q * y - t ^ p * x) := by
  rcases le_total 0 y with hy | hy
  · exact positive_split hy hxy hp hm
  rcases le_total x 0 with hx | hx
  · have h := positive_split (q := p) (neg_nonneg.mpr hx) (neg_le_neg hxy) hq hm
    rcases h with h | h
    · exact Or.inl fun t ht => by linarith only [h t ht]
    · exact Or.inr fun t ht => by linarith only [h t ht]
  · left
    intro t ht
    have h₁ := le_mul_of_one_le_left hx (Real.one_le_rpow ht.1 hp)
    have h₂ := mul_le_mul_of_nonpos_right (Real.one_le_rpow ht.1 hq) hy
    linarith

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
