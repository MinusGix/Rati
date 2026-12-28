/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TwoPointLoss

/-!
# Regret of a choice between two actions

Let g be the value of taking the first action minus the value of the
second, and p the probability of taking the first. An error costs the
size of the gap. The two-point comparison permits randomized choices.
The upper estimates convert a noisy comparison into expected regret,
including the case of a squared cost and a safe outside option.
-/

noncomputable section
namespace Rati.Learning.BinaryDecision

open Set

def regret (g p : ℝ) := max g 0 - g * p

def choose (z : ℝ) : ℝ := if 0 ≤ z then 1 else 0

theorem choose_mem (z : ℝ) : choose z ∈ Icc (0 : ℝ) 1 := by
  unfold choose
  split <;> simp

variable {g p z d t x : ℝ}

theorem regret_nonneg (g : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ regret g p := by
  rw [regret, sub_nonneg]
  rcases le_total 0 g with h | h
  · exact (mul_le_of_le_one_right h hp.2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg h hp.1).trans (le_max_right _ _)

theorem regret_positive (hg : 0 ≤ g) : regret g p = g * (1 - p) := by
  rw [regret, max_eq_left hg]
  ring

theorem regret_negative (hg : g ≤ 0) : regret g p = -g * p := by
  rw [regret, max_eq_right hg, neg_mul, zero_sub]

theorem regret_bound (hd : 0 ≤ d)
    (high : 0 ≤ g → z < 0 → g ≤ d) (low : g ≤ 0 → 0 ≤ z → -g ≤ d) :
    regret g (choose z) ≤ d := by
  rcases le_total 0 g with h | h
  · rw [regret_positive h, choose]
    split
    · simpa using hd
    · simpa using high h (lt_of_not_ge (by assumption))
  rw [regret_negative h, choose]
  split
  · simpa using low h (by assumption)
  · simpa using hd

theorem plugin (g z : ℝ) : regret g (choose z) ≤ |z - g| :=
  regret_bound (abs_nonneg _) (fun _ _ => by linarith only [neg_le_abs (z-g), ‹z < 0›])
    (fun _ _ => by linarith only [le_abs_self (z-g), ‹0 ≤ z›])

/-- Comparing x with t can also be used to compare their squares. -/
theorem square_bound (hx : 0 ≤ x) (ht : 0 ≤ t) (hp : p ∈ Icc (0 : ℝ) 1)
    (hd : regret (x - t) p ≤ d) (hbin : p = 0 ∨ p = 1) :
    regret (x ^ 2 - t ^ 2) p ≤ d ^ 2 + 2 * t * d := by
  have h := (regret_nonneg _ hp).trans hd
  rcases le_total t x with hl | hl
  · rw [regret_positive (sub_nonneg.mpr (pow_le_pow_left₀ ht hl 2))]
    rw [regret_positive (sub_nonneg.mpr hl)] at hd
    rcases hbin with rfl | rfl
    · simp only [sub_zero, mul_one] at hd ⊢
      linarith only [pow_le_pow_left₀ hx (show x ≤ d + t by linarith) 2]
    · rw [sub_self, mul_zero]
      positivity
  rw [regret_negative (sub_nonpos.mpr (pow_le_pow_left₀ hx hl 2))]
  rw [regret_negative (sub_nonpos.mpr hl)] at hd
  rcases hbin with rfl | rfl
  · rw [mul_zero]
    positivity
  · rw [mul_one] at hd ⊢
    linarith only [mul_le_mul_of_nonneg_left hd ht, sq_nonneg (t-x), sq_nonneg d]

theorem choose_binary (z : ℝ) : choose z = 0 ∨ choose z = 1 := by
  unfold choose
  split <;> simp

variable {Y : Type*} [Fintype Y]

def risk (P : ProbDist Y ℝ) (g : ℝ) (r : Y → ℝ) :=
  P.expect fun y => regret g (r y)

/-- An overlap lower bound at any pair where the preferred action
changes and both gaps are at least d in magnitude. -/
theorem two_point (P Q : ProbDist Y ℝ) {g₁ g₂ : ℝ} {r : Y → ℝ}
    (hr : ∀ y, r y ∈ Icc (0 : ℝ) 1) (hd : 0 ≤ d) (h₁ : d ≤ g₁) (h₂ : g₂ ≤ -d) :
    d * (1 - tvDist P Q) / 2 ≤ max (risk P g₁ r) (risk Q g₂ r) := by
  have he := two_point_loss P Q (D := d) (fun y => regret_nonneg g₁ (hr y))
    (fun y => regret_nonneg g₂ (hr y)) (fun y => by
      rw [regret_positive (hd.trans h₁), regret_negative (show g₂ ≤ 0 by linarith)]
      linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (hr y).2),
        mul_le_mul_of_nonneg_right h₂ (hr y).1])
  change d * (1 - tvDist P Q) ≤ risk P g₁ r + risk Q g₂ r at he
  linarith only [he, le_max_left (risk P g₁ r) (risk Q g₂ r),
    le_max_right (risk P g₁ r) (risk Q g₂ r)]

/-- One second moment suffices for either decision. -/
theorem risk_bounds (P : ProbDist Y ℝ) {r : Y → ℝ} {s C : ℝ}
    (hr : ∀ y, r y = 0 ∨ r y = 1) (hs : 0 < s)
    (he : P.expect (fun y => regret (x - t) (r y) ^ 2) ≤ C * s ^ 2) :
    risk P (x - t) r ≤ (1 + C) * s ∧
    (0 ≤ x → 0 ≤ t → risk P (x ^ 2 - t ^ 2) r ≤ C * s ^ 2 + 2 * t * ((1 + C) * s)) := by
  have hm : risk P (x - t) r ≤ (1 + C) * s := by
    have ht := P.expect_mono (fun y => show s * regret (x - t) (r y) ≤
      s ^ 2 + regret (x - t) (r y) ^ 2 by
        linarith only [sq_nonneg (s - regret (x - t) (r y)), sq_nonneg s,
          sq_nonneg (regret (x - t) (r y))])
    rw [ProbDist.expect_const_mul, ProbDist.expect_add, ProbDist.expect_const] at ht
    apply (mul_le_mul_iff_right₀ hs).mp
    unfold risk
    linarith only [ht, he]
  refine ⟨hm, fun hx ht => ?_⟩
  have hh (y : Y) : r y ∈ Icc (0 : ℝ) 1 := by rcases hr y with h | h <;> simp [h]
  have hu := P.expect_mono (fun y => square_bound hx ht (hh y) le_rfl (hr y))
  rw [ProbDist.expect_add, ProbDist.expect_const_mul] at hu
  exact hu.trans (add_le_add he (mul_le_mul_of_nonneg_left hm (by positivity)))

end Rati.Learning.BinaryDecision
