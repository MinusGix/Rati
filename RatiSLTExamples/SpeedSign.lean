/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SpeedObstruction

/-!
# Exact characterization of learnable targets with an unknown speed

A thresholded estimate of the single-action predictor distinguishes
negative, zero, and positive reward without knowing the exponent.
For positive-measure sets of subcritical speeds this attains the
preceding obstruction.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open Rati.Learning Filter Set MeasureTheory
open scoped Topology

/-- Estimate the common half log odds as a scalar parameter. -/
def signal (n : ℕ) := estimate (fun _ : Fin n => (1 : ℝ))

def threshold (n : ℕ) := Real.log n / Real.sqrt n

/-- A single rule independent of the unknown speed and reward. -/
def readSign (n : ℕ) (a : Fin n → Bool) : Option Bool :=
  if |signal n a| ≤ threshold n then none else some (decide (0 < signal n a))

variable {α x : ℝ} {n : ℕ}

theorem signal_law (n : ℕ) (α x : ℝ) :
    (family n x).law α = probeChannel (fun _ : Fin n => 1) (decay α n * x) := by
  change BinaryRegression.law (fun _ : Fin n => decay α n * x) =
    BinaryRegression.law (fun _ => 1 * (decay α n * x))
  simp only [one_mul]

theorem signal_risk (ha : 0 ≤ α) (hx : |x| ≤ 1) (hn : 1 ≤ n) :
    ((family n x).law α).expect (fun a => (signal n a - decay α n * x) ^ 2) ≤
      1 / (curvature ^ 2 * (1 + n)) := by
  rw [signal_law]
  have hu : |decay α n * x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (abs_decay_le_one ha hn)
  have h := estimate_risk_upper (d := fun _ : Fin n => (1 : ℝ)) (by simp) hu
  simpa only [risk, signal, strength, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,
    mul_one] using h

theorem threshold_small (ha : α < 1 / 2) :
    Tendsto (fun n => threshold n / decay α n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show 0 < 1 / 2 - α by linarith)).tendsto_div_nhds_zero
  refine (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, threshold, decay, Real.sqrt_eq_rpow]
  rw [Real.rpow_neg hp.le, div_inv_eq_mul, Real.rpow_sub hp, div_div_eq_mul_div]
  ring

theorem threshold_pos (hn : 1 < n) : 0 < threshold n := by
  have hp : (1 : ℝ) < n := by exact_mod_cast hn
  exact div_pos (Real.log_pos hp) (Real.sqrt_pos_of_pos (by linarith))

theorem threshold_error (ha : 0 ≤ α) (hx : |x| ≤ 1) (hn : 1 < n) :
    ((family n x).law α).expect (fun a => (signal n a - decay α n * x) ^ 2 *
      (threshold n ^ 2)⁻¹) ≤ (curvature ^ 2 * Real.log n ^ 2)⁻¹ := by
  have h := signal_risk ha hx (by omega : 1 ≤ n)
  rw [ProbDist.expect_mul_const]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  have ht := threshold_pos hn
  have hc := curvature_pos
  have hp : (1 : ℝ) < n := by exact_mod_cast hn
  have hi := Real.log_pos hp
  rw [one_div, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity), threshold, div_pow,
    Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith

private theorem stable (ha : α < 1 / 2) (x : ℝ) :
    ∀ᶠ n in atTop, ∀ a, |signal n a - decay α n * x| ≤ threshold n → readSign n a = label x := by
  by_cases hx : x = 0
  · subst x
    exact Eventually.of_forall fun n a he => by
      simp only [mul_zero, sub_zero] at he
      simp [readSign, he, label]
  filter_upwards [(threshold_small ha).eventually (gt_mem_nhds
    (half_pos (abs_pos.mpr hx))), eventually_gt_atTop 1] with n h hn
  have hp : 0 < decay α n := Real.rpow_pos_of_pos (by positivity) _
  have ht := threshold_pos hn
  rw [div_lt_iff₀ hp] at h
  intro a he
  obtain ⟨hl, hu⟩ := abs_le.mp he
  rcases lt_or_gt_of_ne hx with hx | hx
  · rw [abs_of_neg hx] at h
    have h₁ : signal n a < -threshold n := by linarith
    have h₂ : signal n a < 0 := by linarith
    have h₃ : threshold n < |signal n a| := by rw [abs_of_neg h₂]; linarith
    simp [label, hx.ne, hx.not_gt, readSign, h₃.not_ge, h₂.not_gt]
  · rw [abs_of_pos hx] at h
    have h₁ : threshold n < signal n a := by linarith
    have h₂ := ht.trans h₁
    have h₃ := h₁.trans_le (le_abs_self _)
    simp [label, hx.ne', hx, readSign, h₃.not_ge, h₂]

/-- Error probability tends to zero, including at zero reward. -/
theorem sign_error (ha : 0 ≤ α) (ha' : α < 1 / 2) (hx : |x| ≤ 1) :
    Tendsto (fun n => ((family n x).law α).expect
      (fun a => if readSign n a = label x then 0 else 1)) atTop (𝓝 0) := by
  have hc := curvature_pos
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hu := (((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp ht).const_mul_atTop
    (sq_pos_of_pos hc)).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun n => Finset.sum_nonneg fun a _ =>
      mul_nonneg (((family n x).law α).nonneg a) (by dsimp only; split <;> norm_num)) ?_
  filter_upwards [stable ha' x, eventually_gt_atTop 1] with n hn hn'
  refine le_trans (((family n x).law α).expect_mono ?_) (threshold_error ha hx hn')
  intro a
  split
  · positivity
  · rename_i h
    have ht' := threshold_pos hn'
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact (pow_le_pow_left₀ ht'.le (le_of_not_ge (mt (hn a) h)) 2).trans_eq (sq_abs _)

theorem readSign_tv (ha : 0 ≤ α) (ha' : α < 1 / 2) (hx : |x| ≤ 1) :
    Tendsto (fun n => tvDist (((family n x).law α).bind (Channel.ofDet (readSign n)).kernel)
      (ProbDist.dirac (label x))) atTop (𝓝 0) := by
  simp_rw [tv_error]
  exact sign_error ha ha' hx

variable {S : Set ℝ} {Y : Type*} [MetricSpace Y] {g : ℝ → Y}

/-- A target is learnable on every subcritical speed in a set of
positive measure exactly when it factors through the three signs. -/
theorem learnable_iff (hS : MeasurableSet S) (hp : 0 < volume S)
    (hb : S ⊆ Ico 0 (1 / 2)) :
    Learnable S g ↔ ∃ f : Option Bool → Y, ∀ x, |x| ≤ 1 → g x = f (label x) := by
  constructor
  · intro h
    have hm : volume S ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono hb)
    exact ⟨fun s => g (reference s), fun x hx =>
      h.constant_on_sign hS hp hm hx (reference_mem _) (label_reference _).symm⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun n a => f (readSign n a), fun x hx α ha ε he => ?_⟩
    rw [hf x hx]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (sign_error (hb ha).1 (hb ha).2 hx) (fun n => ?_) fun n => ?_
    · refine Finset.sum_nonneg fun a _ => mul_nonneg (((family n x).law α).nonneg _) ?_
      dsimp only
      split <;> norm_num
    · apply ProbDist.expect_mono
      intro a
      by_cases h : readSign n a = label x
      · simp [h, he.not_ge]
      · simp only [ite_eq_right h]
        split <;> norm_num

theorem square_impossible (hS : MeasurableSet S) (hp : 0 < volume S) (hb : volume S ≠ ⊤) :
    ¬ Learnable S (fun x => x ^ 2) := by
  intro h
  have he := h.constant_on_sign hS hp hb (x := 1 / 2) (y := 1) (by norm_num) (by norm_num)
    (by norm_num [label])
  norm_num at he

end Rati.SLT.DiscountProbe.UnknownSpeed
