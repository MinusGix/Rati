/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EvidenceComparison
import RatiSLTExamples.HistoryScore
import RatiSLTExamples.HistoryVisibility

/-!
# A single test direction controls every speed up to an endpoint

Take the projection for the fastest allowed decay, b ≤ 1/2. Its late
terms carry at least one sixth of its total strength. At speed α ≤ b
the squared drift in that projection gains at least a factor n^(b-α).
Total energy gains at most n^(2(b-α)). Both suffice for the same order
of the integrated evidence when the speed gap has sublevel exponents.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Finset BinaryEvidence BinaryRegression Filter

def endpointStrength (b : ℝ) (n : ℕ) := strength (cumulative (decay b) n)

variable {n : ℕ} {x α b : ℝ}

theorem endpoint_atTop (hb : b ≤ 1 / 2) : Tendsto (endpointStrength b) atTop atTop :=
  (cumulative_decay_diverges_iff b).mpr hb

theorem tail_fraction (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hb : b ≤ 1 / 2) :
    endpointStrength b n ≤ 6 * strength (tailWeights b n) := by
  let R := (n : ℝ) ^ (1/2 - b)
  have hR : 0 ≤ R := by unfold R; positivity
  have h (i : Fin n) : cumulative (decay b) n i ^ 2 ≤
      tailWeights b n i ^ 2 + R * exposure n i ^ 2 := by
    rw [tailWeights]
    split_ifs with hi
    · rw [zero_pow (by decide : 2 ≠ 0), zero_add, cumulative, factor_decay b, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hu : (i.val + 1) ^ 2 ≤ n :=
        (Nat.pow_le_pow_left hi 2).trans (by rw [sq]; exact Nat.sqrt_le _)
      have he := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (↑(i.val+1) : ℝ) ^ 2)
        (show (↑(i.val+1) : ℝ) ^ 2 ≤ (n : ℝ) by exact_mod_cast hu) (sub_nonneg.mpr hb)
      rwa [← Real.rpow_natCast_mul (by positivity), mul_comm (↑(2 : ℕ) : ℝ),
        Real.rpow_mul_natCast (by positivity)] at he
    · exact le_add_of_nonneg_right (by positivity)
  have he := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, ← mul_sum] at he
  change endpointStrength b n ≤ strength (tailWeights b n) + R * strength (exposure n) at he
  rw [exposure, strength_critical_cumulative] at he
  have hu : (harmonic n : ℝ) ≤ 5 * (logSize n / 4) := (harmonic_upper n).trans (by linarith)
  have ht : R * (logSize n / 4) ≤ strength (tailWeights b n) := tail_lower hn hl hb
  linarith only [he, ht, mul_le_mul_of_nonneg_left hu hR]

theorem late_factor (ha : α ≤ b) {i : Fin n} (hi : n.sqrt ≤ i.val) :
    (n : ℝ) ^ ((b-α)/2) * cumulative (decay b) n i ≤ cumulative (decay α) n i := by
  have hu : n ≤ (i.val+1) ^ 2 := (Nat.lt_succ_sqrt' n).le.trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ hi) 2)
  rw [cumulative, cumulative, decay_factor α b]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold decay; positivity)
  have he := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ n)
    (show (n : ℝ) ≤ (↑(i.val+1) : ℝ) ^ 2 by exact_mod_cast hu)
    (by linarith : 0 ≤ (b-α)/2)
  rwa [← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat,
    show 2 * ((b-α)/2) = b-α by ring] at he

theorem drift_lower_nonneg (hn : 1 ≤ n) (hl : 4 ≤ logSize n)
    (hb : b ≤ 1 / 2) (ha : 0 ≤ α) (hab : α ≤ b) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    curvature / 3 * (n : ℝ) ^ ((b-α)/2) * x * endpointStrength b n ≤
      drift (predictor n (x, α)) (cumulative (decay b) n) := by
  let R := (n : ℝ) ^ ((b-α)/2)
  have hR : 0 ≤ R := by unfold R; positivity
  have hc := curvature_pos
  have he : 2 * curvature * R * x * strength (tailWeights b n) ≤
      drift (predictor n (x, α)) (cumulative (decay b) n) := by
    rw [strength, drift, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hd : 0 ≤ cumulative (decay b) n i := by unfold cumulative decay; positivity
    have hu : 0 ≤ predictor n (x, α) i :=
      mul_nonneg (by unfold decay; positivity) hx
    have hs := tanh_slope (predictor_mem (w := (x, α))
      ⟨⟨by dsimp; linarith, hx'⟩, ha, hab.trans hb⟩ i) (by simp : |(0 : ℝ)| ≤ 1) hu
    rw [sub_zero, Real.tanh_zero, sub_zero] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hd)
    rw [tailWeights]
    split_ifs with hi
    · rw [zero_pow (by decide : 2 ≠ 0), mul_zero]
      positivity
    have hm : R * cumulative (decay b) n i * x ≤ predictor n (x, α) i :=
      mul_le_mul_of_nonneg_right (late_factor hab (le_of_not_gt hi)) hx
    linarith only [mul_le_mul_of_nonneg_left hm
      (by positivity : 0 ≤ 2 * curvature * cumulative (decay b) n i)]
  change curvature / 3 * R * x * _ ≤ _
  linarith only [he, mul_le_mul_of_nonneg_left (tail_fraction hn hl hb)
    (by positivity : 0 ≤ curvature * R * x)]

theorem drift_lower_abs (hn : 1 ≤ n) (hl : 4 ≤ logSize n)
    (hb : b ≤ 1 / 2) (ha : 0 ≤ α) (hab : α ≤ b) (hx : |x| ≤ 1) :
    curvature / 3 * (n : ℝ) ^ ((b-α)/2) * |x| * endpointStrength b n ≤
      |drift (predictor n (x, α)) (cumulative (decay b) n)| := by
  have h := drift_lower_nonneg hn hl hb ha hab (abs_nonneg _) hx
  rcases le_total 0 x with h₀ | h₀
  · rw [abs_of_nonneg h₀] at h ⊢
    exact h.trans (le_abs_self _)
  rw [abs_of_nonpos h₀] at h ⊢
  have he : drift (predictor n (-x, α)) (cumulative (decay b) n) =
      -drift (predictor n (x, α)) (cumulative (decay b) n) := by
    simp [drift, predictor, Real.tanh_neg, Finset.sum_neg_distrib]
  rw [he] at h
  exact h.trans (neg_le_abs _)

end Rati.SLT.DiscountProbe.Ages
