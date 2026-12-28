/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CalibrationSaturation
import RatiSLTExamples.ProductLimits

/-!
# Two different speeds of approach to the correct discount

For a fresh row of n demonstrations, the actual normalized mismatch
is n^(-α). The learner assumes n^(-β). The mean of its sufficient
statistic grows on the scale n^(1-α-β), while its own information
grows on the scale n^(1-2β).
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

open BinaryRegression Filter
open scoped Topology

/-- Learner's design when the assumed decay exponent is β. -/
abbrev assumed (β : ℝ) := batch (decay β)

/-- Half the actual log odds, with true coefficient x. -/
def actual (α x : ℝ) (n : ℕ) (i : Fin n) := batch (decay α) n i * x

/-- Scale of the mean signed statistic. -/
def crossPower (α β : ℝ) (n : ℕ) := (n : ℝ) ^ (1 - α - β)

variable {α β x : ℝ}

theorem crossPower_eq {n : ℕ} (hn : 1 ≤ n) (α β : ℝ) :
    crossPower α β n = n * decay β n * decay α n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [crossPower, show 1 - α - β = 1 + -β + -α by ring, Real.rpow_add hp, Real.rpow_add hp,
    Real.rpow_one]
  rfl

theorem projected (α β x : ℝ) (n : ℕ) :
    drift (actual α x n) (assumed β n) =
      n * decay β n * Real.tanh (decay α n * x) := by
  simp [actual, assumed, batch, drift, mul_assoc]

theorem projected_error (α β x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |drift (actual α x n) (assumed β n) / crossPower α β n - x| ≤ decay α n * x ^ 2 := by
  have ht : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < decay α n := Real.rpow_pos_of_pos ht _
  have hb : 0 < decay β n := Real.rpow_pos_of_pos ht _
  rw [projected, crossPower_eq hn, mul_div_mul_left _ _ (by positivity),
    div_sub' ha.ne', abs_div, abs_of_pos ha, div_le_iff₀ ha]
  exact (tanh_error _).trans_eq (by ring)

theorem projected_limit (ha : 0 < α) (β x : ℝ) :
    Tendsto (fun n => drift (actual α x n) (assumed β n) / crossPower α β n)
      atTop (𝓝 x) := by
  have ht : Tendsto (decay α) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have hi := ht.mul_const (x ^ 2)
  rw [zero_mul] at hi
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.dist_eq]
  exact projected_error _ _ _ hn

theorem crossPower_top (h : α + β < 1) : Tendsto (crossPower α β) atTop atTop :=
  (tendsto_rpow_atTop (show 0 < 1 - α - β by linarith)).comp tendsto_natCast_atTop_atTop

theorem crossPower_zero (h : 1 < α + β) :
    Tendsto (crossPower α β) atTop (𝓝 0) := by
  unfold crossPower
  rw [show 1 - α - β = -(α + β - 1) by ring]
  exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop

theorem projected_critical (ha : 0 < α) (h : α + β = 1) (x : ℝ) :
    Tendsto (fun n => drift (actual α x n) (assumed β n)) atTop (𝓝 x) := by
  simpa only [crossPower, show 1 - α - β = 0 by linarith, Real.rpow_zero, div_one]
    using projected_limit ha β x

theorem projected_small (ha : 0 < α) (h : 1 < α + β) (x : ℝ) :
    Tendsto (fun n => drift (actual α x n) (assumed β n)) atTop (𝓝 0) := by
  have ht := (projected_limit ha β x).mul (crossPower_zero h)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_mul_cancel₀ _ (by unfold crossPower; positivity)]

private theorem size_small (h : α < β) (h' : α + β < 1) :
    Tendsto (fun n => size (assumed β n) / crossPower α β n) atTop (𝓝 0) := by
  have ht : Tendsto (decay (β - α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have he := (crossPower_top h').inv_tendsto_atTop.add ht
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [size, assumed, strength_batch_decay _ hn, add_div, one_div, crossPower,
    ← Real.rpow_sub hp, show 1 - 2 * β - (1 - α - β) = -(β - α) by ring]
  rfl

theorem projected_saturation (ha : 0 < α) (hx : x ≠ 0) (h : α < β) (h' : α + β < 1) :
    Tendsto (fun n => rate (assumed β n) (actual α x n) (endpoint x)) atTop (𝓝 0) :=
  saturation_limit (batch_bounded (ha.trans h).le) hx (crossPower_top h')
    (size_small h h') (projected_limit ha β x)

theorem projected_saturation_rate (ha : 0 < α) (hx : x ≠ 0) (h : α < β) (h' : α + β < 1) :
    Tendsto (fun n => rate (assumed β n) (actual α x n) (endpoint x) * crossPower α β n ^ 2)
      atTop (𝓝 ((x ^ 2)⁻¹)) :=
  saturation_rate (batch_bounded (ha.trans h).le) hx
    ((crossPower_top h').eventually (eventually_gt_atTop 0))
    (size_small h h') (projected_limit ha β x)

theorem projected_matched (ha : 0 ≤ α) (ha' : α < 1 / 2) (hx : |x| ≤ 1) :
    Tendsto (fun n => rate (assumed α n) (actual α x n) x) atTop (𝓝 0) := by
  have hB := (batch_diverges_iff α).mpr ha'
  exact (rate_tendsto_iff _ _ _).mpr
    ⟨center_tendsto _ (batch_bounded ha) hx hB (by unfold actual; simp [scoreBias, assumed]),
      precision_tendsto _ hB⟩

private theorem power_small (h : β < α) :
    Tendsto (fun n => crossPower α β n / size (assumed β n)) atTop (𝓝 0) := by
  have ht : Tendsto (decay (α - β)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => div_nonneg (by unfold crossPower; positivity)
      (size_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [size, assumed, strength_batch_decay _ hn, crossPower]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_add_of_nonneg_left zero_le_one)).trans_eq ?_
  rw [← Real.rpow_sub hp, show 1 - α - β - (1 - 2 * β) = -(α - β) by ring]
  rfl

theorem projected_zero (hb : 0 ≤ β) (hb' : β < 1 / 2) (h : β < α) (x : ℝ) :
    Tendsto (fun n => rate (assumed β n) (actual α x n) 0) atTop (𝓝 0) := by
  refine (rate_interior_iff _ (batch_bounded hb) (by norm_num : |(0 : ℝ)| < 1)).mpr
    ⟨(batch_diverges_iff β).mpr hb', ?_⟩
  have ht := (projected_limit (hb.trans_lt h) β x).mul (power_small h)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_mul_div_cancel₀ (by unfold crossPower; positivity)]
  simp [scoreBias, drift]

/-- Recovery of an interior, nonzero reward by a direct learner requires
the correct exponent. This holds even when both information budgets diverge. -/
theorem recover_iff (ha : 0 < α) (ha' : α < 1 / 2) (hb : 0 ≤ β)
    (hx : x ≠ 0) (hi : |x| < 1) :
    Tendsto (fun n => meanLoss (assumed β n) (actual α x n) x) atTop (𝓝 0) ↔ β = α := by
  rw [(mean_order (actual α x) (fun _ => x) (batch_bounded hb)).tendsto_zero_iff]
  constructor
  · intro h
    have hb' := (batch_diverges_iff β).mp (information_of_interior _ hi h)
    have hf := ((rate_tendsto_iff _ _ _).mp h).1
    rcases lt_trichotomy β α with hl | he | hg
    · have he := ((rate_tendsto_iff _ _ _).mp (projected_zero hb hb' hl x)).1
      exact (hx (tendsto_nhds_unique hf he)).elim
    · exact he
    · have he := ((rate_tendsto_iff _ _ _).mp
        (projected_saturation ha hx hg (by linarith))).1
      exact (hi.ne (congrArg abs (tendsto_nhds_unique hf he) |>.trans (abs_endpoint _))).elim
  · rintro rfl
    exact projected_matched ha.le ha' hi.le

end Rati.SLT.DiscountProbe.Calibration
