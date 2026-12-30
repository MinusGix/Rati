/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionSettlement

/-!
# The inverse-logarithm boundary on a power clock

At observation n, the information scale is n raised to a positive
real exponent. Summing a power times a log power along this clock changes
the power threshold. At exact equality the logarithmic exponent decides,
including the divergent endpoint −1.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Filter Asymptotics

def profile (a b : ℝ) (n : ℕ) : ℝ := (n:ℝ)^a * Real.log n ^ b

private theorem log_small (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ b ≤ (n:ℝ)^ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop b he).def zero_lt_one)] with n h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε), one_mul] at h
  exact (le_abs_self _).trans h

private theorem upper {a c : ℝ} (b : ℝ) (h : a < c) :
    ∀ᶠ n in atTop, profile a b n ≤ (n:ℝ)^c := by
  filter_upwards [log_small b (sub_pos.mpr h), eventually_gt_atTop 0] with n hn hn'
  refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (n:ℝ)^a)).trans_eq ?_
  rw [← Real.rpow_add (by positivity : 0 < (n:ℝ)), add_sub_cancel]

private theorem lower_power {a c : ℝ} (b : ℝ) (h : c < a) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^c ≤ profile a b n := by
  filter_upwards [upper (a := c) (c := a) (-b) h, eventually_gt_atTop 1] with n hn hn'
  have l : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn')
  rw [profile, Real.rpow_neg l.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hn
  exact hn

theorem profile_nonneg (a b : ℝ) : ∀ᶠ n in atTop, 0 ≤ profile a b n := by
  filter_upwards [eventually_gt_atTop 1] with n hn
  have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  unfold profile
  positivity

private theorem below {a : ℝ} (b : ℝ) (h : a < -1) : Summable (profile a b) := by
  obtain ⟨c, hc, hc'⟩ := exists_between h
  apply Summable.of_norm_bounded_eventually (Real.summable_nat_rpow.mpr hc')
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [upper b hc, profile_nonneg a b] with n h1 h2
  rwa [Real.norm_of_nonneg h2]

private theorem above {a : ℝ} (b : ℝ) (h : -1 < a) : ¬ Summable (profile a b) := by
  intro hs
  have k : Summable (fun n : ℕ => (n:ℝ)^(-1:ℝ)) := by
    apply Summable.of_norm_bounded_eventually hs
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [lower_power b h] with n hn
    rwa [Real.norm_of_nonneg (by positivity)]
  exact lt_irrefl _ (Real.summable_nat_rpow.mp k)

private theorem critical_neg {b : ℝ} (hb : b ≤ 0) : Summable (profile (-1) b) ↔ b < -1 := by
  have mono : ∀ᶠ n in atTop, profile (-1) b (n+1) ≤ profile (-1) b n := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have h : (1:ℝ) < n := by exact_mod_cast hn
    have le : (n:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast n.le_succ
    have hn' := zero_lt_one.trans h
    have hp := Real.log_pos h
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hn' le (by norm_num))
      (Real.rpow_le_rpow_of_nonpos hp (Real.log_le_log hn' le) hb)
      (by have := Real.log_pos (h.trans_le le); positivity) (by positivity)
  rw [← summable_condensed_iff_of_eventually_nonneg (profile_nonneg _ _) mono]
  have hc : (Real.log 2)^b ≠ 0 := (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _).ne'
  rw [← Real.summable_nat_rpow, ← summable_mul_left_iff (f := fun n : ℕ => (n:ℝ)^b) hc]
  refine summable_congr_atTop (Eventually.of_forall fun n => ?_)
  simp only [profile, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg_one, Real.log_pow,
    Real.mul_rpow (Nat.cast_nonneg _) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]
  field_simp

private theorem critical (b : ℝ) : Summable (profile (-1) b) ↔ b < -1 := by
  rcases le_or_gt b 0 with hb|hb
  · exact critical_neg hb
  refine iff_of_false (fun hs => ?_) (by linarith)
  have k : Summable (profile (-1) 0) := by
    apply Summable.of_norm_bounded_eventually hs
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [profile_nonneg (-1) 0,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n hn h
    rw [Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h hb.le) (by positivity)
  linarith [(critical_neg le_rfl).mp k]

theorem profile_iff (a b : ℝ) :
    Summable (profile a b) ↔ a < -1 ∨ a = -1 ∧ b < -1 := by
  rcases lt_trichotomy a (-1) with h|rfl|h
  · exact iff_of_true (below b h) (.inl h)
  · simp [critical]
  · exact iff_of_false (above b h) (by grind)

end Rati.SLT.Disclosure
