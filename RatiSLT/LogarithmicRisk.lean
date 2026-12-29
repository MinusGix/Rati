/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PowerComparison

/-! # Characterizing the logarithm of risk without taking a log of zero

Positive powers of the proxy force eventual strict positivity.
Comparisons of risks then give a sharp one-sided bound or a
limit for the ratio of their logarithms.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {R X : ℕ → ℝ} {a b : ℝ}

theorem power_slack (ht : Tendsto X atTop (𝓝 0)) (hx : ∀ᶠ n in atTop, 0 < X n)
    (he : ∀ b > (1 : ℝ), (fun n => X n ^ b) =O[atTop] R) (ha : 1 < a) :
    (fun n => X n ^ a) =o[atTop] R := by
  obtain ⟨b, hb, hb'⟩ := exists_between ha
  exact (power_small ht hx hb').trans_isBigO (he b hb)

theorem log_ratio_upper (ht : Tendsto X atTop (𝓝 0)) (hx : ∀ᶠ n in atTop, 0 < X n)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n)
    (he : ∀ b > (1 : ℝ), (fun n => X n ^ b) =O[atTop] R) (ha : 1 < a) :
    ∀ᶠ n in atTop, 0 < R n ∧ log (R n) / log (X n) < a := by
  obtain ⟨b, hb, hb'⟩ := exists_between ha
  have hh := (power_slack ht hx he hb).eventuallyLE
  filter_upwards [hx, hr, ht.eventually (gt_mem_nhds zero_lt_one), hh] with n hn hr' h₁ h₂
  rw [Real.norm_of_nonneg (rpow_nonneg hn.le _), Real.norm_of_nonneg hr'] at h₂
  refine ⟨(rpow_pos_of_pos hn _).trans_le h₂, lt_of_le_of_lt ?_ hb'⟩
  rw [div_le_iff_of_neg (log_neg hn h₁), ← log_rpow hn]
  exact log_le_log (rpow_pos_of_pos hn _) h₂

theorem log_ratio_limit (ht : Tendsto X atTop (𝓝 0)) (hx : ∀ᶠ n in atTop, 0 < X n)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n)
    (he : ∀ b > (1 : ℝ), (fun n => X n ^ b) =O[atTop] R) (hu : R =O[atTop] X) :
    Tendsto (fun n => log (R n) / log (X n)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha =>
    (log_ratio_upper ht hx hr he ha).mono fun _ h => h.2⟩
  obtain ⟨b, hb, hb'⟩ := exists_between ha
  have hh : X =o[atTop] (fun n => X n ^ b) := by
    simpa only [Real.rpow_one] using power_small ht hx hb'
  have hh' := (hu.trans_isLittleO hh).eventuallyLE
  filter_upwards [hx, ht.eventually (gt_mem_nhds zero_lt_one), hh',
    log_ratio_upper ht hx hr he (by norm_num : (1 : ℝ) < 2)] with n hn h₁ h₂ h₃
  rw [Real.norm_of_nonneg h₃.1.le, Real.norm_of_nonneg (rpow_nonneg hn.le _)] at h₂
  refine hb.trans_le ?_
  rw [le_div_iff_of_neg (log_neg hn h₁), ← log_rpow hn]
  exact log_le_log h₃.1 h₂

end Rati.SLT.Switch
