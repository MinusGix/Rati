/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TubeShift
import Rati.Learning.LogEpoch

/-! # Following a curve over a rescaled prefix of a record -/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {x y z u v K B a b h d r : ℝ}

variable {f : ℝ → ℝ} {s t : ℝ}
open LogEpoch
variable {S T : ℕ → ℝ} {ε δ C : ℝ}

def Shadows (S T : ℕ → ℝ) (f : ℝ → ℝ) (ε r : ℝ) :=
  ∀ n, T n < r ^ 2 → |S n / r - f (T n / r ^ 2)| < ε

def Visits (S T : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ ε > (0 : ℝ), ∃ᶠ j in atTop, Shadows S T f ε (start j)

def Universal (S T : ℕ → ℝ) :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = 0 → Visits S T f

theorem early (C : ℝ) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ s t, 2 ≤ t → t ≤ r + 1 →
      s ^ 2 ≤ t * (C + 3 * log (log t)) → |s / r| < ε := by
  have h₁ := (tendsto_const_nhds (x := 2 * (C + 3 * log 2))).div_atTop
    (tendsto_id (α := ℝ))
  have h₂ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul 6)
  have hh := h₁.add h₂
  rw [mul_zero, add_zero] at hh
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hh.eventually (gt_mem_nhds (sq_pos_of_pos he))] with r hr h s t ht hl hs
  have hp := zero_lt_one.trans_le hr
  have h₃ := hl.trans (show r + 1 ≤ 2 * r by linarith only [hr])
  have h₄ := zero_lt_two.trans_le ht
  have h₅ := (log_le_self (log_nonneg (one_lt_two.le.trans ht))).trans (log_le_log h₄ h₃)
  have hu := hs.trans (mul_le_mul h₃
    (show C + 3 * log (log t) ≤ C + 3 * log (2 * r) by linarith only [h₅])
    (nonneg_of_mul_nonneg_right ((sq_nonneg s).trans hs) h₄) (by positivity))
  rw [Real.log_mul (by norm_num) hp.ne'] at hu
  rw [← sq_lt_sq₀ (abs_nonneg _) he.le, sq_abs, div_pow]
  refine lt_of_le_of_lt ?_ h
  change s ^ 2 / r ^ 2 ≤ 2 * (C + 3 * log 2) / r + 6 * (log r / r)
  field_simp
  linarith only [hu]

theorem Curve.early_shift (hf : Curve K f) (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ x t, 0 ≤ t → t ≤ r + 1 →
      |f ((x - t) / r ^ 2) - f (x / r ^ 2)| < ε := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (2 * K / ε)] with r hr h
    x t ht hl
  have hp := zero_lt_one.trans_le hr
  apply lt_of_le_of_lt (hf.lip _ _)
  rw [sub_div, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have hu := (div_lt_iff₀ he).mp h
  have ht' : t ≤ 2 * r := by linarith only [hr, hl]
  linarith only [mul_le_mul_of_nonneg_left ht' hf.nonneg, mul_lt_mul_of_pos_right hu hp]

theorem absorb (hs : |s / r| < ε)
    (hx : |f ((t - u) / r ^ 2) - f (t / r ^ 2)| < ε)
    (hy : |(v - s) / r - f ((t - u) / r ^ 2)| < ε) :
    |v / r - f (t / r ^ 2)| < 3 * ε := by
  rw [sub_div] at hy
  rw [abs_lt] at hs hx hy ⊢
  constructor <;> linarith only [hs.1, hs.2, hx.1, hx.2, hy.1, hy.2]

end Rati.Learning.Tube
