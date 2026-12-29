/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FrequencyRisk

/-! # A sharp upper bound from a calibrated policy

At the larger cutoff z the calibrated rule pays bounded
normalized loss. Evaluating that rule at w increases the
square root of twice the loss by at most sqrt(B) times
the displacement of the cutoff.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool}

def Optimal (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (B U w : ℝ) : Prop :=
  ∀ g, loss P f B U w ≤ loss P g B U w

theorem frequency_upper (hc : ∀ y, Continuous fun u => P u y)
    (f : A → Bool) (ht : t ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ B) (hu : 0 ≤ U)
    (ha : 0 ≤ a) (hh : 2 * loss P f B U t ≤ a ^ 2) :
    √B * (frequency P f - t) ≤ a :=
  le_of_sq_le_sq ((scaled_frequency hc f ht hb hu).trans hh) ha

theorem loss_triangle (hc : ∀ y, Continuous fun u => P u y)
    (f : A → Bool) (hw : w ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hwt : w ≤ t)
    (hb : 0 ≤ B) (hu : 0 ≤ U) (ha : 0 ≤ a) (hh : 2 * loss P f B U t ≤ a ^ 2) :
    2 * loss P f B U w ≤ (√B * (t - w) + a) ^ 2 := by
  have he := mul_le_mul_of_nonneg_left (frequency_upper hc f ht hb hu ha hh)
    (mul_nonneg (sqrt_nonneg B) (sub_nonneg.mpr hwt))
  rw [mul_mul_mul_comm, mul_self_sqrt hb] at he
  rw [loss_shift hc f hw ht, add_sq, mul_pow, sq_sqrt hb]
  linarith only [hh, he]

def ruleConstant (k : ℝ) := √(2 * (1 + 4 / k))

theorem Geometry.optimal_upper (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hu : 0 ≤ U) (hx : AtRadius P U x)
    (he : divergence P x = U) (hw : 0 < w) (hw' : w ≤ 1 / 2) :
    2 * loss P f B U w ≤ (√B * (max x.val w - w) + ruleConstant k) ^ 2 := by
  let z := max x.val w
  have hz : z ≤ 1 / 2 := max_le hx.half hw'
  have hwz : w ≤ z := le_max_right _ _
  obtain ⟨g, hg⟩ := h.radius_rule hb hk hx he (hw.trans_le hwz) hz
  have hh : 2 * loss P g B U z ≤ ruleConstant k ^ 2 := by
    rw [ruleConstant, sq_sqrt (by positivity)]
    rw [max_eq_right (sub_nonpos.mpr (show x.val ≤ z from le_max_left _ _))] at hg
    linarith only [hg]
  exact (mul_le_mul_of_nonneg_left (hf g) zero_le_two).trans
    (loss_triangle h.continuous g ⟨hw.le, by linarith⟩ ⟨hw.le.trans hwz, by linarith⟩
      hwz hb.le hu (sqrt_nonneg _) hh)

theorem Geometry.frequency_upper (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hu : 0 ≤ U) (hx : AtRadius P U x)
    (he : divergence P x = U) (hw : 0 < w) (hw' : w ≤ 1 / 2) :
    √B * (frequency P f - max x.val w) ≤ ruleConstant k := by
  have hn : 0 ≤ √B * (max x.val w - w) + ruleConstant k :=
    add_nonneg (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (le_max_right _ _))) (sqrt_nonneg _)
  have hh := Switch.frequency_upper h.continuous f ⟨hw.le, by linarith⟩ hb.le hu hn
    (h.optimal_upper hf hb hk hu hx he hw hw')
  linarith only [hh]

end Rati.SLT.Switch
