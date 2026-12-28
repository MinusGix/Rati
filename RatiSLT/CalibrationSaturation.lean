/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CalibrationLimits

/-!
# Saturation beyond the model's fitted range

When the projected drift is large compared with the learner's
information, the fit saturates at an endpoint. Precision is then
asymptotic to the absolute drift. This can happen even when the
learner expects almost no information.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

open BinaryRegression Filter Asymptotics
open scoped Topology

/-- Endpoint in the direction of a nonzero drift. -/
def endpoint (x : ℝ) := if x < 0 then (-1 : ℝ) else 1

theorem abs_endpoint (x : ℝ) : |endpoint x| = 1 := by unfold endpoint; split <;> norm_num

theorem endpoint_sq (x : ℝ) : endpoint x ^ 2 = 1 := by rw [← sq_abs, abs_endpoint, one_pow]

variable {ι : Type*} [Fintype ι] {d : ι → ℝ}

theorem response_le_size (hd : ∀ i, |d i| ≤ 1) : response d 1 ≤ size d := by
  have he := (response_slope hd (by norm_num : |(0 : ℝ)| ≤ 1) abs_one.le zero_le_one).2
  simpa only [response_zero, sub_zero, mul_one] using he

theorem precision_close (hd : ∀ i, |d i| ≤ 1) (s : ℝ) :
    abs (precision d s - |s|) ≤ size d := by
  have h := response_le_size hd
  have h₁ := response_pos d
  have h₂ : Real.sqrt (size d) ≤ size d := by
    nlinarith only [root_ge d, Real.sq_sqrt (size_pos d).le]
  rw [precision, excess]
  have he : max (|s| - response d 1) 0 ≤ |s| :=
    max_le (sub_le_self _ h₁.le) (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [root_pos d, h, le_max_left (|s| - response d 1) 0],
    by linarith only [h₂, he]⟩

variable {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {D : ∀ n, I n → ℝ} {V : ∀ n, I n → ℝ} {x : ℝ} {N : ℕ → ℝ}

theorem saturation (hd : ∀ n i, |D n i| ≤ 1) (hx : x ≠ 0)
    (hn : ∀ᶠ n in atTop, 0 < N n)
    (hs : Tendsto (fun n => size (D n) / N n) atTop (𝓝 0))
    (hv : Tendsto (fun n => drift (V n) (D n) / N n) atTop (𝓝 x)) :
    (∀ᶠ n in atTop, fit (D n) (drift (V n) (D n)) = endpoint x) ∧
    Tendsto (fun n => precision (D n) (drift (V n) (D n)) / N n) atTop (𝓝 |x|) := by
  constructor
  · rcases hx.lt_or_gt with h | h
    · have he := hv.eventually_lt hs.neg (by simpa using h)
      filter_upwards [he, hn] with n h' hN
      rw [← neg_div, div_lt_div_iff_of_pos_right hN] at h'
      rw [endpoint, ite_eq_left h]
      exact fit_low _ (h'.le.trans (neg_le_neg (response_le_size (hd n))))
    · have he := hs.eventually_lt hv h
      filter_upwards [he, hn] with n h' hN
      rw [div_lt_div_iff_of_pos_right hN] at h'
      rw [endpoint, ite_eq_right h.not_gt]
      exact fit_high _ ((response_le_size (hd n)).trans h'.le)
  · have h₁ := hv.abs.sub hs
    have h₂ := hv.abs.add hs
    rw [sub_zero] at h₁
    rw [add_zero] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_ <;>
      filter_upwards [hn] with n hN <;>
      rw [abs_div, abs_of_pos hN] <;>
      first | rw [← sub_div] | rw [← add_div]
    · exact div_le_div_of_nonneg_right
        (by linarith only [(abs_le.mp (precision_close (hd n) (drift (V n) (D n)))).1]) hN.le
    · exact div_le_div_of_nonneg_right
        (by linarith only [(abs_le.mp (precision_close (hd n) (drift (V n) (D n)))).2]) hN.le

theorem saturation_rate (hd : ∀ n i, |D n i| ≤ 1) (hx : x ≠ 0)
    (hn : ∀ᶠ n in atTop, 0 < N n)
    (hs : Tendsto (fun n => size (D n) / N n) atTop (𝓝 0))
    (hv : Tendsto (fun n => drift (V n) (D n) / N n) atTop (𝓝 x)) :
    Tendsto (fun n => rate (D n) (V n) (endpoint x) * N n ^ 2) atTop (𝓝 ((x ^ 2)⁻¹)) := by
  obtain ⟨hl, hp⟩ := saturation hd hx hn hs hv
  have he := (hp.inv₀ (abs_ne_zero.mpr hx)).pow 2
  rw [inv_pow, sq_abs] at he
  refine he.congr' ?_
  filter_upwards [hl] with n h
  rw [rate, scale, h, sub_self, abs_zero, zero_add, width, inv_div]
  ring

theorem saturation_limit (hd : ∀ n i, |D n i| ≤ 1) (hx : x ≠ 0)
    (hn : Tendsto N atTop atTop)
    (hs : Tendsto (fun n => size (D n) / N n) atTop (𝓝 0))
    (hv : Tendsto (fun n => drift (V n) (D n) / N n) atTop (𝓝 x)) :
    Tendsto (fun n => rate (D n) (V n) (endpoint x)) atTop (𝓝 0) := by
  obtain ⟨hl, hp⟩ := saturation hd hx (hn.eventually (eventually_gt_atTop 0)) hs hv
  refine (rate_tendsto_iff V D _).mpr ⟨tendsto_const_nhds.congr' (hl.mono fun _ h => h.symm), ?_⟩
  have he := hp.pos_mul_atTop (abs_pos.mpr hx) hn
  refine he.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with n hN
  rw [div_mul_cancel₀ _ hN.ne']

end Rati.SLT.DiscountProbe.Calibration
