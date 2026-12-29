/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointFrequency
import RatiSLT.CalibratedFrequency

/-! # Controlling the whole interval up to twice the center

For fixed tolerance the integrated approximation error and
the charge to the endpoint both vanish.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {G m w U b : ℕ → ℝ} {K M d r s L : ℝ}
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {P : ∀ n, unitInterval → ProbDist (A n) ℝ}
    {Z : ∀ n, A n → ℝ} {f : ∀ n, A n → Bool}

theorem ScoredFamily.wide (h : ScoredFamily P Z K G) (hm : CubicRange G m) :
    ∀ᶠ n in atTop, ScoreWindow (P n) (Z n) K (G n) (m n) (m n) := by
  filter_upwards [h.score, h.continuous, hm.info.eventually (eventually_ge_atTop 1),
    hm.grow.eventually (eventually_ge_atTop 1), hm.eventually_linear 4]
    with n hs hc hg hn he
  exact ⟨hs, hc, h.budget, hg, hn, le_rfl, by linarith⟩

theorem CubicRange.wide_error (hm : CubicRange G m) (K : ℝ) :
    Tendsto (fun n => windowError K (G n) (m n) (m n)) atTop (𝓝 0) := by
  have hh := hm.cube.const_mul (2 * K * 8)
  rw [mul_zero] at hh
  have he : Tendsto (fun n => 2 * K * ((m n + m n) ^ 3 / G n)) atTop (𝓝 0) :=
    hh.congr fun n => by ring
  simpa only [windowError, sqrt_zero, add_zero] using he.sqrt.add he

theorem CubicRange.frequency_error (hm : CubicRange G m) (K : ℝ) (hd : 0 < d) :
    Tendsto (fun n => frequencyError K (G n) (m n) d) atTop (𝓝 d) := by
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (d / 4)
    (by positivity)).comp hm.grow).const_mul 16
  have hx : Tendsto (fun n => 16 * m n ^ 3 * exp (-(m n * d / 4))) atTop (𝓝 0) := by
    rw [mul_zero] at he
    refine he.congr fun n => ?_
    simp only [Function.comp_apply, rpow_ofNat, ← mul_assoc]
    ring_nf
  have ha := ((hm.wide_error K).const_mul 8).div_const d
  simpa only [Pi.inv_apply, frequencyError, mul_zero, zero_div, add_zero] using
    ((hm.grow.inv_tendsto_atTop.const_add d).add ha).add hx

theorem ScoredFamily.reference (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hf : ∀ᶠ n in atTop, ProfileAt (P n) (f n) (G n) (w n) (U n) (m n)) :
    let g := fun n => centerRule (P n) (f n) (G n) (w n) (U n) (m n)
    Tendsto (fun n => loss (P n) (g n) (G n ^ 2) (U n) (m n / G n)) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n => actionShift (P n) (g n) (G n) (m n)) atTop (𝓝 0) := by
  intro g
  have ho := h.center_limit hm (hf.mono fun _ hn => hn.stake)
    (hf.mono fun _ hn => hn.level) (f := g) (by
      filter_upwards [hf, hm.info.eventually (eventually_gt_atTop 0)] with n hn hg
      exact hn.center_optimal hg)
  exact ⟨ho, h.calibration hm (hf.mono fun _ hn => hn.stake) ho⟩

end Rati.SLT.Switch
