/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WindowLimits

/-! # The half-unit limit at a calibrated center

An interval can first be made wide and the tolerance then
made small. The lower estimate also applies off center by
using any cutoff within the cubic range and ignoring the atom.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {G m w U b : ℕ → ℝ} {K M d r s L : ℝ}
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {P : ∀ n, unitInterval → ProbDist (A n) ℝ}
    {Z : ∀ n, A n → ℝ} {f : ∀ n, A n → Bool}

theorem lower_parameters (K : ℝ) (hr : r < 1 / 2) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ d > (0 : ℝ), r < 1 / 2 - (2 / M ^ 2 * (K + 3) + 4 * M * d) := by
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_pow_atTop (α := ℝ) (show 2 ≠ 0 by decide))
  have hl := (ht.mul_const (K + 3)).const_sub (1 / 2)
  rw [zero_mul, sub_zero] at hl
  obtain ⟨M, hM, hm⟩ := ((eventually_ge_atTop 1).and (hl.eventually_const_lt hr)).exists
  refine ⟨M, hM, (1 / 2 - 2 / M ^ 2 * (K + 3) - r) / (8 * M), ?_, ?_⟩
  · exact div_pos (sub_pos.mpr hm) (by linarith)
  have : 0 < M := by linarith
  rw [show 4 * M * ((1 / 2 - 2 / M ^ 2 * (K + 3) - r) / (8 * M)) =
    (1 / 2 - 2 / M ^ 2 * (K + 3) - r) / 2 by field_simp; ring]
  linarith

theorem upper_parameters (K : ℝ) (hr : 1 / 2 < r) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ d ∈ Ioc (0 : ℝ) M,
      (1 + d ^ 2) / 2 + (4 * M * d + 32 * (K + 3 * K ^ 2) / M ^ 2) < r := by
  have ht := (tendsto_const_nhds (x := 32 * (K + 3 * K ^ 2))).div_atTop
    (tendsto_pow_atTop (α := ℝ) (show 2 ≠ 0 by decide))
  have hl := ht.const_add (1 / 2)
  rw [add_zero] at hl
  obtain ⟨M, hM, hm⟩ := ((eventually_ge_atTop 1).and (hl.eventually_lt_const hr)).exists
  let g d := (1 + d ^ 2) / 2 + (4 * M * d + 32 * (K + 3 * K ^ 2) / M ^ 2)
  have hg : Continuous g := by unfold g; fun_prop
  have hg' : g 0 < r := by simpa [g] using hm
  have hh := (hg.continuousWithinAt (s := Ioi 0)).eventually_lt_const hg'
  have hi : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ≤ M :=
    (eventually_le_nhds (zero_lt_one.trans_le hM)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd, hu, he⟩ := (hp.and (hi.and hh)).exists
  exact ⟨M, hM, d, ⟨hd, hu⟩, he⟩

theorem ScoredFamily.lower (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hu : ∀ᶠ n in atTop, 0 ≤ U n) (f : ∀ n, A n → Bool) (hr : r < 1 / 2) :
    ∀ᶠ n in atTop, r < loss (P n) (f n) (G n ^ 2) (U n) (m n / G n) := by
  obtain ⟨M, hM, d, hd, hl⟩ := lower_parameters K hr
  have ht := ((hm.lower_error K M d).const_sub (1 / 2)).eventually_const_lt hl
  filter_upwards [h.window hm hM, hu, ht] with n hn hu' ht'
  refine ht'.trans_le ?_
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
    hn.rule_lower (w := m n / G n) (by rw [mul_div_cancel₀ _ hn.scale.ne', add_zero])
      (show (0 : ℝ) ∈ Icc 0 M from ⟨le_rfl, hn.radius.le⟩) hd (f n)
      (U := U n) (by rw [mul_zero, zero_mul]; exact sub_nonneg.mpr (one_le_exp_iff.mpr hu'))

theorem ScoredFamily.upper (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hu : ∀ᶠ n in atTop, U n ≤ m n ^ 2 / 2)
    (hf : ∀ᶠ n in atTop, Optimal (P n) (f n) (G n ^ 2) (U n) (m n / G n)) (hr : 1 / 2 < r) :
    ∀ᶠ n in atTop, loss (P n) (f n) (G n ^ 2) (U n) (m n / G n) < r := by
  obtain ⟨M, hM, d, hd, hl⟩ := upper_parameters K hr
  have ht := ((hm.upper_error hu hd.1 K M).const_add ((1 + d ^ 2) / 2)).eventually_lt_const hl
  filter_upwards [h.window (hm.add d) hM, (hm.add d).eventually_square (6 * K), hf, ht]
    with n hn hg hf' ht'
  refine lt_of_le_of_lt ?_ ht'
  exact hn.optimal_upper hf' hg (by rw [mul_div_cancel₀ _ hn.scale.ne'])
    (by rw [abs_of_pos hd.1]; exact hd.2) hd.1

theorem ScoredFamily.center_limit (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hu : ∀ᶠ n in atTop, 0 ≤ U n) (he : ∀ᶠ n in atTop, U n ≤ m n ^ 2 / 2)
    (hf : ∀ᶠ n in atTop, Optimal (P n) (f n) (G n ^ 2) (U n) (m n / G n)) :
    Tendsto (fun n => loss (P n) (f n) (G n ^ 2) (U n) (m n / G n)) atTop (𝓝 (1 / 2)) :=
  tendsto_order.mpr ⟨fun _ hr => h.lower hm hu f hr, fun _ hr => h.upper hm he hf hr⟩

end Rati.SLT.Switch
