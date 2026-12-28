/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogShiftTail
import RatiSLT.ProbeOscillation

/-! # The upper fluctuation of the latent price correction

Transfer a positive upper limit on Z²/W to one on g(Z)-log W.
On the iterated logarithm scale the extra logarithm leaves a
triple logarithm of information and an additive log 2.
-/

noncomputable section
namespace Rati.SLT.NormalBand
open MeasureTheory Set Filter Real Rati.Learning
open scoped Topology

variable {Z W : ℕ → ℝ} {g : ℝ → ℝ} {c d : ℝ}

theorem reference_limit (hg : Tendsto (fun z => g z - 2 * log z) atTop (𝓝 0))
    (hw : Tendsto W atTop atTop) (hd : 0 < d) :
    Tendsto (fun n => g (√(d * W n)) - log (W n)) atTop (𝓝 (log d)) := by
  have he := (hg.comp (Real.tendsto_sqrt_atTop.comp
    (hw.const_mul_atTop hd))).add_const (log d)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with n hn
  rw [Function.comp_apply, Function.comp_apply, log_sqrt (mul_pos hd hn).le, log_mul hd.ne' hn.ne']
  ring

theorem IncreasingReport.upper_log (hf : IncreasingReport g)
    (hg : Tendsto (fun z => g z - 2 * log z) atTop (𝓝 0)) (hw : Tendsto W atTop atTop)
    (hz : UpperLimit (fun n => Z n ^ 2 / W n) c) (hc : 0 < c) :
    UpperLimit (fun n => g (Z n) - log (W n)) (log c) := by
  have hp := hw.eventually (eventually_gt_atTop 0)
  constructor
  · intro b hb
    obtain ⟨d, hd, hd'⟩ := exists_between ((log_lt_iff_lt_exp hc).mp hb)
    have hd₀ := hc.trans hd
    have he := reference_limit hg hw hd₀
    filter_upwards [hz.eventual d hd, hp,
      he.eventually (gt_mem_nhds ((log_lt_iff_lt_exp hd₀).mpr hd'))] with n hn hv hu
    have hx := (div_lt_iff₀ hv).mp hn
    have hs : g (Z n) < g (√(d * W n)) := by
      rw [hf.lt, abs_of_nonneg (sqrt_nonneg _), Real.lt_sqrt (abs_nonneg _), sq_abs]
      exact hx
    exact (sub_lt_sub_right hs _).trans hu
  intro b hb
  obtain ⟨d, hd, hd'⟩ := exists_between ((lt_log_iff_exp_lt hc).mp hb)
  have hd₀ := (exp_pos b).trans hd
  have he := (reference_limit hg hw hd₀).eventually
    (lt_mem_nhds ((lt_log_iff_exp_lt hd₀).mpr hd))
  refine ((hz.frequent d hd').and_eventually (hp.and he)).mono fun n hn => ?_
  have hx := (lt_div_iff₀ hn.2.1).mp hn.1
  have hs : g (√(d * W n)) < g (Z n) := by
    rw [hf.lt, abs_of_nonneg (sqrt_nonneg _),
      Real.sqrt_lt (mul_pos hd₀ hn.2.1).le (abs_nonneg _), sq_abs]
    exact hx
  exact hn.2.2.trans (sub_lt_sub_right hs _)

end Rati.SLT.NormalBand

namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter Real Rati.Learning Local NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}

theorem Typical.latent_upper (h : H.Typical X ω) :
    UpperLimit (fun n => H.latentLevel X ω n -
      log (log (log (H.timePath X n ω)))) (log 2) := by
  have hz : UpperLimit (fun n =>
      H.standardized X n ω ^ 2 / log (log (H.timePath X n ω))) 2 := by
    simp only [standardized_sq]
    exact h.lil.square_limit
  have he := logShift_report.upper_log logShift_tail h.lil.loglog_top hz zero_lt_two
  refine he.transfer ?_
  exact h.latent_approx.congr fun n => by rw [sub_sub_sub_cancel_right]

end Rati.SLT.DiscountProbe.ProbePlan
