/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bounded tests under a change of prior

Small mean loss under one prior controls a bounded test under
any absolutely continuous prior. The loss need only dominate
the test eventually at each state. There is no uniform cutoff
in the sample size and no bound on the change of density.
For countable mixtures a summable envelope of component
integrals suffices even for unbounded tests.
-/

@[expose] public section
noncomputable section
namespace Rati.SLT.LawFamily
open MeasureTheory Set Filter
open scoped Topology

variable {W : Type*} [MeasurableSpace W] {π ν : Measure W}
    [IsFiniteMeasure π] [IsFiniteMeasure ν] {F G : ℕ → W → ℝ}

theorem inMeasure_of_mean_zero (hi : ∀ n, Integrable (F n) π)
    (hn : ∀ n w, 0 ≤ F n w)
    (ht : Tendsto (fun n => ∫ w, F n w ∂π) atTop (𝓝 0)) :
    TendstoInMeasure π F atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have h := ht.div_const ε
  rw [zero_div] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg (hn n _)]
  exact (le_div_iff₀' hε).mpr
    (mul_meas_ge_le_integral_of_nonneg (.of_forall (hn n)) (hi n) ε)

theorem bounded_test_of_loss (hac : ν ≪ π)
    (hi : ∀ n, Integrable (F n) π) (hn : ∀ n w, 0 ≤ F n w)
    (ht : Tendsto (fun n => ∫ w, F n w ∂π) atTop (𝓝 0))
    (hm : ∀ n, AEStronglyMeasurable (G n) ν)
    (hb : ∀ n w, G n w ∈ Icc (0 : ℝ) 1)
    (hd : ∀ᵐ w ∂ν, ∃ M : ℝ, ∀ᶠ n in atTop, G n w ≤ M * F n w) :
    Tendsto (fun n => ∫ w, G n w ∂ν) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨v, hv, he⟩ := ((inMeasure_of_mean_zero hi hn ht).comp hu).exists_seq_tendsto_ae
  refine ⟨v, ?_⟩
  have h : ∀ᵐ w ∂ν, Tendsto (fun j => G (u (v j)) w) atTop (𝓝 0) := by
    filter_upwards [hd, hac.ae_le he] with w hw hw'
    obtain ⟨M, hM⟩ := hw
    have h := hw'.const_mul M
    rw [mul_zero] at h
    exact squeeze_zero' (.of_forall fun j => (hb _ _).1)
      ((hu.comp hv.tendsto_atTop).eventually hM) h
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun j => hm (u (v j))) (integrable_const _)
    (fun j => .of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb _ _).1]
      exact (hb _ _).2) h


theorem mixture_integral_limit {ι : Type*} (ρ : ι → Measure W)
    {a b : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hs : Summable (fun j => a j * b j))
    (hi : ∀ᶠ n in atTop, Integrable (F n) (Measure.sum fun j => ENNReal.ofReal (a j) • ρ j))
    (ht : ∀ j, Tendsto (fun n => ∫ w, F n w ∂ρ j) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∀ j, |∫ w, F n w ∂ρ j| ≤ b j) :
    Tendsto (fun n => ∫ w, F n w ∂(Measure.sum fun j => ENNReal.ofReal (a j) • ρ j))
      atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n j => a j * ∫ w, F n w ∂ρ j) (g := fun _ => 0) hs
    (fun j => by simpa only [mul_zero] using (ht j).const_mul (a j))
    (by
      filter_upwards [hb] with n hn j
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha j)]
      exact mul_le_mul_of_nonneg_left (hn j) (ha j))
  rw [tsum_zero] at h
  refine h.congr' ?_
  filter_upwards [hi] with n hn
  rw [integral_sum_measure hn]
  exact tsum_congr fun j => by
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (ha j)]

end Rati.SLT.LawFamily
