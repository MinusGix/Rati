/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Learning.SmallReports
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Shrinking tolerances for consistent estimators -/

@[expose] public section
noncomputable section
namespace Rati.Learning.SmallReports

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → S} {Y : Ω → T} {ρ : Measure T}

/-- The radius is deterministic and nonincreasing. Its schedule may
depend on the underlying law. No rate of convergence is required. -/
theorem exists_radius {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : TendstoInMeasure P f atTop g) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Antitone r ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n => P {ω | |g ω - f n ω| ≤ r n}) atTop (𝓝 1) := by
  classical
  let d (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hd (k : ℕ) : 0 < d k := by unfold d; positivity
  let good (n k : ℕ) := ∀ m ≥ n, P {ω | d k ≤ dist (f m ω) (g ω)} ≤ ENNReal.ofReal (d k)
  have hg' (k : ℕ) : ∀ᶠ n in atTop, good n k := by
    have ht := ENNReal.tendsto_nhds_zero.mp
      (tendstoInMeasure_iff_dist.mp h (d k) (hd k)) _ (ENNReal.ofReal_pos.mpr (hd k))
    obtain ⟨N, hN⟩ := eventually_atTop.1 ht
    exact (eventually_ge_atTop N).mono fun n hn m hm => hN m (hn.trans hm)
  let j (n : ℕ) := Nat.findGreatest (good n) n
  have hj : Monotone j := fun _ _ hnm =>
    Nat.findGreatest_mono (fun _ hk _ hm => hk _ (hnm.trans hm)) hnm
  have ht : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hg' k, eventually_ge_atTop k] with n hn hkn
    exact Nat.le_findGreatest hkn hn
  have hr : Tendsto (fun n => d (j n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  refine ⟨fun n => d (j n), fun _ => hd _, ?_, hr, ?_⟩
  · intro n m hnm
    exact one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast hj hnm) _)
  · let A (n : ℕ) := {ω | |g ω - f n ω| ≤ d (j n)}
    have hm (n : ℕ) : MeasurableSet (A n) := measurableSet_le
      (continuous_abs.measurable.comp (hg.sub (hf n))) measurable_const
    apply (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top
      (f := fun n => P (A n)) (fun _ => prob_le_one)).mp
    have hz : Tendsto (fun n => ENNReal.ofReal (d (j n))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hr
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [hg' 0, ENNReal.tendsto_nhds_zero.mp hz ε hε] with n hn he
    have hs : good n (j n) := Nat.findGreatest_spec (Nat.zero_le n) hn
    rw [← measure_univ (μ := P), ← measure_compl (hm n) (measure_ne_top _ _)]
    refine (measure_mono ?_).trans ((hs n le_rfl).trans he)
    intro ω hω
    change d (j n) ≤ dist (f n ω) (g ω)
    rw [dist_comm, Real.dist_eq]
    exact (lt_of_not_ge hω).le


theorem converges_of_coverage {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : Tendsto (fun n => P {ω | |g ω - f n ω| ≤ r n}) atTop (𝓝 1)) :
    TendstoInMeasure P f atTop g := by
  let A (n : ℕ) := {ω | |g ω - f n ω| ≤ r n}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le (continuous_abs.measurable.comp (hg.sub (hf n))) measurable_const
  have ht := (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top
    (f := fun n => P (A n)) (fun _ => prob_le_one)).mpr h
  refine tendstoInMeasure_iff_dist.mpr fun ε hε =>
    ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht δ hδ, hr.eventually (gt_mem_nhds hε)]
    with n hn hn'
  rw [← measure_univ (μ := P), ← measure_compl (hm n) (measure_ne_top _ _)] at hn
  refine (measure_mono ?_).trans hn
  intro ω hω hc
  change ε ≤ dist (f n ω) (g ω) at hω
  rw [dist_comm, Real.dist_eq] at hω
  exact hn'.not_ge (hω.trans hc)

end Rati.Learning.SmallReports
