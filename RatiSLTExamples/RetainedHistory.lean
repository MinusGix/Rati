/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalRecovery
import RatiSLTExamples.WeakLimits
import RatiSLTExamples.ProductRecovery

/-!
# Almost sure reward recovery from a retained history

On one history of fair actions, both posterior means of x² tend to zero
exactly for non-square-summable probe schedules. Otherwise each has a
strictly positive limit depending on that same history.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Irrationality SingularLearningTheory MeasureTheory Filter ProbeRates
open scoped ENNReal Topology

theorem continuous_likelihood {ι : Type*} [Fintype ι] (d : ι → ℝ) (x : ι → Bool) :
    Continuous (likelihood d x) := by
  unfold likelihood
  apply continuous_finsetProd
  intro i _
  simp only [choice, boltzPolicy_apply, Fintype.sum_bool]
  let e (a : Bool) (v : ℝ) := Real.exp (1 * (sign a * (d i * v)))
  have he (a : Bool) : Continuous (e a) := by unfold e; fun_prop
  exact (he (x i)).div ((he true).add (he false)) fun v =>
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {d : ℕ → ℝ}

omit [IsProbabilityMeasure P] in
theorem fair_history (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (d : ℕ → ℝ) :
    IsProbeSample P (fun i => d (i + 1)) 0 Xs := by
  refine ⟨fun i => ?_, hiid.indep⟩
  rw [mul_zero]
  exact hiid.measurePreserving i

private theorem local_mass {f : W → ℝ} (hf : ∀ w ∈ box, |f w| ≤ |w 0|) :
    HasLocalMass volume box f 0 := by
  intro r hr
  let s := min 1 r
  have hs : 0 < s := lt_min zero_lt_one hr
  let T : Set W := Set.univ.pi fun _ => Set.Icc (-s) s
  have hsub : T ⊆ box := fun w hw i hi =>
    Set.Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _) (hw i hi)
  refine ⟨T, hsub, MeasurableSet.univ_pi fun _ => measurableSet_Icc, ?_, ?_⟩
  · change 0 < (Measure.pi fun _ : Fin 2 => volume) T
    unfold T
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [Real.volume_Icc]
    have hp := ENNReal.ofReal_pos.mpr (by linarith : 0 < s - -s)
    exact ENNReal.mul_pos hp.ne' hp.ne'
  · intro w hw
    rw [sub_zero]
    exact (hf w (hsub hw)).trans ((abs_le.mpr (hw 0 (Set.mem_univ _))).trans (min_le_right _ _))

private theorem signal_limit (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ i, |d (i + 1)| ≤ 1) (hB : Tendsto (fun n => strength (cumulative d n)) atTop atTop)
    (f : W → ℝ) (hf : Measurable f) (hb : ∀ w ∈ box, |f w| ≤ |w 0|) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      designCost volume box (fun w => f w ^ 2) f (cumulative d n) (fun i => Xs i ω))
      atTop (𝓝 0) := by
  have hb' (w : W) (hw : w ∈ box) := (hb w hw).trans (abs_coord_le hw 0)
  refine (fair_history hiid d).ae_signal_recovery box_measurable (by simp [box_volume])
    (by fun_prop) ?_ hf hb' (by simp) (local_mass hb) ?_ hd hB
  · intro w hw
    exact ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb' w hw) 2⟩
  · intro c hc
    refine ⟨Real.sqrt c, by positivity, fun w _ hw => ?_⟩
    rw [sub_zero] at hw
    simpa only [sq_abs, Real.sq_sqrt hc.le] using pow_le_pow_left₀ (abs_nonneg _) hw 2

theorem ae_cumulative_recovery (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ i, |d (i + 1)| ≤ 1) (hB : Tendsto (fun n => strength (cumulative d n)) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n => knownCost (cumulative d) Xs n ω) atTop (𝓝 0) ∧
      Tendsto (fun n => latentCost (cumulative d) Xs n ω) atTop (𝓝 0) := by
  have hx := signal_limit hiid hd hB (fun w => w 0) (by fun_prop) (fun _ _ => le_rfl)
  have hxy := signal_limit hiid hd hB (fun w => w 0 * w 1) (by fun_prop) (by
    intro w hw
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le hw 1))
  filter_upwards [hx, hxy] with ω hk hl
  refine ⟨hk, coordinate_cost_tendsto_zero
    (L := fun n => likelihood (cumulative d n) (fun i => Xs i ω))
    (fun _ => continuous_likelihood _ _) (fun _ _ => (likelihood_pos _ _ _).le) ?_⟩
  simp only [mul_pow] at hl
  exact hl

theorem ae_finite_history (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hs : Summable (fun i => d i ^ 2)) :
    ∀ᵐ ω ∂P, ∃ z : ℝ, Tendsto (fun n => cumulativeScore d 0 Xs n ω) atTop (𝓝 z) ∧
      let cost := fun f => historyCost volume box (fun w => w 0 ^ 2) f d 0 z
      let k := cost (fun w => w 0)
      let l := cost (fun w => w 0 * w 1)
      (0 < k ∧ Tendsto (fun n => knownCost (cumulative d) Xs n ω) atTop (𝓝 k)) ∧
      (0 < l ∧ Tendsto (fun n => latentCost (cumulative d) Xs n ω) atTop (𝓝 l)) := by
  have hμ : volume box ≠ ⊤ := by simp [box_volume]
  have hp : 0 < volume box := by simp [box_volume]
  filter_upwards [(fair_history hiid d).ae_history_limit (by simp) hs box_measurable hμ hp]
    with ω hω
  obtain ⟨z, hz, hu⟩ := hω
  refine ⟨z, hz, ?_⟩
  have h (f : W → ℝ) (hf : Measurable f) (hb : ∀ w ∈ box, |f w| ≤ 1) :
      let c := historyCost volume box (fun w => w 0 ^ 2) f d 0 z
      0 < c ∧ Tendsto (fun n =>
        designCost volume box (fun w => w 0 ^ 2) f (cumulative d n) (fun i => Xs i ω))
        atTop (𝓝 c) := by
    constructor
    · have hl := (historyCost_prior_comparison box_measurable hμ hp (by fun_prop)
        square_mem_unit hf hb (by simp : |(0:ℝ)| ≤ 1) hs z).2
      rw [square_prior_mean] at hl
      exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hl) (Real.exp_pos _).le
    · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [hu ε hε] with n hn
      rw [Real.dist_eq]
      exact hn f _ hf hb (by fun_prop) square_mem_unit
  exact ⟨h (fun w => w 0) (by fun_prop) (fun _ hw => abs_coord_le hw 0),
    h (fun w => w 0 * w 1) (by fun_prop) (fun _ hw => abs_prod_le hw)⟩

/-- Pointwise on a common event of probability one. -/
theorem cumulative_ae_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ i, |d (i + 1)| ≤ 1) :
    ∀ᵐ ω ∂P,
      (Tendsto (fun n => knownCost (cumulative d) Xs n ω) atTop (𝓝 0) ↔
        ¬ Summable (fun i => d i ^ 2)) ∧
      (Tendsto (fun n => latentCost (cumulative d) Xs n ω) atTop (𝓝 0) ↔
        ¬ Summable (fun i => d i ^ 2)) := by
  by_cases hs : Summable (fun i => d i ^ 2)
  · filter_upwards [ae_finite_history hiid hs] with ω hω
    obtain ⟨z, _, ⟨hk, hk'⟩, ⟨hl, hl'⟩⟩ := hω
    exact ⟨⟨fun h => (hk.ne (tendsto_nhds_unique h hk')).elim, fun h => (h hs).elim⟩,
      ⟨fun h => (hl.ne (tendsto_nhds_unique h hl')).elim, fun h => (h hs).elim⟩⟩
  · filter_upwards [ae_cumulative_recovery hiid hd ((cumulative_diverges_iff d).mpr hs)]
      with ω hω
    exact ⟨iff_of_true hω.1 hs, iff_of_true hω.2 hs⟩

theorem cumulative_decay_ae_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    {α : ℝ} (ha : 0 ≤ α) :
    ∀ᵐ ω ∂P,
      (Tendsto (fun n => knownCost (cumulative (decay α)) Xs n ω) atTop (𝓝 0) ↔
        α ≤ 1 / 2) ∧
      (Tendsto (fun n => latentCost (cumulative (decay α)) Xs n ω) atTop (𝓝 0) ↔
        α ≤ 1 / 2) := by
  have he := (cumulative_diverges_iff (decay α)).symm.trans (cumulative_decay_diverges_iff α)
  exact (cumulative_ae_iff hiid (d := decay α) (fun i => abs_decay_le_one ha (Nat.succ_pos i))).mono
    fun _ h => ⟨h.1.trans he, h.2.trans he⟩

end Rati.SLT.DiscountProbe
