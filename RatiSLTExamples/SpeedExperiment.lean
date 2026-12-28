/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AsymptoticSimulation
import RatiSLT.ErasedExperiment
import RatiSLTExamples.SpeedSign

/-!
# The limiting experiment of a fresh batch with an unknown speed

For any absolutely continuous distribution on nonnegative exponents,
the record is asymptotically equivalent, on each finite menu of rewards,
to the sign erased to zero above the critical exponent. Both directions
use a single simulator for all the rewards.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open Rati.Learning MeasureTheory Filter Set LawFamily
open scoped Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {x α : ℝ}

def fair (n : ℕ) := BinaryRegression.law (0 : Fin n → ℝ)

theorem zero_law (n : ℕ) (α : ℝ) : (family n 0).law α = fair n := by
  change BinaryRegression.law (fun _ : Fin n => decay α n * 0) = _
  simp only [mul_zero]
  rfl

theorem fair_bound (ha : 0 ≤ α) (hx : |x| ≤ 1) (n : ℕ) :
    tvDist ((family n x).law α) (fair n) ^ 2 ≤ strength (batch (decay α) n) * x ^ 2 / 4 := by
  let d := batch (decay α) n
  rw [← zero_law n α]
  change tvDist (probeChannel d x) (probeChannel d 0) ^ 2 ≤ strength d * x ^ 2 / 4
  have hl := pinsker_ineq (probeChannel d x) (probeChannel d 0)
    (fun a _ => (likelihood_pos d a 0).ne')
  rw [probeChannel_kl] at hl
  have he := (divergence_bounds (batch_bounded ha n) hx (by norm_num : |(0 : ℝ)| ≤ 1)).2
  rw [zero_sub, neg_sq] at he
  change divergence d x 0 ≤ strength d * x ^ 2 / 2 at he
  linarith only [he, hl]

theorem fair_limit (ha : 1 / 2 < α) (hx : |x| ≤ 1) :
    Tendsto (fun n => tvDist ((family n x).law α) (fair n)) atTop (𝓝 0) := by
  have ht := (((batch_strength_vanishes ha).mul_const (x ^ 2)).div_const 4).sqrt
  rw [zero_mul, zero_div, Real.sqrt_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => tvDist_nonneg _ _) fun n => ?_
  simpa only [Real.sqrt_sq (tvDist_nonneg _ _)] using
    Real.sqrt_le_sqrt (fair_bound (by linarith : 0 ≤ α) hx n)

private theorem trans_tv {A : ℕ → Type*} [∀ n, Fintype (A n)]
    {p q r : ∀ n, ProbDist (A n) ℝ}
    (h : Tendsto (fun n => tvDist (p n) (q n)) atTop (𝓝 0))
    (g : Tendsto (fun n => tvDist (q n) (r n)) atTop (𝓝 0)) :
    Tendsto (fun n => tvDist (p n) (r n)) atTop (𝓝 0) := by
  have ht := h.add g
  rw [zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => tvDist_nonneg _ _) fun _ => tvDist_triangle _ _ _

def decode (n : ℕ) : Channel (Fin n → Bool) (Option Bool) ℝ := Channel.ofDet (readSign n)

theorem decode_weak (ha : 1 / 2 < α) (hx : |x| ≤ 1) :
    Tendsto (fun n => tvDist (((family n x).law α).bind (decode n).kernel)
      (ProbDist.dirac none)) atTop (𝓝 0) := by
  apply trans_tv (q := fun n => (fair n).bind (decode n).kernel)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (fair_limit ha hx) (fun _ => tvDist_nonneg _ _) fun n => tvDist_bind_le _ _ (decode n)
  · have ht := readSign_tv (α := 0) le_rfl (by norm_num) (by norm_num : |(0 : ℝ)| ≤ 1)
    simp_rw [zero_law, show label 0 = none by simp [label]] at ht
    exact ht

omit [IsProbabilityMeasure μ] in
private theorem off_boundary (hμ : μ ≪ volume) : ∀ᵐ α ∂μ, α ≠ 1 / 2 := by
  apply Eventually.filter_mono hμ.ae_le
  simp [ae_iff]

/-- Reveal sign below the critical exponent and report zero otherwise. -/
def summary (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :=
  report μ (Iio (1 / 2)) none (label x)

/-- Reading a label uses no knowledge of the speed distribution. -/
theorem decode_limit (hμ : μ ≪ volume) (ha : ∀ᵐ α ∂μ, 0 ≤ α) (hx : |x| ≤ 1) :
    Tendsto (fun n => tvDist ((record μ n x).bind (decode n).kernel) (summary μ x))
      atTop (𝓝 0) := by
  unfold record summary
  simp_rw [← average_postprocess, ← average_report μ measurableSet_Iio]
  apply average_tv_tendsto μ (G := fun _ => reportFamily measurableSet_Iio none (label x))
  filter_upwards [ha, off_boundary hμ] with α h h'
  unfold reportFamily
  rcases lt_or_gt_of_ne h' with hl | hg
  · rw [erase_of_mem _ _ _ (show α ∈ Iio (1 / 2) from hl)]
    exact readSign_tv h hl hx
  · rw [erase_of_notMem _ _ _ (show α ∉ Iio (1 / 2) from hg.not_gt)]
    exact decode_weak hg hx

/-- Simulate a full record using a fixed representative of each sign.
For nonzero labels the speed is drawn conditional on being subcritical. -/
def generate (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    Channel (Option Bool) (Fin n → Bool) ℝ :=
  ⟨fun s => (family n (reference s)).retained μ (Iio (1 / 2)) (fair n)⟩

theorem generate_none (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    generate μ n none = fair n := by
  change (family n 0).retained μ _ _ = _
  unfold retained
  split
  · rfl
  · rename_i h
    have := ProbabilityTheory.cond_isProbabilityMeasure h
    ext a
    rw [average_apply]
    simp only [zero_law, integral_const, probReal_univ, one_smul]

theorem generate_limit (hμ : μ ≪ volume) (x : ℝ) :
    Tendsto (fun n => tvDist ((summary μ x).bind (generate μ n).kernel) (record μ n x))
      atTop (𝓝 0) := by
  let y := reference (label x)
  have he (n : ℕ) : (summary μ x).bind (generate μ n).kernel =
      ((family n y).erase (measurableSet_Iio (a := 1 / 2)) (fair n)).average μ :=
    LawFamily.simulate _ μ _ _ none (label x) _ (generate_none μ n) rfl
  apply trans_tv (q := fun n => record μ n y)
  · simp_rw [he, record]
    apply average_tv_tendsto μ
    filter_upwards [off_boundary hμ] with α h
    rcases lt_or_gt_of_ne h with hl | hg
    · simp only [erase_of_mem _ _ _ (show α ∈ Iio (1 / 2) from hl), tvDist_self]
      exact tendsto_const_nhds
    · simp only [erase_of_notMem _ _ _ (show α ∉ Iio (1 / 2) from hg.not_gt),
        tvDist_symm (fair _)]
      exact fair_limit hg (reference_mem _)
  · simp_rw [tvDist_symm (record μ _ y)]
    exact reference_tv hμ x

variable {Θ : Type*} [Fintype Θ] [Nonempty Θ]

def experiment (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : Θ → ℝ) (n : ℕ) :
    Channel Θ (Fin n → Bool) ℝ := ⟨fun θ => record μ n (v θ)⟩

def limitExperiment (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : Θ → ℝ) :
    Channel Θ (Option Bool) ℝ := ⟨fun θ => summary μ (v θ)⟩

/-- The full record and the three-output experiment can simulate
one another with vanishing worst-case error on any finite reward menu. -/
theorem deficiencies (hμ : μ ≪ volume) (ha : ∀ᵐ α ∂μ, 0 ≤ α)
    {v : Θ → ℝ} (hv : ∀ θ, |v θ| ≤ 1) :
    Tendsto (fun n => (experiment μ v n).deficiency (limitExperiment μ v)) atTop (𝓝 0) ∧
    Tendsto (fun n => (limitExperiment μ v).deficiency (experiment μ v n)) atTop (𝓝 0) :=
  ⟨deficiency_of_simulation (experiment μ v) (fun _ => limitExperiment μ v) decode
      (fun θ => decode_limit hμ ha (hv θ)),
    deficiency_of_simulation (fun _ => limitExperiment μ v) (experiment μ v) (generate μ)
      (fun θ => generate_limit hμ (v θ))⟩

/-- Even varying the prior on the menu, the action set, and the payoff
with sample size does not distinguish the two experiments in the limit. -/
theorem bayes_gap (hμ : μ ≪ volume) (ha : ∀ᵐ α ∂μ, 0 ≤ α)
    {v : Θ → ℝ} (hv : ∀ θ, |v θ| ≤ 1)
    {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (π : ℕ → ProbDist Θ ℝ) {u : ∀ n, Θ → A n → ℝ} (hu : ∀ n, Channel.UnitPayoff (u n)) :
    Tendsto (fun n => (experiment μ v n).bayesValue (π n) (u n) -
      (limitExperiment μ v).bayesValue (π n) (u n)) atTop (𝓝 0) := by
  obtain ⟨h, g⟩ := deficiencies hμ ha hv
  exact bayes_gap_of_deficiencies (experiment μ v) (fun _ => limitExperiment μ v) h g π hu

end Rati.SLT.DiscountProbe.UnknownSpeed
