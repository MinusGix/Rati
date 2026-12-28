/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeExperiment

/-! # Upper bound for the mean cost with a prior atom

Pay the exact prior mass on the near set. On its complement the
likelihood is small except on rare records, where the bounded decision
cost gives the required uniform estimate.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}

private theorem split_evidence {L : W → ℝ} {ε : ℝ}
    (hS : MeasurableSet S) (hν : ν S ≠ ⊤)
    (hA : MeasurableSet A) (ha : A ⊆ S) (hi : IntegrableOn L S ν)
    (hε : 0 ≤ ε) (hu : ∀ w ∈ S, w ∉ A → L w ≤ ε) :
    (∫ w in S, L w ∂ν) ≤ (∫ w in A, L w ∂ν) + ν.real S * ε := by
  have hj : IntegrableOn (A.indicator L) S ν := hi.indicator hA
  have hk : IntegrableOn (fun _ => ε) S ν := integrableOn_const hν
  have hb := setIntegral_mono_on hi (hj.add hk) hS (fun w hw => by
    simp only [Pi.add_apply]
    by_cases h : w ∈ A
    · rw [indicator_of_mem h]
      exact le_add_of_nonneg_right hε
    · rw [indicator_of_notMem h, zero_add]
      exact hu w hw h)
  simp only [Pi.add_apply, integral_add hj hk, integral_indicator hA,
    Measure.restrict_restrict hA, inter_eq_left.mpr ha, setIntegral_const, smul_eq_mul] at hb
  exact hb

theorem Experiment.upper_cost (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤)
    (hA : MeasurableSet A) (ha : A ⊆ S) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᵐ ω ∂P, cost μ ν S (F ω) ≤ B) (hp : 0 < p)
    {d : ℝ} (hu : ∀ w ∈ S, w ∉ A → d - t * (c * K w) ≤ -(p * d)) :
    (∫ ω, cost μ ν S (F ω) ∂P) ≤ ν.real A + (ν.real S + B * M) * Real.exp (-(p * d)) := by
  let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν.lt_top⟩
  have hν' := measure_ne_top_of_subset ha hν
  let : IsFiniteMeasure (ν.restrict A) := ⟨by simpa using hν'.lt_top⟩
  let ε := Real.exp (-(p * d))
  have hε : 0 < ε := Real.exp_pos _
  let Z := fun ω => ∫ w in A, F ω w ∂ν
  have hi : Integrable Z P := (h.total hA ha hν').integral_prod_left
  have hj := integrable_const (μ := P) (ν.real S * ε)
  have hk := h.moment.1.const_mul (B * ε)
  have hv : ∀ᵐ ω ∂P, cost μ ν S (F ω) ≤
      Z ω + ν.real S * ε + B * ε * Real.exp (p * D ω) := by
    filter_upwards [hb, h.upper, (h.total hS Subset.rfl hν).prod_right_ae] with ω hω ht hi'
    rcases le_total (D ω) d with hd | hd
    · have hn := setIntegral_nonneg (μ := μ) hS (h.nonneg ω)
      have hn' := setIntegral_nonneg (μ := ν) hS (h.nonneg ω)
      refine le_trans (div_le_self hn' (le_add_of_nonneg_right hn)) ?_
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      exact split_evidence hS hν hA ha hi' hε.le fun w hw ha' =>
        (ht w hw).trans (Real.exp_le_exp.mpr
          ((sub_le_sub hd le_rfl).trans (hu w hw ha')))
    · have hZ : 0 ≤ Z ω := setIntegral_nonneg hA fun w hw => h.nonneg ω w (ha hw)
      refine hω.trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
      rw [mul_assoc, show ε = Real.exp (-(p * d)) from rfl, ← Real.exp_add]
      exact le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr
        (by linarith only [mul_le_mul_of_nonneg_left hd hp.le]))
  have hij : Integrable (fun ω => Z ω + ν.real S * ε) P := hi.add hj
  have hr := integral_mono_ae (h.integrable_cost hS hμ hν) (hij.add hk) hv
  simp only [Pi.add_apply, integral_add hij hk, integral_add hi hj,
    integral_const_mul, integral_const, probReal_univ, one_smul] at hr
  have he : (∫ ω, Z ω ∂P) = ν.real A := h.mean_mass hA ha hν'
  rw [he] at hr
  change _ ≤ ν.real A + (ν.real S + B * M) * ε
  linarith only [hr, mul_le_mul_of_nonneg_left h.moment.2 (mul_nonneg hB hε.le)]

end Rati.SLT.Spike
