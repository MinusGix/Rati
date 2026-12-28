/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeExperiment

/-! # Retaining alternative mass on ordinary records

If the null probability of the discarded set is at most 1/(4V) and
the likelihood ratio has second moment at most V, at least half of its
expectation is retained. The same set of records works simultaneously
throughout a small sublevel set.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}

theorem retained {f : Ω → ℝ} {V : ℝ} {G : Set Ω}
    (hi : Integrable f P) (he : (∫ ω, f ω ∂P) = 1)
    (hj : Integrable (fun ω => f ω ^ 2) P) (hV : 0 < V) (hv : (∫ ω, f ω ^ 2 ∂P) ≤ V)
    (hg : MeasurableSet G) (hg' : 4 * V * P.real Gᶜ ≤ 1) :
    1 / 2 ≤ ∫ ω in G, f ω ∂P := by
  have hconst : Integrable (fun _ : Ω => V) (P.restrict Gᶜ) := integrable_const _
  have hu := integral_mono (hi.restrict (s := Gᶜ))
    ((hj.restrict.div_const (4 * V)).add hconst) (fun ω => by
      simp only [Pi.add_apply]
      rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (f ω - 2 * V)])
  simp only [Pi.add_apply, integral_add (hj.restrict.div_const _) hconst, integral_div,
    setIntegral_const, smul_eq_mul] at hu
  have hb : (∫ ω in Gᶜ, f ω ^ 2 ∂P) / (4 * V) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    exact (setIntegral_le_integral hj (ae_of_all _ fun _ => sq_nonneg _)).trans
      (hv.trans_eq (by ring))
  linarith only [hu, hb, hg', integral_add_compl hg hi, he]

theorem Experiment.local_mass (h : Experiment P S K t c C p M F D)
    (hA : MeasurableSet A) (ha : A ⊆ S) (hν : ν A ≠ ⊤) {G : Set Ω} (hg : MeasurableSet G)
    (hb : ∀ w ∈ A, 4 * Real.exp (C * (t * K w)) * P.real Gᶜ ≤ 1) :
    ν.real A / 2 ≤ ∫ ω in G, ∫ w in A, F ω w ∂ν ∂P := by
  let : IsFiniteMeasure (ν.restrict A) := ⟨by simpa using hν.lt_top⟩
  have hi := h.product (B := G) hA ha hν
  rw [integral_integral_swap hi]
  have hu := setIntegral_mono_on (μ := ν) (s := A) (integrableOn_const (C := (1:ℝ) / 2) hν)
    hi.integral_prod_right hA (fun w hw => retained (h.mean w (ha hw)).1 (h.mean w (ha hw)).2
      (h.second w (ha hw)).1 (Real.exp_pos _) (h.second w (ha hw)).2 hg (hb w hw))
  rw [setIntegral_const, smul_eq_mul] at hu
  exact le_trans (le_of_eq (by ring)) hu

/-- On G the denominator is at most two. A pointwise second moment
test on A suffices for a lower bound using the full prior mass of A. -/
theorem Experiment.lower (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤)
    (hA : MeasurableSet A) (ha : A ⊆ S) {G : Set Ω} (hg : MeasurableSet G)
    (hu : ∀ ω ∈ G, (∫ w in S, F ω w ∂μ) ≤ 1)
    (hb : ∀ w ∈ A, 4 * Real.exp (C * (t * K w)) * P.real Gᶜ ≤ 1) :
    ν.real A / 4 ≤ ∫ ω, cost μ ν S (F ω) ∂P := by
  let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν.lt_top⟩
  have hν' := measure_ne_top_of_subset ha hν
  let : IsFiniteMeasure (ν.restrict A) := ⟨by simpa using hν'.lt_top⟩
  have hi := h.integrable_cost hS hμ hν
  have hp (ω : Ω) : 0 ≤ cost μ ν S (F ω) :=
    div_nonneg (setIntegral_nonneg hS (h.nonneg ω))
      (add_nonneg zero_le_one (setIntegral_nonneg hS (h.nonneg ω)))
  refine le_trans ?_ (setIntegral_le_integral (s := G) hi (ae_of_all _ hp))
  have he := h.local_mass hA ha hν' hg hb
  have hl : (∫ ω in G, ∫ w in A, F ω w ∂ν ∂P) ≤ 2 * ∫ ω in G, cost μ ν S (F ω) ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_ae (h.product hA ha hν').integral_prod_left (hi.restrict.const_mul _) ?_
    filter_upwards [ae_restrict_mem hg, ae_restrict_of_ae (h.total hS Subset.rfl hν).prod_right_ae]
      with ω hω hj
    have hl := setIntegral_mono_set (s := A) (t := S) (f := F ω) (μ := ν) hj
      ((ae_restrict_mem hS).mono (h.nonneg ω)) (ae_of_all _ fun _ => @ha _)
    have hd := setIntegral_nonneg (μ := μ) hS (h.nonneg ω)
    have hn := setIntegral_nonneg (μ := ν) hS (h.nonneg ω)
    refine hl.trans ?_
    change _ ≤ 2 * cost μ ν S (F ω)
    rw [cost, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [hu ω hω]
  linarith only [he, hl]

end Rati.SLT.Spike
