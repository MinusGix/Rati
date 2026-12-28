/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalLoss

/-!
# A signed-reward recovery criterion at every true exponent

Give the independent uniform reward model arbitrary prior weights on
nonnegative exponents. At nonzero rewards through the critical speed
assume polynomial local mass. Above it even the true nonzero reward
cannot be recovered by this posterior. At zero the answer depends
only on whether the prior crosses the boundary.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory Filter Set BinaryEvidence
open scoped ENNReal Topology

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {x b : ℝ}

theorem error_at_zero {a : (n : ℕ) → Row n} (hx : |x| ≤ 1)
    (hd : Tendsto (fun n => fullDirect ν n (a n)) atTop (𝓝 0)) :
    Tendsto (fun n => directError x ν n (a n)) atTop (𝓝 (x ^ 2)) := by
  let S := Icc (-1 : ℝ) 1
  let μ := (volume.restrict S).prod ν
  let v := sequence (Prod.fst : ℝ × ℝ → ℝ) Prod.snd
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
    isCompact_Icc.measure_lt_top.ne
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hm : 0 < μ.real univ := by
    rw [measureReal_def, show μ = _ from rfl, ← univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := ν),
      mul_one, Measure.restrict_apply_univ]
    norm_num [S, Real.volume_Icc]
  have h₀ : ∀ᵐ z ∂volume.restrict S, |z| ≤ 1 :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hw => abs_le.mpr hw
  have hu : ∀ᵐ w ∂μ, |w.1| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae h₀
  have hi : Integrable (fun w => w.1 ^ 2) μ :=
    (show Integrable _ _ from square_integrable).comp_fst _
  refine report_tendsto (μ := μ) (A := a) (v := v) (g := fun w : ℝ × ℝ => (w.1 - x) ^ 2)
    (h := fun w => w.1 ^ 2) (d := 4) hm (sequence_measurable measurable_fst measurable_snd)
    (by fun_prop) (hu.mono fun w hw => signalLoss_le (f := Prod.fst) (w := w) hx hw)
    hi (Eventually.of_forall fun _ => sq_nonneg _) ?_ hd
  intro ε hε
  obtain ⟨r, hr, hl⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun z => (z-x)^2) 0 by fun_prop) ε hε
  refine ⟨r ^ 2, by positivity, Eventually.of_forall fun w h => ?_⟩
  have he := hl (x := w.1) (by
    rw [Real.dist_eq, sub_zero]
    nlinarith only [hr, h, sq_abs w.1])
  simpa only [Real.dist_eq, zero_sub, neg_sq] using he.le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → Bool} (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) x X)
  (ha : ∀ᵐ a ∂ν, 0 ≤ a) (hx : |x| ≤ 1)

include hs ha

theorem finite_error_positive (he : finiteEnergy x b) (ht : 0 < ν (Ioi (1 / 2))) :
    ∀ᵐ ω ∂P, ∃ c > (0 : ℝ),
      Tendsto (fun n => directError x ν n (history X n ω)) atTop (𝓝 c) := by
  have hi : IntegrableOn (fun z : ℝ => (z - x) ^ 2) (Icc (-1 : ℝ) 1) :=
    ((continuous_id'.sub continuous_const).pow 2).integrableOn_Icc
  have hw (r : ℝ) : ∀ᵐ z ∂volume.restrict (Icc (-1 : ℝ) 1), z ≠ r :=
    ae_restrict_of_ae (by simp [ae_iff])
  have hh := selection BinaryEvidence.fair_sample ha ht (f := id)
    isCompact_Icc.measure_lt_top.ne (by norm_num [Real.volume_Icc]) measurable_id
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hw => abs_le.mpr hw)
    (hw 0) hi (fun _ => sq_nonneg _) ((hw x).mono fun _ h => sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  exact (transfer_fair hs he hh).mono fun _ h => h.1

include hx

theorem direct_recovers_iff [IsProbabilityMeasure P] (hb : 0 ≤ b)
    (hp : x ≠ 0 → b ≤ 1 / 2 → PolynomialMass ν b) :
    ∀ᵐ ω ∂P, Tendsto (fun n => directError x ν n (history X n ω)) atTop (𝓝 0) ↔
      (x = 0 ∧ ν (Ioi (1 / 2)) = 0) ∨ (x ≠ 0 ∧ b ≤ 1 / 2) := by
  by_cases he : x = 0
  · subst x
    filter_upwards [finite_prior_boundary hs (Or.inl rfl) ha] with ω h
    simpa [directError, fullDirect] using h.1
  simp only [he, false_and, false_or, ne_eq, not_false_eq_true, true_and]
  rcases le_or_gt b (1 / 2) with ht | ht
  · filter_upwards [error_at_signal ha hs ⟨hb, ht⟩ hx he (hp he ht)] with ω h
    exact iff_of_true h.1 ht
  rcases eq_zero_or_pos (ν (Ioi (1 / 2))) with h₀ | h₀
  · filter_upwards [finite_prior_boundary hs (Or.inr ht) ha] with ω h
    have hh := error_at_zero (a := fun n => history X n ω) hx (h.1.mpr h₀)
    exact iff_of_false (fun h' => (sq_pos_of_ne_zero he).ne' (tendsto_nhds_unique hh h')) ht.not_ge
  filter_upwards [finite_error_positive hs ha (Or.inr ht) h₀] with ω h
  obtain ⟨c, hc, ht'⟩ := h
  exact iff_of_false (fun h' => hc.ne' (tendsto_nhds_unique ht' h')) ht.not_ge

end Rati.SLT.DiscountProbe.Ages.SpeedBand
