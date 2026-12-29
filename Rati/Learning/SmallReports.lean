/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Uniform limits on small set-valued reports

A report is any measurable set of observation-target pairs. Its
section at the observed value is the set of guesses. If the joint
law has a density relative to the product of the observation law
and a reference measure, vanishing expected reference size forces
vanishing success probability, uniformly over all such reports.
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.SmallReports

open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → S} {Y : Ω → T} {ρ : Measure T}

/-- Uniform absolute continuity on measurable sets. -/
theorem small_sets {μ ν : Measure Ω} [IsFiniteMeasure μ] (h : μ ≪ ν)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ A : Set Ω, MeasurableSet A → ν A ≤ δ → μ A < ε := by
  by_contra! hn
  choose A hm hν hμ using fun n : ℕ => hn ((2 : ℝ≥0∞)⁻¹ ^ n)
    (pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))))
  have hf : ∑' n, ν (A n) ≠ ∞ :=
    ((tsum_le_tsum (g := fun n : ℕ => (2 : ℝ≥0∞)⁻¹ ^ n) hν).trans_lt
      (by rw [ENNReal.tsum_geometric_two]; norm_num)).ne
  have hz := h (measure_limsup_atTop_eq_zero hf)
  let B (n : ℕ) := ⋃ i ≥ n, A i
  have hb : ∀ n, MeasurableSet (B n) :=
    fun _ => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hm i
  have hd : Antitone B := fun i j hij => iUnion₂_mono' fun k hk => ⟨k, hij.trans hk, le_rfl⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hb n).nullMeasurableSet) hd
    ⟨0, measure_ne_top _ _⟩
  have hl : ε ≤ μ (⋂ n, B n) :=
    ge_of_tendsto' ht fun n => (hμ n).trans
      (measure_mono (fun _ ha => mem_iUnion₂.mpr ⟨n, le_rfl, ha⟩))
  rw [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter] at hz
  simp_rw [iSup_eq_iUnion] at hz
  exact hε.not_ge (hl.trans_eq hz)

theorem vanishing_sets {μ ν : Measure Ω} [IsFiniteMeasure μ] (h : μ ≪ ν)
    {A : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (A n))
    (ht : Tendsto (fun n => ν (A n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ (A n)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hh⟩ := small_sets h hε
  exact (ENNReal.tendsto_nhds_zero.mp ht δ hδ).mono fun n hn => (hh _ (hm n) hn).le

/-- The guarantee is uniform in the entire rule, including how the
sizes and locations of the reported sets depend on the observations. -/
theorem coverage [SFinite ρ] (hx : Measurable X) (hy : Measurable Y)
    (hd : P.map (fun ω => (X ω, Y ω)) ≪ (P.map X).prod ρ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ A : Set (S × T), MeasurableSet A →
      (∫⁻ s, ρ (Prod.mk s ⁻¹' A) ∂P.map X) ≤ δ → P {ω | (X ω, Y ω) ∈ A} < ε := by
  obtain ⟨δ, hδ, h⟩ := small_sets hd hε
  refine ⟨δ, hδ, fun A hm ha => ?_⟩
  have he := h A hm (by rwa [Measure.prod_apply hm])
  rwa [Measure.map_apply (hx.prodMk hy) hm] at he

theorem vanishing_coverage [SFinite ρ] (hx : Measurable X) (hy : Measurable Y)
    (hd : P.map (fun ω => (X ω, Y ω)) ≪ (P.map X).prod ρ)
    {A : ℕ → Set (S × T)} (hm : ∀ n, MeasurableSet (A n))
    (ht : Tendsto (fun n => ∫⁻ s, ρ (Prod.mk s ⁻¹' A n) ∂P.map X) atTop (𝓝 0)) :
    Tendsto (fun n => P {ω | (X ω, Y ω) ∈ A n}) atTop (𝓝 0) := by
  simp_rw [← Measure.prod_apply (hm _)] at ht
  have h := vanishing_sets hd hm ht
  simp_rw [Measure.map_apply (hx.prodMk hy) (hm _)] at h
  exact h


variable {g : Ω → ℝ}

def interval (f : S → ℝ) (r : ℝ) : Set (S × ℝ) := {p | |p.2 - f p.1| ≤ r}

theorem interval_measurable {f : S → ℝ} (hf : Measurable f) (r : ℝ) :
    MeasurableSet (interval f r) :=
  measurableSet_le (continuous_abs.measurable.comp
    (measurable_snd.sub (hf.comp measurable_fst))) measurable_const

theorem interval_width (hx : Measurable X) (f : S → ℝ) (r : ℝ) :
    (∫⁻ s, volume (Prod.mk s ⁻¹' interval f r) ∂P.map X) = ENNReal.ofReal (2 * r) := by
  have he (s : S) : Prod.mk s ⁻¹' interval f r = Icc (f s - r) (f s + r) := by
    ext t
    change |t - f s| ≤ r ↔ _
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp_rw [he, Real.volume_Icc, show ∀ s, f s + r - (f s - r) = 2 * r by intro s; ring]
  rw [lintegral_const, Measure.map_apply hx MeasurableSet.univ, preimage_univ,
    measure_univ, mul_one]

theorem vanishing_radius (hx : Measurable X) (hg : Measurable g)
    (hd : P.map (fun ω => (X ω, g ω)) ≪ (P.map X).prod volume)
    {f : ℕ → S → ℝ} (hf : ∀ n, Measurable (f n))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => P {ω | |g ω - f n (X ω)| ≤ r n}) atTop (𝓝 0) := by
  refine vanishing_coverage hx hg hd (A := fun n => interval (f n) (r n))
    (fun n => interval_measurable (hf n) _) ?_
  simp_rw [interval_width hx]
  simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hr.const_mul 2)

end Rati.Learning.SmallReports
