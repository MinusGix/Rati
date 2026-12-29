/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountTracking
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Ordinary empirical laws on compact sets

The law of a prefix is the distribution of a report selected at a
uniform index. Here are compactness, continuous mapping and vanishing
error lemmas, and a convergence test using real half-lines.
-/

noncomputable section
namespace Rati.Learning.Tube
open ProbabilityTheory MeasureTheory Filter Set Occupation
open scoped ENNReal NNReal Topology

variable {E G : Type*} [MetricSpace E] [MetricSpace G]
  [MeasurableSpace E] [MeasurableSpace G] [BorelSpace E] [BorelSpace G]
  {K : Set E} {X Y : ℕ → E} {φ : ℕ → ℕ} {ν : ProbabilityMeasure E}

def carried (K : Set E) (ν : ProbabilityMeasure E) :=
  ∀ᵐ x ∂(ν : Measure E), x ∈ K

theorem compact_carried (hk : IsCompact K) :
    IsCompact {ν : ProbabilityMeasure E | carried K ν} := by
  have hh := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => (0 : ℝ≥0)) (K := fun _ => K) tendsto_const_nhds (fun _ => hk)
    (Or.inr monotone_const)
  have he : {ν : ProbabilityMeasure E | carried K ν} =
      {ν : ProbabilityMeasure E | ∀ _ : ℕ, ν Kᶜ ≤ 0} := by
    ext ν
    simp only [mem_ofPred_eq, carried, ae_iff, le_zero_iff,
      ProbabilityMeasure.null_iff_toMeasure_null, forall_const]
    rfl
  rwa [he]

theorem countLaw_carried (hx : ∀ i, X i ∈ K) (n : ℕ) : carried K (countLaw X n) := by
  change ∀ᵐ x ∂(sample count n).map X, x ∈ K
  filter_upwards [ae_map_mem_range (μ := sample count n) (countable_range X).measurableSet
    Measurable.of_discrete.aemeasurable] with x h
  obtain ⟨i, rfl⟩ := h
  exact hx i

theorem countLaw_map {f : E → G} (hf : Continuous f) (n : ℕ) :
    (countLaw X n).map f = countLaw (f ∘ X) n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map hf.measurable Measurable.of_discrete

theorem limit_map (hl : Tendsto (countLaw X ∘ φ) atTop (𝓝 ν))
    {f : E → G} (hf : Continuous f) :
    Tendsto (countLaw (f ∘ X) ∘ φ) atTop (𝓝 (ν.map f)) :=
  (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl hf).congr
    (fun _ => countLaw_map hf _)

theorem limit_transfer (ht : Tendsto φ atTop atTop) (hl : Tendsto (countLaw X ∘ φ) atTop (𝓝 ν))
    (hd : Tendsto (fun i => dist (Y i) (X i)) atTop (𝓝 0)) :
    Tendsto (countLaw Y ∘ φ) atTop (𝓝 ν) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro g hb ⟨L, hL⟩
  have he := tendsto_iff_forall_lipschitz_integral_tendsto.mp hl g hb ⟨L, hL⟩
  have hh : Tendsto (fun i => g (Y i) - g (X i)) atTop (𝓝 0) := by
    have hu := hd.const_mul (L : ℝ)
    rw [mul_zero] at hu
    refine squeeze_zero_norm (fun i => ?_) hu
    rw [← dist_eq_norm]
    exact hL.dist_le_mul _ _
  have hu := ((count_weights.mean_zero hh).comp ht).add he
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [ht.eventually count_weights.positive] with n hn
  change mean count _ (φ n) + (∫ x, g x ∂(sample count (φ n)).map X) =
    ∫ x, g x ∂(sample count (φ n)).map Y
  rw [integral_map Measurable.of_discrete.aemeasurable hL.continuous.aestronglyMeasurable,
    integral_map Measurable.of_discrete.aemeasurable hL.continuous.aestronglyMeasurable,
    sample_integral count_weights hn, sample_integral count_weights hn, mean_sub, sub_add_cancel]

variable {μ : ℕ → ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure ℝ} {s : Set ℝ}

/-- A dense set of strict thresholds suffices, including for atomic limits. -/
theorem limit_of_dense (hs : Dense s)
    (h : ∀ x ∈ s, Tendsto (fun n => (μ n : Measure ℝ).real (Iio x))
      atTop (𝓝 ((ρ : Measure ℝ).real (Iio x)))) :
    Tendsto μ atTop (𝓝 ρ) := by
  apply (isPiSystem_Ico_mem s s).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨_, _, _, _, _, rfl⟩
    exact measurableSet_Ico
  · intro u hu x hx
    obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds hx)
    obtain ⟨a, ha, hax⟩ := hs.exists_between hl
    obtain ⟨b, hb, hxb⟩ := hs.exists_between hr
    refine ⟨Ico a b, ⟨a, ha, b, hb, hax.2.trans hxb.1, rfl⟩, Ico_mem_nhds hax.2 hxb.1, ?_⟩
    exact fun _ hy => hsub ⟨hax.1.trans_le hy.1, hy.2.trans hxb.2⟩
  rintro _ ⟨a, ha, b, hb, hab, rfl⟩
  rw [← NNReal.tendsto_coe]
  have he (ν : ProbabilityMeasure ℝ) : (ν (Ico a b) : ℝ) =
      (ν : Measure ℝ).real (Iio b) - (ν : Measure ℝ).real (Iio a) := by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, ← Iio_sdiff_Iio,
      measureReal_sdiff (μ := (ν : Measure ℝ)) (show Iio a ⊆ Iio b from fun _ h => h.trans hab)
        measurableSet_Iio]
  simp only [he]
  exact (h b hb).sub (h a ha)

theorem limit_of_fractions {q : ℕ → ℝ} (ht : Tendsto φ atTop atTop)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (hρ : carried (Icc (0 : ℝ) 1) ρ)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fraction count (fun i => q i < x) ∘ φ)
      atTop (𝓝 ((ρ : Measure ℝ).real (Iio x)))) :
    Tendsto (countLaw q ∘ φ) atTop (𝓝 ρ) := by
  have hd : Dense ({(0 : ℝ)}ᶜ ∩ {1}ᶜ) :=
    (dense_compl_singleton _).inter_of_isOpen_right (dense_compl_singleton _) isOpen_compl_singleton
  apply limit_of_dense hd
  intro x hx
  have hm (ν : ProbabilityMeasure ℝ) (hν : carried (Icc (0 : ℝ) 1) ν) (h : x < 0 ∨ 1 < x) :
      (ν : Measure ℝ).real (Iio x) = (ρ : Measure ℝ).real (Iio x) := by
    rcases h with h | h
    · have he (m : ProbabilityMeasure ℝ) (hm : carried (Icc (0 : ℝ) 1) m) :
          Iio x =ᵐ[(m : Measure ℝ)] (∅ : Set ℝ) := by
        filter_upwards [hm] with y hy
        exact iff_of_false (not_lt.mpr (h.le.trans hy.1)) (notMem_empty y)
      rw [measureReal_congr (he ν hν), measureReal_congr (he ρ hρ), measureReal_empty,
        measureReal_empty]
    have he (m : ProbabilityMeasure ℝ) (hm : carried (Icc (0 : ℝ) 1) m) :
        Iio x =ᵐ[(m : Measure ℝ)] univ := by
      filter_upwards [hm] with y hy
      exact iff_of_true (hy.2.trans_lt h) (mem_univ y)
    rw [measureReal_congr (he ν hν), measureReal_congr (he ρ hρ), probReal_univ, probReal_univ]
  by_cases hi : x ∈ Ioo (0 : ℝ) 1
  · refine (h x hi).congr' ?_
    filter_upwards [ht.eventually count_weights.positive] with n hn
    change _ = ((sample count (φ n)).map q).real (Iio x)
    rw [measureReal_def, Measure.map_apply Measurable.of_discrete measurableSet_Iio,
      ← measureReal_def]
    exact (sample_fraction count_weights hn _).symm
  have hl : x < 0 ∨ 1 < x := by
    change x ≠ 0 ∧ x ≠ 1 at hx
    exact or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun h' =>
      hi ⟨lt_of_le_of_ne (not_lt.mp h) hx.1.symm, lt_of_le_of_ne h' hx.2⟩
  exact tendsto_const_nhds.congr fun _ => (hm _ (countLaw_carried hq _) hl).symm

end Rati.Learning.Tube
