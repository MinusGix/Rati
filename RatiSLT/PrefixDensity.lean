/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CoherentStream

/-! # Extending a density from finite observations

The lower limit of finite-record densities always gives a submeasure
of the competing law. A reciprocal lower bound in the opposite direction
then identifies the restriction to the part with positive finite limits.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory Filter Set
open scoped ENNReal Topology

variable {D : (n : ℕ) → ProbDist (Row n) ℝ} {n : ℕ} {P Q : Measure Stream}

variable {E : (n : ℕ) → ProbDist (Row n) ℝ}

def recordDensity (D E : (n : ℕ) → ProbDist (Row n) ℝ) (i : ℕ) (s : Stream) :=
  ENNReal.ofReal (ratioProcess D (fun n a => E n a) coord i s)

def prefixDensity (D E : (n : ℕ) → ProbDist (Row n) ℝ) (s : Stream) :=
  liminf (fun i => recordDensity D E i s) atTop

theorem measurable_recordDensity (D E : (n : ℕ) → ProbDist (Row n) ℝ) (i : ℕ) :
    Measurable (recordDensity D E i) :=
  (measurable_of_finite (fun a => ENNReal.ofReal (E i a / D i a))).comp
    (continuous_history i).measurable

theorem measurable_prefixDensity (D E : (n : ℕ) → ProbDist (Row n) ℝ) :
    Measurable (prefixDensity D E) :=
  Measurable.liminf (measurable_recordDensity D E)

variable [IsFiniteMeasure Q]

theorem HasRows.density_integral (hp : HasRows P D) (hq : HasRows Q E)
    (hd : ∀ i a, 0 < D i a) (A : Set (Row n)) :
    (∫⁻ s in history coord n ⁻¹' A, recordDensity D E n s ∂P) = Q (history coord n ⁻¹' A) := by
  have hi : Integrable (ratioProcess D (fun i a => E i a) coord n) P :=
    (hp n).integrable_comp_of_integrable (g := fun a => E n a / D n a) Integrable.of_finite
  have hn (s : Stream) : 0 ≤ ratioProcess D (fun i a => E i a) coord n s :=
    div_nonneg ((E n).nonneg _) (hd _ _).le
  unfold recordDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Eventually.of_forall hn), ratio_integral (hp n) (hd n),
    ← ofReal_measureReal (μ := Q)]
  congr 1
  change _ = Q.real (ProbDist.samplePrefix n ⁻¹' A)
  rw [hq.prefix, ProbDist.chance, ProbDist.expect]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A <;> simp [ha]

theorem HasRows.density_prefix_le (hp : HasRows P D) (hq : HasRows Q E)
    (hd : ∀ i a, 0 < D i a) (A : Set (Row n)) :
    P.withDensity (prefixDensity D E) (history coord n ⁻¹' A) ≤ Q (history coord n ⁻¹' A) := by
  rw [withDensity_apply _ ((continuous_history n).measurable (Set.toFinite A).measurableSet)]
  refine (lintegral_liminf_le (measurable_recordDensity D E)).trans_eq ?_
  refine (liminf_congr ?_).trans (liminf_const _)
  filter_upwards [eventually_ge_atTop n] with i hi
  exact hp.density_integral hq hd (initial hi ⁻¹' A)

theorem HasRows.withDensity_le (hp : HasRows P D) (hq : HasRows Q E)
    (hd : ∀ i a, 0 < D i a) : P.withDensity (prefixDensity D E) ≤ Q := by
  have : IsFiniteMeasure (P.withDensity (prefixDensity D E)) := by
    refine (isFiniteMeasure_iff _).mpr ?_
    simpa only [preimage_univ] using
      (hp.density_prefix_le hq hd (n := 0) univ).trans_lt (measure_lt_top _ _)
  refine Measure.le_iff.mpr fun A hA => ?_
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  refine ProbDist.stream_comparison continuous_id monotone_id ?_ hA
  intro i B _
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hp.density_prefix_le hq hd B)

omit [IsFiniteMeasure Q] in
theorem reciprocal_density {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {f g : α → ℝ≥0∞} {A : Set α} (hf : Measurable f) (hg : Measurable g)
    (hA : MeasurableSet A) (hu : μ.withDensity f ≤ ν) (hv : ν.withDensity g ≤ μ)
    (hs : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ A)
    (hi : ∀ᵐ x ∂ν, x ∈ A → g x * f x = 1) :
    μ.withDensity f = ν.restrict A := by
  apply le_antisymm
  · calc
      _ = (μ.withDensity f).restrict A :=
        (Measure.restrict_eq_self_of_ae_mem ((ae_withDensity_iff hf).mpr hs)).symm
      _ ≤ ν.restrict A := Measure.restrict_mono (Subset.refl A) hu
  calc
    ν.restrict A = ν.withDensity (A.indicator 1) := (withDensity_indicator_one hA).symm
    _ ≤ ν.withDensity (g * f) := by
      refine withDensity_mono ?_
      filter_upwards [hi] with x hx
      by_cases ha : x ∈ A <;> simp [ha, hx]
    _ = (ν.withDensity g).withDensity f := withDensity_mul _ hg hf
    _ ≤ μ.withDensity f := by
      refine Measure.le_iff.mpr fun s hm => ?_
      rw [withDensity_apply _ hm, withDensity_apply _ hm]
      exact lintegral_mono' (Measure.restrict_mono (Subset.refl s) hv) le_rfl

end Rati.SLT.BinaryEvidence
