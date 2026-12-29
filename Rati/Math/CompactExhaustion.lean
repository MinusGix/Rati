/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Compact sets covering almost every point eventually -/

public section
namespace Rati.Math
open MeasureTheory Set Filter
open scoped ENNReal

/-- Approximate a finite measurable set from within by compact sets.
Membership eventually holds almost everywhere on the original set.
The sets need not be nested. -/
theorem compact_exhaustion {W : Type*} [TopologicalSpace W] [T2Space W] [MeasurableSpace W]
    [OpensMeasurableSpace W] (μ : Measure W) [μ.InnerRegularCompactLTTop]
    {s : Set W} (hs : MeasurableSet s) (hf : μ s ≠ ∞) :
    ∃ K : ℕ → Set W, (∀ n, K n ⊆ s ∧ IsCompact (K n)) ∧
      ∀ᵐ w ∂μ, w ∈ s → ∀ᶠ n in atTop, w ∈ K n := by
  choose K hK hk he using fun n : ℕ => hs.exists_isCompact_sdiff_lt hf
    (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by norm_num : (2 : ℝ≥0∞) ≠ ∞)))
  have hh : (∑' n, μ (s \ K n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n => (he n).le)
    rw [ENNReal.tsum_geometric_two]
    norm_num
  refine ⟨K, fun n => ⟨hK n, hk n⟩, ?_⟩
  filter_upwards [ae_eventually_notMem hh] with w hw h
  exact hw.mono fun n hn => by_contra fun hn' => hn ⟨h, hn'⟩

end Rati.Math
