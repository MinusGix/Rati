/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Diffuse measures, continuous paths, and independent pairs -/

public section
namespace Rati.Math
open MeasureTheory Set

theorem unitInterval_full_support : (volume : Measure unitInterval).IsOpenPosMeasure := by
  refine ⟨fun s hs hn => ?_⟩
  obtain ⟨x, y, hxy, hi⟩ := hs.exists_Ioo_subset hn
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hi))
  rw [unitInterval.volume_Ioo, ENNReal.ofReal_pos]
  exact sub_pos.mpr hxy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {μ : Measure X} {f : X → Y}

theorem diffuse_map [NullSingletonClass μ] (hf : Measurable f) (hi : Function.Injective f) :
    NullSingletonClass (μ.map f) := by
  refine ⟨fun y => ?_⟩
  rw [Measure.map_apply hf (measurableSet_singleton y)]
  exact ((subsingleton_singleton (a := y)).preimage hi).measure_zero μ

theorem diffuse_of_map (hf : Measurable f) (hd : NullSingletonClass (μ.map f)) :
    NullSingletonClass μ := by
  refine ⟨fun x => ?_⟩
  have h := measure_singleton (μ := μ.map f) (f x)
  rw [Measure.map_apply hf (measurableSet_singleton _)] at h
  exact measure_mono_null (singleton_subset_iff.mpr (show f x = f x from rfl)) h

/-- Independent draws have different feature values almost surely. -/
theorem diffuse_pairs [SFinite μ] [MeasurableEq Y] (hf : Measurable f)
    (hd : NullSingletonClass (μ.map f)) :
    ∀ᵐ z ∂μ.prod μ, f z.1 ≠ f z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : X × X => f z.1 ≠ f z.2)
    (measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp measurable_snd)).compl).mpr
  refine .of_forall fun x => ?_
  have h := measure_singleton (μ := μ.map f) (f x)
  rw [Measure.map_apply hf (measurableSet_singleton _)] at h
  apply ae_iff.mpr
  exact measure_mono_null (fun y hy => (not_not.mp (show ¬ f x ≠ f y from hy)).symm) h

end Rati.Math
