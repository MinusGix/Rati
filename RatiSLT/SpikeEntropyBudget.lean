/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ForwardEntropyDeficit
import RatiSLT.ReverseEntropyBounds

/-! # Exact KL constraints on full spike and slab laws

When the reference prior charges both components, a finite
reverse ball excludes both pure priors. The forward ball
also permits the candidate to put all mass on one component.
All inequalities here concern measure KL in extended reals.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Rati.Learning MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {x : W} {σ : ProbabilityMeasure W} {p q : unitInterval}
open LawFamily
variable {r : ℝ}

theorem finite_components (hx : (σ : Measure W) {x} = 0)
    (hp : p.val ∈ Ioo (0 : ℝ) 1)
    (hf : InformationTheory.klDiv (spikeSlab x p σ : Measure W) (spikeSlab x q σ : Measure W)
      ≠ ∞) :
    q.val ∈ Ioo (0 : ℝ) 1 := by
  have h := (InformationTheory.klDiv_ne_top_iff.mp hf).1
  have hh (s : Set W) (hs : (spikeSlab x q σ : Measure W).real s = 0) :
      (spikeSlab x p σ : Measure W).real s = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
      (h ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hs))
  constructor
  · refine lt_of_le_of_ne q.property.1 fun he => hp.1.ne' ?_
    rw [← spikeSlab_mass hx p]
    exact hh _ ((spikeSlab_mass hx q).trans he.symm)
  refine lt_of_le_of_ne q.property.2 fun he => ?_
  have hs := hh {x}ᶜ (by rw [measureReal_compl (measurableSet_singleton _),
    probReal_univ, spikeSlab_mass hx, he, sub_self])
  rw [measureReal_compl (measurableSet_singleton _), probReal_univ, spikeSlab_mass hx] at hs
  exact (sub_pos.mpr hp.2).ne' hs

theorem forward_iff (hx : (σ : Measure W) {x} = 0) (hp : p.val ∈ Ioo (0 : ℝ) 1)
    (q : unitInterval) (hr : 0 ≤ r) :
    InformationTheory.klDiv (spikeSlab x q σ : Measure W) (spikeSlab x p σ : Measure W)
        ≤ ENNReal.ofReal r ↔ divergence q.val p.val ≤ r := by
  rw [ENNReal.le_ofReal_iff_toReal_le (spike_kl_finite hx q hp) hr, spike_kl hx q hp]
  rfl

theorem reverse_iff (hx : (σ : Measure W) {x} = 0) (hp : p.val ∈ Ioo (0 : ℝ) 1)
    (q : unitInterval) (hr : 0 ≤ r) :
    InformationTheory.klDiv (spikeSlab x p σ : Measure W) (spikeSlab x q σ : Measure W)
        ≤ ENNReal.ofReal r ↔ q.val ∈ Ioo (0 : ℝ) 1 ∧ divergence p.val q.val ≤ r := by
  constructor
  · intro h
    have hq := finite_components hx hp (ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top))
    exact ⟨hq, (forward_iff hx hq p hr).mp h⟩
  rintro ⟨hq, h⟩
  exact (forward_iff hx hq p hr).mpr h

end Rati.SLT.BinaryEntropy
