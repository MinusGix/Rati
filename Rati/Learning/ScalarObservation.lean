/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MovingExperiments
import Rati.Learning.BaireLabels

/-!
# A single affine probability and moving alternatives

The observation law at each stage depends on the population only
through one real affine statistic, which can change with the stage.
Even pointwise consistency cannot distinguish a pair whose contrast
is negligible compared to a third population's contrast.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

/-- Mixing with weight t on the second argument. We allow a continuous
extension in t outside [0,1], for example by clipping the weight. -/
structure Mixtures (Θ : Type*) [TopologicalSpace Θ] where
  mix : Θ → Θ → ℝ → Θ
  left : ∀ x y, mix x y 0 = x
  right : ∀ x y, mix x y 1 = y
  continuous : Continuous fun p : Θ × Θ × ℝ => mix p.1 p.2.1 p.2.2

variable {Θ D : Type*} [TopologicalSpace Θ] [MetricSpace D]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {F : Θ → D}
    {P : Sequence Θ A} {R : Rule A D} {M : Mixtures Θ} {u : ℕ → Θ → ℝ} {x y z : Θ}

def Mixtures.Affine (M : Mixtures Θ) (v : Θ → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1, v (M.mix x y t) = (1 - t) * v x + t * v y

theorem Mixtures.line (M : Mixtures Θ) (x y : Θ) : Continuous (M.mix x y) :=
  M.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

/-- The entire law can depend on the statistic by an arbitrary rule.
Only continuity of the outcome probabilities in the parameter is needed. -/
structure ScalarObservation (M : Mixtures Θ) (P : Sequence Θ A) (u : ℕ → Θ → ℝ) : Prop where
  affine : ∀ i, M.Affine (u i)
  same : ∀ᶠ i in atTop, ∀ x y, u i x = u i y → P i x = P i y
  continuous : ∀ i a, Continuous fun x => P i x a

theorem ScalarObservation.negligible (h : ScalarObservation M P u) (hc : Consistent P F R)
    (hf : Continuous F) (hz : ∀ᶠ i in atTop, u i z ≠ u i y)
    (ht : Tendsto (fun i => (u i x - u i y) / (u i z - u i y)) atTop (𝓝 0)) :
    F x = F y := by
  let J := Ioo (0 : ℝ) 1
  have : BaireSpace J := isOpen_Ioo.baireSpace
  let f (a : Θ) (t : J) := M.mix a z t.val
  have cf (a : Θ) : Continuous (f a) := (M.line a z).comp continuous_subtype_val
  have eq : ∀ t, F (f x t) = F (f y t) := by
    refine hc.moving (hf.comp (cf x)) (hf.comp (cf y))
      (fun i a => (h.continuous i a).comp (cf y)) ?_
    intro t
    let b (i : ℕ) := t.val + (1 - t.val) * ((u i x - u i y) / (u i z - u i y))
    have hb : Tendsto b atTop (𝓝 t.val) := by
      simpa [b] using (ht.const_mul (1 - t.val)).const_add t.val
    have hj : ∀ᶠ i in atTop, b i ∈ J := hb.eventually (isOpen_Ioo.mem_nhds t.property)
    let a (i : ℕ) : J := if he : b i ∈ J then ⟨b i, he⟩ else t
    have ha : ∀ᶠ i in atTop, (a i).val = b i := hj.mono fun i hi => by simp [a, hi]
    refine ⟨a, tendsto_subtype_rng.mpr (hb.congr' (ha.mono fun _ e => e.symm)),
      Eventually.frequently ?_⟩
    filter_upwards [ha, hz, h.same] with i hi hi' hs
    apply hs
    unfold f
    rw [h.affine i _ _ _ (Ioo_subset_Icc_self t.property),
      h.affine i _ _ _ (Ioo_subset_Icc_self (a i).property), hi]
    have he := sub_ne_zero.mpr hi'
    unfold b
    field_simp
    ring
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ J := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds zero_lt_one)] with t ht hu using ⟨ht, hu⟩
  have he := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_nhdsWithin_of_tendsto_nhds ((hf.comp (M.line x z)).tendsto 0))
    (tendsto_nhdsWithin_of_tendsto_nhds ((hf.comp (M.line y z)).tendsto 0))
    (hm.mono fun t ht => eq ⟨t, ht⟩)
  simpa only [Function.comp_apply, M.left] using he

theorem ScalarObservation.transform (h : ScalarObservation M P u)
    (a b : ℕ → ℝ) (ha : ∀ᶠ i in atTop, a i ≠ 0) :
    ScalarObservation M P (fun i x => (u i x - b i) / a i) := by
  refine ⟨fun i x y t ht => ?_, ?_, h.continuous⟩
  · rw [h.affine i _ _ _ ht]; ring
  filter_upwards [ha, h.same] with i hi he x y e
  exact he x y (sub_left_inj.mp ((div_left_inj₀ hi).mp e))

end Rati.Learning.Experiments
