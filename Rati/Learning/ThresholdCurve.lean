/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CalibrationCurve

/-! # Recovering an unrestricted threshold from its decision probability

The limiting curve starts increasing at a lower endpoint c. Individual
curves may have jumps or positive mass below c. Uniformity and inversion
still work on the full real line.
-/

noncomputable section
namespace Rati.Learning
open Filter Set
open scoped Topology

variable {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {c x : ℝ}

structure ThresholdCurve (L : Filter ι) (F : ι → ℝ → ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop where
  mono : ∀ i, Monotone (F i)
  unit : ∀ i x, F i x ∈ Icc (0 : ℝ) 1
  low : ∀ x ≤ c, f x = 0
  pointwise : ∀ x ≥ c, Tendsto (fun i => F i x) L (𝓝 (f x))
  strict : StrictMonoOn f (Ici c)
  range : MapsTo f (Ici c) (Ico 0 1)
  onto : ∀ y ∈ Ioo (0 : ℝ) 1, ∃ x ≥ c, f x = y

namespace ThresholdCurve

variable (h : ThresholdCurve L F f c) {p : ι → ℝ}
include h

theorem shifted :
    CalibrationCurve L (fun i x => F i (c + x)) (fun x => f (c + x)) := by
  refine ⟨fun i _ _ _ _ hxy => h.mono i (add_le_add_right hxy _),
    fun i _ _ => h.unit i _, fun x hx => h.pointwise _ (le_add_of_nonneg_right hx),
    ?_, fun _ hx => h.range (mem_Ici.mpr (le_add_of_nonneg_right (mem_Ici.mp hx))), ?_⟩
  · exact fun _ hx _ hy hxy => h.strict (mem_Ici.mpr (le_add_of_nonneg_right (mem_Ici.mp hx)))
      (mem_Ici.mpr (le_add_of_nonneg_right (mem_Ici.mp hy))) (add_lt_add_right hxy _)
  intro y hy
  obtain ⟨x, hx, he⟩ := h.onto y hy
  exact ⟨x - c, sub_nonneg.mpr hx, by rwa [add_sub_cancel]⟩

theorem uniform : TendstoUniformly F f L := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have ht := h.pointwise c le_rfl
  rw [h.low c le_rfl] at ht
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.shifted.uniform ε hε,
    ht.eventually (gt_mem_nhds hε)] with i hi hc x
  rcases le_total x c with hx | hx
  · rw [h.low x hx, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (h.unit i x).1]
    exact (h.mono i hx).trans_lt hc
  simpa only [add_sub_cancel] using hi (x - c) (sub_nonneg.mpr hx)

private theorem clip (p : ι → ℝ) (x : ℝ) :
    Tendsto (fun i => F i (p i)) L (𝓝 x) ↔
      Tendsto (fun i => F i (c + max 0 (p i - c))) L (𝓝 x) := by
  have hz := h.pointwise c le_rfl
  rw [h.low _ le_rfl] at hz
  have he : Tendsto (fun i => F i (c + max 0 (p i - c)) - F i (p i)) L (𝓝 0) := by
    refine squeeze_zero (fun i => ?_) (fun i => ?_) hz
    · exact sub_nonneg.mpr (h.mono i ((add_sub_cancel c (p i)).symm.trans_le
        (add_le_add_right (le_max_right _ _) _)))
    rcases le_total (p i) c with hi | hi
    · rw [max_eq_left (sub_nonpos.mpr hi), add_zero]
      exact sub_le_self _ (h.unit i _).1
    rw [max_eq_right (sub_nonneg.mpr hi), add_sub_cancel, sub_self]
    exact (h.unit i _).1
  exact ⟨fun hl => by simpa only [sub_add_cancel, zero_add] using he.add hl,
    fun hl => by simpa only [sub_sub_cancel, sub_zero] using hl.sub he⟩

theorem finite_iff (hx : c < x) :
    Tendsto (fun i => F i (p i)) L (𝓝 (f x)) ↔ Tendsto p L (𝓝 x) := by
  have he := h.shifted.finite_iff (s := fun i => max 0 (p i - c))
    (Eventually.of_forall fun i => le_max_left _ _) (sub_nonneg.mpr hx.le)
  simp only [add_sub_cancel] at he
  rw [h.clip p, he]
  constructor
  · intro ht
    have ht' := ht.const_add c
    rw [add_sub_cancel] at ht'
    refine ht'.congr' ?_
    filter_upwards [ht.eventually (lt_mem_nhds (sub_pos.mpr hx))] with i hi
    have hp := (lt_max_iff.mp hi).resolve_left (lt_irrefl _)
    rw [max_eq_right hp.le, add_sub_cancel]
  intro ht
  simpa only [max_eq_right (sub_nonneg.mpr hx.le)] using
    (tendsto_const_nhds (x := (0 : ℝ))).max (ht.sub_const c)

theorem zero_iff :
    Tendsto (fun i => F i (p i)) L (𝓝 0) ↔ ∀ y > c, ∀ᶠ i in L, p i < y := by
  have he := h.shifted.finite_iff (s := fun i => max 0 (p i - c))
    (Eventually.of_forall fun i => le_max_left _ _) (x := 0) le_rfl
  rw [add_zero, h.low c le_rfl] at he
  rw [h.clip p, he]
  constructor
  · intro ht y hy
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hy))] with i hi
    exact (sub_lt_sub_iff_right c).mp ((le_max_right _ _).trans_lt hi)
  intro ht
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le (le_max_left _ _), fun b hb => ?_⟩
  filter_upwards [ht (b + c) (lt_add_of_pos_left _ hb)] with i hi
  exact max_lt hb (sub_lt_iff_lt_add.mpr hi)

theorem one_iff :
    Tendsto (fun i => F i (p i)) L (𝓝 1) ↔ Tendsto p L atTop := by
  rw [h.clip p, h.shifted.one_iff (s := fun i => max 0 (p i - c))
    (Eventually.of_forall fun _ => le_max_left _ _)]
  constructor
  · intro ht
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [ht.eventually (eventually_gt_atTop (max 0 (a - c)))] with i hi
    exact (sub_le_sub_iff_right c).mp (le_of_not_gt fun h' =>
      hi.not_ge (max_le_max le_rfl h'.le))
  intro ht
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (a + c))] with i hi
  exact (le_sub_iff_add_le.mpr hi).trans (le_max_right _ _)

end ThresholdCurve
end Rati.Learning
