/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScalarObservation

/-!
# Extracting one affine observable from a changing sequence

Normalize each question at a pair the decision distinguishes. Every
fixed population now has bounded coordinates. Any simultaneous limit
is affine and its level sets refine the target. Pointwise consistency
suffices even when there are uncountably many populations.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ D : Type*} [TopologicalSpace Θ] [MetricSpace D]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {F : Θ → D}
    {P : Sequence Θ A} {R : Rule A D} {M : Mixtures Θ} {u : ℕ → Θ → ℝ} {x y z : Θ}

theorem ScalarObservation.subsequence (h : ScalarObservation M P u) {φ : ℕ → ℕ}
    (ht : Tendsto φ atTop atTop) :
    ScalarObservation M (A := fun i => A (φ i)) (fun i => P (φ i)) (u ∘ φ) :=
  ⟨fun i => h.affine (φ i), ht.eventually h.same, fun i => h.continuous (φ i)⟩

omit [TopologicalSpace Θ] in
theorem Consistent.subsequence (hc : Consistent P F R) {φ : ℕ → ℕ}
    (ht : Tendsto φ atTop atTop) :
    Consistent (A := fun i => A (φ i)) (fun i => P (φ i)) F (fun i => R (φ i)) :=
  fun z ε hε => (hc z ε hε).comp ht

theorem ScalarObservation.distinct (h : ScalarObservation M P u) (hc : Consistent P F R)
    (hne : F x ≠ F y) : ∀ᶠ i in atTop, u i x ≠ u i y := by
  filter_upwards [h.same, (hc.separates (dist_pos.mpr hne)).eventually_lt_const zero_lt_one]
    with i hi he
  intro e
  rw [hi x y e, tvDist_self, sub_zero] at he
  exact lt_irrefl _ he

theorem ScalarObservation.bounded (h : ScalarObservation M P u) (hc : Consistent P F R)
    (hf : Continuous F) (hne : F x ≠ F y)
    (hx : ∀ᶠ i in atTop, u i x = 1) (hy : ∀ᶠ i in atTop, u i y = 0) (z : Θ) :
    ∃ B : ℝ, ∀ᶠ i in atTop, |u i z| ≤ B := by
  by_contra! hu
  have ha (n : ℕ) : ∃ i : ℕ, n ≤ i ∧ u i x = 1 ∧ u i y = 0 ∧
      (n : ℝ) + 1 < |u i z| := by
    obtain ⟨i, hn, hi, ha, hb⟩ := ((hu ((n : ℝ) + 1)).and_eventually
      ((eventually_ge_atTop n).and (hx.and hy))).exists
    exact ⟨i, hi, ha, hb, hn⟩
  choose φ hφ hx' hy' hz using ha
  have ht := tendsto_atTop_mono hφ tendsto_id
  apply hne
  apply (h.subsequence ht).negligible (hc.subsequence ht) hf (z := z)
  · refine .of_forall fun n => ?_
    have hpos := lt_trans (by positivity : (0 : ℝ) < n + 1) (hz n)
    simp only [Function.comp_apply, hy']
    exact abs_pos.mp hpos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Function.comp_apply, hx', hy', sub_zero, Real.norm_eq_abs, abs_div, abs_one]
  refine squeeze_zero (fun n => by positivity) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact one_div_le_one_div_of_le (by positivity) (hz n).le

theorem ScalarObservation.limit_along (h : ScalarObservation M P u) (hc : Consistent P F R)
    (hf : Continuous F) {V : Filter ℕ} [V.NeBot] (hv : V ≤ atTop)
    {v : Θ → ℝ} (hu : ∀ a, Tendsto (fun i => u i a) V (𝓝 (v a)))
    (hn : ∃ a b, v a ≠ v b) (e : v x = v y) : F x = F y := by
  obtain ⟨a, b, hab⟩ := hn
  obtain ⟨z, hz⟩ : ∃ z, v z ≠ v y := by
    by_cases ha : v a = v y
    · exact ⟨b, fun he => hab (ha.trans he.symm)⟩
    exact ⟨a, ha⟩
  have h₁ := (hu z).sub (hu y)
  have h₂ := ((hu x).sub (hu y)).div h₁ (sub_ne_zero.mpr hz)
  rw [e, sub_self, zero_div] at h₂
  let r (i : ℕ) := (u i x - u i y) / (u i z - u i y)
  have hr : Tendsto r V (𝓝 0) := h₂
  have hn' := h₁.eventually (isOpen_ne.mem_nhds (sub_ne_zero.mpr hz))
  have ha (n : ℕ) : ∃ i, n ≤ i ∧ u i z ≠ u i y ∧ |r i| < 1 / ((n : ℝ) + 1) := by
    have he := hr.abs.eventually_lt_const
      (by rw [abs_zero]; positivity : |(0 : ℝ)| < 1 / ((n : ℝ) + 1))
    obtain ⟨i, hi, hne, hh⟩ := (((eventually_ge_atTop n).filter_mono hv).and (hn'.and he)).exists
    exact ⟨i, hi, sub_ne_zero.mp hne, hh⟩
  choose φ hφ hne hb using ha
  have ht := tendsto_atTop_mono hφ tendsto_id
  apply (h.subsequence ht).negligible (hc.subsequence ht) hf (z := z) (.of_forall hne)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun i => (hb i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem ScalarObservation.limit (h : ScalarObservation M P u) (hc : Consistent P F R)
    (hf : Continuous F) {v : Θ → ℝ} (hu : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (v x)))
    (hv : ∃ a b, v a ≠ v b) (e : v x = v y) : F x = F y :=
  h.limit_along hc hf le_rfl hu hv e

omit [TopologicalSpace Θ] in
/-- A single simultaneous limit exists without any countability
assumption on the index set. The bounds may depend on the index. -/
theorem bounded_coordinates (h : ∀ z, ∃ B : ℝ, ∀ᶠ i in atTop, |u i z| ≤ B) :
    ∃ v : Θ → ℝ, ∀ z, Tendsto (fun i => u i z) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (v z)) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  refine Classical.axiomOfChoice (β := fun _ : Θ => ℝ)
    (r := fun z a => Tendsto (fun i => u i z) U (𝓝 a)) fun z => ?_
  obtain ⟨b, hb⟩ := h z
  have ht : Icc (-b) b ∈ U.map (fun i => u i z) := by
    change {i | u i z ∈ Icc (-b) b} ∈ (U : Filter ℕ)
    exact Ultrafilter.of_le _ (hb.mono fun i hi => abs_le.mp hi)
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ ht
  rw [Ultrafilter.coe_map] at ha
  exact ⟨a, ha⟩

/-- Normalize at two parameters with distinct decisions. The limiting
direction gives a single affine observable sufficient to determine F. -/
theorem ScalarObservation.direction (h : ScalarObservation M P u) (hc : Consistent P F R)
    (hf : Continuous F) (hne : F x ≠ F y) :
    ∃ v : Θ → ℝ, M.Affine v ∧ v x = 1 ∧ v y = 0 ∧
      (∀ a b, v a = v b → F a = F b) ∧ ∀ z,
        Tendsto (fun i => (u i z - u i y) / (u i x - u i y))
          (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (v z)) := by
  let w (i : ℕ) (a : Θ) := (u i a - u i y) / (u i x - u i y)
  have hd := (h.distinct hc hne).mono fun _ hi => sub_ne_zero.mpr hi
  have hw : ScalarObservation M P w :=
    h.transform (fun i => u i x - u i y) (fun i => u i y) hd
  have hx : ∀ᶠ i in atTop, w i x = 1 := hd.mono fun _ hi => div_self hi
  have hy : ∀ᶠ i in atTop, w i y = 0 := .of_forall fun _ => by simp [w]
  obtain ⟨v, hv⟩ := bounded_coordinates (hw.bounded hc hf hne hx hy)
  have hvx : v x = 1 := tendsto_nhds_unique_of_eventuallyEq (hv x) tendsto_const_nhds
    (hx.filter_mono (Ultrafilter.of_le _))
  have hvy : v y = 0 := tendsto_nhds_unique_of_eventuallyEq (hv y) tendsto_const_nhds
    (hy.filter_mono (Ultrafilter.of_le _))
  refine ⟨v, fun a b t ht => ?_, hvx, hvy, fun a b =>
    hw.limit_along hc hf (Ultrafilter.of_le _) hv ⟨x, y, by rw [hvx, hvy]; norm_num⟩, hv⟩
  exact tendsto_nhds_unique_of_eventuallyEq (hv (M.mix a b t))
    (((hv a).const_mul (1 - t)).add ((hv b).const_mul t)) (.of_forall fun i => hw.affine i a b t ht)

end Rati.Learning.Experiments
