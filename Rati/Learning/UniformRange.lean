/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScaleCurve

/-! # Uniformity for a growing parameter range

If an assertion holds along every bounded selection and every selection
escaping towards infinity, it holds uniformly. No monotonicity of the
assertion in the parameter is required.
-/

noncomputable section
namespace Rati.Learning
open Filter Set
open scoped Topology

variable {ι α : Type*} {L : Filter ι} {s : ι → Set α} {P : ι → α → Prop}

theorem uniform_of_selections {z : ι → α} (h₀ : ∀ᶠ i in L, z i ∈ s i)
    (h : ∀ f : ι → α, (∀ᶠ i in L, f i ∈ s i) → ∀ᶠ i in L, P i (f i)) :
    ∀ᶠ i in L, ∀ x ∈ s i, P i x := by
  classical
  have h' (i) : ∃ x, (z i ∈ s i → x ∈ s i) ∧ (P i x → ∀ y ∈ s i, P i y) := by
    by_cases hp : ∀ y ∈ s i, P i y
    · exact ⟨z i, id, fun _ => hp⟩
    push Not at hp
    obtain ⟨x, hx, hy⟩ := hp
    exact ⟨x, fun _ => hx, fun e => (hy e).elim⟩
  choose f hf hp using h'
  exact (h f (h₀.mono hf)).mono hp

/-- A fallback that escapes may lie outside the target range. It need
only belong to the larger domain of validity of the escaping case. -/
theorem uniform_of_escape {z w : ι → α} {u : ι → α → ℝ} {t : ι → Set α}
    (hz : ∀ᶠ i in L, z i ∈ s i ∧ u i (z i) ≤ 0)
    (hw : ∀ᶠ i in L, s i ⊆ t i ∧ w i ∈ t i)
    (he : Tendsto (fun i => u i (w i)) L atTop)
    (hb : ∀ f : ι → α, (∀ᶠ i in L, f i ∈ s i) → (∃ b > 0, ∀ᶠ i in L, u i (f i) ≤ b) →
      ∀ᶠ i in L, P i (f i))
    (hu : ∀ f : ι → α, (∀ᶠ i in L, f i ∈ t i) → Tendsto (fun i => u i (f i)) L atTop →
      ∀ᶠ i in L, P i (f i)) :
    ∀ᶠ i in L, ∀ x ∈ s i, P i x := by
  classical
  have hbounded (b : ℝ) (h : 0 < b) :
      ∀ᶠ i in L, ∀ x ∈ s i ∩ {x | u i x ≤ b}, P i x :=
    uniform_of_selections (z := z) (hz.mono fun _ hi => ⟨hi.1, hi.2.trans h.le⟩)
      fun f hf => hb f (hf.mono fun _ hi => hi.1) ⟨b, h, hf.mono fun _ hi => hi.2⟩
  refine uniform_of_selections (z := z) (hz.mono fun _ hi => hi.1) fun f hf => ?_
  let g := fun i => if P i (f i) then w i else f i
  have hg : ∀ᶠ i in L, g i ∈ t i := by
    filter_upwards [hw, hf] with i hi hfi
    exact iteInduction (fun _ => hi.2) (fun _ => hi.1 hfi)
  have ht : Tendsto (fun i => u i (g i)) L atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [he.eventually (eventually_ge_atTop b), hf,
      hbounded (max b 1) (zero_lt_one.trans_le (le_max_right _ _))] with i hi hfi hbi
    unfold g
    split
    · exact hi
    next hp =>
      exact le_of_not_gt fun e => hp (hbi _ ⟨hfi, e.le.trans (le_max_left _ _)⟩)
  filter_upwards [hu g hg ht] with i hi
  by_contra hn
  apply hn
  simpa only [g, ite_eq_right hn] using hi

/-- On bounded ranges, uniform control of reciprocals gives relative accuracy. -/
theorem ScaleCurve.relative_bounded {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {v : ι → ℝ}
    (h : ScaleCurve L F f) (hv : ∀ᶠ i in L, 0 ≤ v i)
    (hb : ∃ b > 0, ∀ᶠ i in L, v i ≤ b) :
    Tendsto (fun i => F i (v i) / f (v i)) L (𝓝 1) := by
  obtain ⟨b, hb, hb'⟩ := hb
  have hp := h.pos hb.le
  have hh : Tendsto (fun i => f (v i) / F i (v i)) L (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hv, hb', Metric.tendstoUniformlyOn_iff.mp h.uniform (ε / f b)
      (div_pos hε hp)] with i hi hbi hu
    have hi' := h.pos hi
    have he := hu (v i) hi
    rw [dist_comm, Real.dist_eq] at he
    rw [Real.dist_eq, show f (v i) / F i (v i) - 1 =
        ((F i (v i))⁻¹ - (f (v i))⁻¹) * f (v i) by
      rw [sub_mul, inv_mul_cancel₀ hi'.ne', mul_comm, ← div_eq_mul_inv],
      abs_mul, abs_of_pos hi']
    exact (mul_le_mul_of_nonneg_left (h.strict.monotoneOn hi hb.le hbi)
      (abs_nonneg _)).trans_lt ((lt_div_iff₀ hp).mp he)
  simpa only [inv_div, inv_one] using hh.inv₀ one_ne_zero

end Rati.Learning
