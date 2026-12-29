/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Measure.Support
import RatiSLT.Decision

/-! # A maximum taken over the support of the restricted prior

The restriction to the parameter set comes first. This matters when
a prior has mass arbitrarily close to an endpoint only from outside.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {W : Type*} [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
  [TopologicalSpace.SeparableSpace W] {μ : Measure W} {S : Set W} {x y : W}
  {f g F : W → ℝ} {L : ℕ → W → ℝ} {a b c ε : ℝ}

def priorMax (μ : Measure W) (S : Set W) (f : W → ℝ) :=
  sSup (f '' (μ.restrict S).support)

structure CompactPrior (μ : Measure W) (S : Set W) : Prop where
  compact : IsCompact S
  nonzero : μ S ≠ 0

namespace CompactPrior
variable (h : CompactPrior μ S)
include h

omit [BorelSpace W] in
theorem nonempty : (μ.restrict S).support.Nonempty :=
  Measure.nonempty_support (mt Measure.restrict_eq_zero.mp h.nonzero)

omit [TopologicalSpace.SeparableSpace W] in
theorem subset : (μ.restrict S).support ⊆ S :=
  Measure.support_subset_of_isClosed h.compact.isClosed (ae_restrict_mem h.compact.measurableSet)

omit [TopologicalSpace.SeparableSpace W] in
theorem support : IsCompact (μ.restrict S).support :=
  h.compact.of_isClosed_subset Measure.isClosed_support h.subset

omit [TopologicalSpace.SeparableSpace W] in
theorem le_max (hf : Continuous f) (hx : x ∈ (μ.restrict S).support) :
    f x ≤ priorMax μ S f :=
  le_csSup (h.support.bddAbove_image hf.continuousOn) (mem_image_of_mem _ hx)

theorem attains (hf : Continuous f) :
    ∃ x ∈ (μ.restrict S).support, f x = priorMax μ S f :=
  (h.support.image hf).sSup_mem (h.nonempty.image f)

theorem ae_le (hf : Continuous f) : ∀ᵐ x ∂μ.restrict S, f x ≤ priorMax μ S f :=
  (show ∀ᵐ x ∂μ.restrict S, x ∈ (μ.restrict S).support from Measure.support_mem_ae).mono
    fun _ hx => h.le_max hf hx

theorem above (hf : Continuous f) (ha : a < priorMax μ S f) :
    0 < μ.restrict S {x | a < f x} := by
  obtain ⟨x, hx, he⟩ := h.attains hf
  apply (Measure.mem_support_iff_forall x).mp hx
  exact (isOpen_lt continuous_const hf).mem_nhds (show a < f x by rwa [he])

theorem lt_max_iff (hf : Continuous f) :
    a < priorMax μ S f ↔ μ.restrict S {x | a < f x} ≠ 0 := by
  refine ⟨fun h' => (h.above hf h').ne', fun hn => lt_of_not_ge fun ha => ?_⟩
  apply hn
  apply measure_mono_null _ (ae_iff.mp (h.ae_le hf))
  exact fun _ hx => not_le.mpr (ha.trans_lt hx)

omit [TopologicalSpace.SeparableSpace W] in
theorem near_max (hf : Continuous f) (hg : Continuous g)
    (hmax : ∀ x ∈ (μ.restrict S).support, f x = priorMax μ S f → g x = c) (he : 0 < ε) :
    ∃ b < priorMax μ S f, ∀ x ∈ (μ.restrict S).support, b < f x → |g x - c| < ε := by
  let T := (μ.restrict S).support ∩ {x | ε ≤ |g x - c|}
  have hc : IsCompact T := h.support.inter_right
    (isClosed_le continuous_const (hg.sub continuous_const).abs)
  by_cases ht : T.Nonempty
  · obtain ⟨x, hx, hh⟩ := hc.exists_isMaxOn ht hf.continuousOn
    have hl : f x < priorMax μ S f := by
      apply lt_of_le_of_ne (h.le_max hf hx.1)
      intro hy
      have hb : ε ≤ |g x - c| := hx.2
      rw [hmax x hx.1 hy, sub_self, abs_zero] at hb
      exact he.not_ge hb
    exact ⟨_, hl, fun y hy h' => lt_of_not_ge fun hn => h'.not_ge (hh ⟨hy, hn⟩)⟩
  exact ⟨_, sub_lt_self _ zero_lt_one, fun x hx _ => lt_of_not_ge fun hn =>
    ht ⟨x, hx, hn⟩⟩

end CompactPrior
end Rati.SLT
