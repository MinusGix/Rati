/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.LocalAccuracy

/-!
# Classification through a continuous population statistic

Read a parameter from the one-observation law. To prove converse
bounds, also vary the parameter continuously through each law
with support unchanged. The empirical statistic itself need not
be sufficient at any fixed sample size.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A Z : Type*} [Fintype E] [TopologicalSpace Z]

/-- Readout on the ambient law space with a continuous family of
laws through each point of the model. -/
structure Statistic (K : Channel Θ E ℝ) (t : Θ → Z) where
  read : (E → ℝ) → Z
  continuous_read : Continuous read
  recover : ∀ θ, read (K θ).prob = t θ
  family : Θ → Z → E → ℝ
  continuous_family : ∀ θ, Continuous (family θ)
  through : ∀ θ, family θ (t θ) = (K θ).prob
  realize : ∀ θ z, z ∈ range t →
    ∃ u, t u = z ∧ (K u).prob = family θ z ∧ SameSupport (K θ) (K u)

variable {K : Channel Θ E ℝ} {t : Θ → Z} (T : Statistic K t) {g : Z → A}

include T

theorem Statistic.meet (θ : Θ) {z : Z} {s : Finset A}
    (hz : ∀ a ∈ s, z ∈ closure (range t ∩ g ⁻¹' {a})) :
    MeetAt K (g ∘ t) s (T.family θ z) := by
  intro a ha
  have hm : MapsTo (T.family θ) (range t ∩ g ⁻¹' {a}) (laws K (g ∘ t) a) := by
    rintro y ⟨hy,hg⟩
    obtain ⟨u,hu,he,_⟩ := T.realize θ y hy
    exact ⟨u,by rw [comp_apply,hu]; exact hg,he⟩
  exact hm.closure (T.continuous_family θ) (hz a ha)

theorem Statistic.overlap_iff (θ : Θ) (g : Z → A) (m : ℕ) :
    FiniteOverlap K (g ∘ t) m ↔ (g '' range t).Finite ∧
      ∀ (s : Finset A) z, (∀ a ∈ s, z ∈ closure (range t ∩ g ⁻¹' {a})) → s.card ≤ m := by
  rw [← range_comp]
  refine ⟨fun h => ⟨h.1,fun s z hz => h.2 s _ (T.meet θ hz)⟩,?_⟩
  rintro ⟨hf,h⟩
  refine ⟨hf,fun s p hp => h s (T.read p) fun a ha => ?_⟩
  have hm : MapsTo T.read (laws K (g ∘ t) a) (range t ∩ g ⁻¹' {a}) := by
    rintro _ ⟨u,rfl,rfl⟩
    rw [T.recover]
    exact ⟨mem_range_self _,rfl⟩
  exact hm.closure T.continuous_read (hp a ha)

/-- General pointwise list criterion in the space of parameter values. -/
theorem Statistic.pointwise_iff (θ : Θ) (g : Z → A) {m : ℕ} (hm : 0 < m) :
    Beats K (g ∘ t) m ↔ (g '' range t).Countable ∧
      ∃ F : A → ℕ → Set Z, (∀ a n, IsClosed (F a n)) ∧
        (∀ z ∈ range t, ∃ n, z ∈ F (g z) n) ∧
        ∀ z ∈ range t, ∀ s : Finset A, (∀ a ∈ s, ∃ n, z ∈ F a n) → s.card ≤ m := by
  rw [Classification.pointwise_iff _ _ hm,← range_comp]
  constructor
  · rintro ⟨hr,F,hc,hf,ho⟩
    refine ⟨hr,fun a i => T.family θ ⁻¹' F a i,
      fun a i => (hc a i).preimage (T.continuous_family θ),?_,?_⟩
    · intro z hz
      obtain ⟨u,rfl,he,_⟩ := T.realize θ z hz
      simpa only [comp_apply,he,mem_preimage] using hf u
    intro z hz s hs
    obtain ⟨u,rfl,he,_⟩ := T.realize θ z hz
    refine ho u s fun a ha => ?_
    rw [he]
    exact hs a ha
  rintro ⟨hr,F,hc,hf,ho⟩
  refine ⟨hr,fun a i => T.read ⁻¹' F a i,fun a i => (hc a i).preimage T.continuous_read,?_,?_⟩
  · intro u
    simpa only [mem_preimage,T.recover,comp_apply] using hf (t u) (mem_range_self _)
  intro u s hs
  apply ho _ (mem_range_self u) s
  simpa only [mem_preimage,T.recover] using hs

theorem Statistic.learnable_iff (θ : Θ) (g : Z → A) :
    Learnable K (g ∘ t) ↔ (g '' range t).Countable ∧
      ∀ a, ∃ F : ℕ → Set Z, (∀ n, IsClosed (F n)) ∧
        ∀ z ∈ range t, g z = a ↔ ∃ n, z ∈ F n := by
  rw [Classification.learnable_iff,← range_comp]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h a
    obtain ⟨F,hc,hf⟩ := h a
    refine ⟨fun i => T.family θ ⁻¹' F i,
      fun i => (hc i).preimage (T.continuous_family θ),fun z hz => ?_⟩
    obtain ⟨u,rfl,he,_⟩ := T.realize θ z hz
    simpa only [comp_apply,he,mem_preimage] using hf u
  intro h a
  obtain ⟨F,hc,hf⟩ := h a
  exact ⟨fun i => T.read ⁻¹' F i,fun i => (hc i).preimage T.continuous_read,fun u => by
    simpa only [comp_apply,T.recover,mem_preimage] using hf _ (mem_range_self u)⟩

theorem Statistic.separated_iff (g : Z → A) (θ : Θ) :
    SeparatedAt K (g ∘ t) θ ↔ ∀ᶠ z in 𝓝[range t] (t θ), g (t θ) = g z := by
  constructor
  · rintro ⟨d,hd,h⟩
    have hf := ((T.continuous_family θ).continuousAt (x := t θ)).tendsto
    rw [T.through] at hf
    filter_upwards [(hf.eventually (Metric.ball_mem_nhds _ hd)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hl hz
    obtain ⟨u,rfl,he,hs⟩ := T.realize θ z hz
    exact h u hs (by rw [he,dist_comm]; exact hl)
  intro he
  obtain ⟨U,hu,ho⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  rw [← T.recover θ] at hu
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (T.continuous_read.continuousAt hu)
  refine ⟨d,hd,fun u _ hv => ho ⟨?_,mem_range_self u⟩⟩
  rw [← T.recover u]
  exact h (Metric.mem_ball.mpr (by rw [dist_comm]; exact hv))

end Rati.Learning.Classification
