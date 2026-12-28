/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ContinuousStatistic
import Rati.Learning.ZeroErrorStopping

/-!
# Transferring the stopping criteria to a continuous statistic

A family through every realized law can change the statistic without
changing support. This equates the two notions of local separation and
makes every attainable value possible on every realized support.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A Z : Type*} [Fintype E] [TopologicalSpace Z]
  {K : Channel Θ E ℝ} {t : Θ → Z} (T : Statistic K t)

include T

theorem Statistic.localMenu_iff (g : Z → A) (θ : Θ) (m : ℕ) :
    LocalMenu K (g ∘ t) (K θ) m ↔
      ∃ s : Finset A, s.card ≤ m ∧ ∀ᶠ z in 𝓝[range t] (t θ), g z ∈ s := by
  constructor
  · rintro ⟨d,hd,s,hc,hs⟩
    have hf := ((T.continuous_family θ).continuousAt (x := t θ)).tendsto
    rw [T.through] at hf
    refine ⟨s,hc,?_⟩
    filter_upwards [(hf.eventually (Metric.ball_mem_nhds _ hd)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hl hz
    obtain ⟨u,rfl,he,_⟩ := T.realize θ z hz
    exact hs u (by rw [he,dist_comm]; exact hl)
  rintro ⟨s,hc,he⟩
  obtain ⟨U,hu,ho⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  rw [← T.recover θ] at hu
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (T.continuous_read.continuousAt hu)
  refine ⟨d,hd,s,hc,fun u hv => ho ⟨?_,mem_range_self u⟩⟩
  rw [← T.recover u]
  exact h (Metric.mem_ball.mpr (by rw [dist_comm]; exact hv))

theorem Statistic.localMenu_one_iff (g : Z → A) (θ : Θ) :
    LocalMenu K (g ∘ t) (K θ) 1 ↔ SeparatedAt K (g ∘ t) θ := by
  refine ⟨LocalMenu.separated,fun h => (T.localMenu_iff _ _ _).mpr ?_⟩
  refine ⟨{g (t θ)},by simp,?_⟩
  filter_upwards [(T.separated_iff g θ).mp h] with z hz
  exact Finset.mem_singleton.mpr hz.symm

theorem Statistic.supportAnswers_eq (g : Z → A) (θ : Θ) :
    supportAnswers K (g ∘ t) (K θ) = range (g ∘ t) := by
  ext a
  constructor
  · rintro ⟨u,rfl,_⟩
    exact mem_range_self u
  rintro ⟨u,rfl⟩
  obtain ⟨v,hv,_,hs⟩ := T.realize θ (t u) (mem_range_self u)
  exact ⟨v,congrArg g hv,fun e => (hs e).mpr⟩

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem Statistic.no_exact {g : Z → A} {D : Decision E A}
    (h : Safe K (g ∘ t) D 0) {u v : Θ} (hu : g (t u) ≠ g (t v)) (θ : Θ) :
    D.coverage (K θ) = 0 := by
  refine le_antisymm (le_of_not_gt fun hr => ?_) measureReal_nonneg
  have hs := h.confidence.support (hr.trans_le (measureReal_mono D.answer_short))
  rw [T.supportAnswers_eq,short_one] at hs
  obtain ⟨a,ha⟩ := hs
  have he (w : Θ) : g (t w) = a := by
    have hh := mem_range_self (f := g ∘ t) w
    rwa [ha,mem_singleton_iff] at hh
  exact hu ((he u).trans (he v).symm)

end Rati.Learning.Classification
