/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PointwiseClassification

/-!
# Consistent learning from a finite alphabet

The label set can be arbitrary. Consistency is equivalent to
countable range and a relative countable union of closed sets
for each fiber in the space of observation laws.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}

/-- Probability of a correct answer tends to one for each parameter. -/
def Consistent (K : Channel Θ E ℝ) (f : Θ → A) (C : Procedure E A) : Prop :=
  ∀ θ, Tendsto (fun n => (C n).response (K θ).prob (f θ)) atTop (𝓝 1)

def Learnable (K : Channel Θ E ℝ) (f : Θ → A) : Prop :=
  ∃ C, Consistent K f C

theorem Consistent.beats {C : Procedure E A} (h : Consistent K f C) : Beats K f 1 :=
  ⟨C,fun θ => (h θ).eventually (Ioi_mem_nhds (by norm_num))⟩

theorem consistent_of_bound {C : Procedure E A} {ε : ℕ → ℝ}
    (he : Tendsto ε atTop (𝓝 0))
    (h : ∀ θ, ∀ᶠ N in atTop, 1 - ε N ≤ (C N).response (K θ).prob (f θ)) :
    Consistent K f C := by
  intro θ
  have ht : Tendsto (fun N => 1 - ε N) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds (h θ)
    (Eventually.of_forall fun N => (C N).response_le_one _ _)

theorem learnable_iff_beats (K : Channel Θ E ℝ) (f : Θ → A) :
    Learnable K f ↔ Beats K f 1 := by
  refine ⟨fun ⟨_,h⟩ => h.beats,fun h => ?_⟩
  obtain ⟨C,hC⟩ := h.closedLists.exhaustible.attains_rate one_pos sqrt_sublinear
  simp only [Nat.cast_one,div_one] at hC
  exact ⟨C,consistent_of_bound (rate_tendsto E
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)) hC⟩

theorem learnable_iff (K : Channel Θ E ℝ) (f : Θ → A) :
    Learnable K f ↔ (range f).Countable ∧
      ∀ a, ∃ F : ℕ → Set (E → ℝ), (∀ n, IsClosed (F n)) ∧
        ∀ θ, f θ = a ↔ ∃ n, (K θ).prob ∈ F n := by
  classical
  rw [learnable_iff_beats,pointwise_iff K f one_pos]
  constructor
  · rintro ⟨hr,F,hc,hf,ho⟩
    refine ⟨hr,fun a => ⟨F a,hc a,fun θ => ⟨?_,?_⟩⟩⟩
    · rintro rfl
      exact hf θ
    intro ha
    have h := ho θ {f θ,a} fun b hb => by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact hf θ
      exact ha
    exact Finset.card_le_one.mp h _ (by simp) _ (by simp)
  rintro ⟨hr,h⟩
  choose F hc he using h
  refine ⟨hr,F,hc,fun θ => (he _ θ).mp rfl,fun θ s hs => Finset.card_le_one.mpr ?_⟩
  exact fun a ha b hb => ((he a θ).mpr (hs a ha)).symm.trans ((he b θ).mpr (hs b hb))

theorem Learnable.congr_law (h : Learnable K f) {θ u : Θ}
    (he : K θ = K u) : f θ = f u := by
  obtain ⟨F,_,hf⟩ := ((learnable_iff K f).mp h).2 (f u)
  rw [hf,he]
  exact (hf u).mp rfl

/-- A countable promise removes every obstruction except different
answers for identical laws. No effective enumeration is assumed. -/
theorem learnable_countable [Countable Θ] (K : Channel Θ E ℝ) (f : Θ → A) :
    Learnable K f ↔ ∀ θ u, K θ = K u → f θ = f u := by
  refine ⟨fun h _ _ => h.congr_law,fun h => (learnable_iff K f).mpr
    ⟨countable_range _,fun a => ?_⟩⟩
  have hc : (laws K f a).Countable := by
    apply (countable_range (fun θ => (K θ).prob)).mono
    rintro _ ⟨θ,_,hp⟩
    exact ⟨θ,hp⟩
  obtain ⟨U,ho,he⟩ := hc.isGδ_compl.eq_iInter_nat
  refine ⟨fun i => (U i)ᶜ,fun i => (ho i).isClosed_compl,fun θ => ?_⟩
  rw [← mem_iUnion,← compl_iInter,← he,compl_compl]
  refine ⟨fun hθ => ⟨θ,hθ,rfl⟩,?_⟩
  rintro ⟨u,hu,he⟩
  exact (h θ u (ProbDist.ext he.symm)).trans hu

theorem learnable_identifiable [Countable Θ] (hk : K.Identifiable) (f : Θ → A) :
    Learnable K f :=
  (learnable_countable K f).mpr (fun _ _ he => congrArg f (hk he))

end Rati.Learning.Classification
