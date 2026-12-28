/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.StreamProfile
import Rati.Learning.StreamCompatibility
import Rati.Learning.SafeStopping

/-!
# Safe stopping in nonstationary experiments

If the compatible parameters give equivalent stream laws, a common
local menu is necessary for resolution at arbitrarily small lifetime
error. If they give the very same law, necessity already holds for a
single fixed budget below the reciprocal threshold.
-/

noncomputable section
namespace Rati.Learning.Classification

open Function Set Filter MeasureTheory ProbDist
open scoped Topology ENNReal

variable {Θ W E A Z : Type*} [MeasurableSpace E] {m : ℕ}
  {f : Θ → A} {δ : ℝ} {D : Decision E A}

/-- No definite answer on the stream may be wrong outside a single
exceptional event of probability at most δ for each truth. -/
def StreamSafe (P : Θ → Measure (ℕ → E)) (f : Θ → A) (D : Decision E A) (δ : ℝ) : Prop :=
  ∀ θ, (P θ).real (D.wrong (f θ)).ever ≤ δ

section

variable {P : Θ → Measure (ℕ → E)} {C : Regions E A}

theorem StreamSafe.confidence (h : StreamSafe P f D δ) :
    StreamConfidence P f D.regions δ := by
  intro θ
  rw [← D.wrong_eq]
  exact h θ

variable [∀ θ, IsProbabilityMeasure (P θ)]

theorem StreamConfidence.safe (h : StreamConfidence P f C δ) :
    StreamSafe P f C.decide δ := by
  intro θ
  refine le_trans (measureReal_mono (PrefixEvent.ever_mono _ ?_)) (h θ)
  rintro n w ⟨a,ha,hn⟩
  rw [Regions.excludes, Regions.decide_some.mp ha]
  exact Ne.symm hn

theorem StreamSafe.first (h : StreamSafe P f D δ) (θ : Θ)
    (ht : ∀ᵐ x ∂P θ, D.answers.first x < ⊤) :
    (P θ).real {x | D.firstAnswer x ≠ some (f θ)} ≤ δ := by
  classical
  refine le_trans ?_ (h θ)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ht] with x hx h'
  have he := (D.answers.first_lt_top x).mp hx
  change ∃ n, D.answers n (samplePrefix n x) at he
  change D.firstAnswer x ≠ some (f θ) at h'
  rw [Decision.firstAnswer, dite_eq_left he] at h'
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec he)
  exact ⟨Nat.find he, a, ha, fun he => h' (ha.trans (congrArg some he))⟩

end

variable [TopologicalSpace W] {P : W → Measure (ℕ → E)} [∀ w, IsProbabilityMeasure (P w)]
  {K : Set W} {V : W → Set W} {q : Θ → W} {w : W}

/-- If an answer is ever given with probability greater than twice the
error budget, one common local answer is necessary around identical laws. -/
theorem StreamSafe.menu [Finite E] (h : StreamSafe (P ∘ q) f D δ)
    (hc : PrefixContinuous P) {S : Set W} (hv : ∀ v ∈ S, P v = P w)
    (ht : 2 * δ < (P w).real D.answers.ever) : MenuAround q f S 1 := by
  refine h.confidence.menu hc hv ?_
  norm_num
  exact ht.trans_le (measureReal_mono D.answer_short)

namespace StreamProfile

variable [MetricSpace Z] (H : StreamProfile P K V Z)
  (hk : IsCompact K) (hq : ∀ θ, q θ ∈ K)

include H hk hq

omit hq in
theorem safe (q : Θ → W) (h : ∀ θ, q θ ∈ K) (f : Θ → A) (hδ : 0 < δ) :
    ∃ D : Decision E A, StreamSafe (P ∘ q) f D δ ∧
      ∀ θ, MenuAround q f (V (q θ)) 1 → ∀ᵐ x ∂P (q θ), D.answers.first x < ⊤ := by
  obtain ⟨C,hC,he⟩ := H.confidence hk q h f hδ
  have : ∀ θ, IsProbabilityMeasure ((P ∘ q) θ) := fun θ =>
    (inferInstance : IsProbabilityMeasure (P (q θ)))
  refine ⟨C.decide, hC.safe, fun θ hm => ?_⟩
  rw [Regions.decide_answers]
  filter_upwards [he θ 1 hm] with x hx
  exact ((C.narrows 1).first_lt_top x).mpr hx.exists

variable [Finite E] (hc : PrefixContinuous P)
include hc

theorem resolution_iff (θ : Θ) (hv : ∀ v ∈ V (q θ), ae (P v) = ae (P (q θ))) :
    (∀ δ : ℝ, 0 < δ → ∃ C : Regions E A, StreamConfidence (P ∘ q) f C δ ∧
      ∀ᵐ x ∂P (q θ), x ∈ (C.narrows m).ever) ↔ MenuAround q f (V (q θ)) m := by
  refine ⟨menu_necessary hc hv, fun hm δ hδ => ?_⟩
  obtain ⟨C,hC,he⟩ := H.confidence hk q hq f hδ
  exact ⟨C,hC,(he θ m hm).mono fun _ hx => hx.exists⟩

theorem single_budget_iff (θ : Θ) (hv : ∀ v ∈ V (q θ), P v = P (q θ))
    (hδ : 0 < δ) (hl : ((m : ℝ) + 1) * δ < 1) :
    (∃ C : Regions E A, StreamConfidence (P ∘ q) f C δ ∧
      ((m : ℝ) + 1) * δ < (P (q θ)).real (C.narrows m).ever) ↔
        MenuAround q f (V (q θ)) m := by
  refine ⟨fun ⟨_,h,hr⟩ => h.menu hc hv hr, fun hm => ?_⟩
  obtain ⟨C,hC,he⟩ := H.confidence hk q hq f hδ
  refine ⟨C,hC,?_⟩
  rw [(C.narrows m).ever_full ((he θ m hm).mono fun _ hx => hx.exists)]
  exact hl

theorem stopping_iff (hv : ∀ θ, ∀ v ∈ V (q θ), ae (P v) = ae (P (q θ))) :
    (∀ δ : ℝ, 0 < δ → ∃ D : Decision E A, StreamSafe (P ∘ q) f D δ ∧
      ∀ θ, ∀ᵐ x ∂P (q θ), D.answers.first x < ⊤) ↔
        ∀ θ, MenuAround q f (V (q θ)) 1 := by
  constructor
  · intro h θ
    refine menu_necessary hc (hv θ) ?_
    intro δ hδ
    obtain ⟨D,hD,he⟩ := h δ hδ
    exact ⟨D.regions, hD.confidence, (he θ).mono fun x hx =>
      D.answer_short ((D.answers.first_lt_top x).mp hx)⟩
  intro hm δ hδ
  obtain ⟨D,hD,he⟩ := H.safe hk q hq f hδ
  exact ⟨D, hD, fun θ => he θ (hm θ)⟩

end StreamProfile

end Rati.Learning.Classification
