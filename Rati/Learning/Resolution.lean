/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ConfidenceLimits
import Rati.Learning.DyadicConfidence
import Rati.Learning.LastError

/-!
# Exactly when a confidence sequence can resolve a question

For sufficiently small error budgets and a fixed list size, a positive
advantage over the ambiguity bound is equivalent to almost sure eventual
resolution with an exponential tail. This criterion even applies at
limits omitted from the model.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {K : Channel Θ E ℝ} {f : Θ → A} {C : Regions E A} {p : ProbDist E ℝ}
  {δ : ℝ} {m : ℕ}

theorem Confidence.localMenu (h : Confidence K f C δ)
    (hr : ((m : ℝ) + 1) * δ < C.resolution p m) : LocalMenu K f p m :=
  by_contradiction fun hn => not_le_of_gt hr (h.resolution_le_succ hn)

theorem LocalMenu.exponential (h : LocalMenu K f p m) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hp : p.prob ∈ closure (range fun θ => (K θ).prob)) :
    ((Dyadic.regions K f δ).narrows m).Exponential p :=
  Dyadic.short_tail hδ h hp

theorem LocalMenu.resolution (h : LocalMenu K f p m) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hp : p.prob ∈ closure (range fun θ => (K θ).prob)) :
    (Dyadic.regions K f δ).resolution p m = 1 :=
  (h.exponential hδ hp).ever

/-- The sharp criterion for outperforming the ambiguity bound at a
fixed limit law. No regularity is assumed of the labeling. -/
theorem resolution_iff (hδ : δ ∈ Ioc (0 : ℝ) 1) (hl : ((m : ℝ) + 1) * δ < 1)
    (hp : p.prob ∈ closure (range fun θ => (K θ).prob)) :
    (∃ C : Regions E A, Confidence K f C δ ∧ ((m : ℝ) + 1) * δ < C.resolution p m) ↔
      LocalMenu K f p m :=
  ⟨fun ⟨_,h,hr⟩ => h.localMenu hr,
    fun h => ⟨_,Dyadic.confidence K f hδ,by rwa [h.resolution hδ hp]⟩⟩

/-- A single procedure works for every parameter when each realized
law admits a local list. -/
theorem resolution_all_iff (K : Channel Θ E ℝ) (f : Θ → A)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hl : ((m : ℝ) + 1) * δ < 1) :
    (∃ C : Regions E A, Confidence K f C δ ∧ ∀ θ, C.resolution (K θ) m = 1) ↔
      ∀ θ, LocalMenu K f (K θ) m := by
  refine ⟨fun ⟨C,h,hC⟩ θ => h.localMenu (by rwa [hC θ]),fun h =>
    ⟨_,Dyadic.confidence K f hδ,fun θ => ?_⟩⟩
  exact (h θ).resolution hδ (subset_closure ⟨θ,rfl⟩)

end Rati.Learning.Classification
