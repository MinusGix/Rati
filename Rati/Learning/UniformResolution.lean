/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Resolution

/-!
# Uniform classification and resolution at all limit laws

The local menu criterion on all limit laws is the uniform criterion.
Compactness forces the entire range of labels to be finite.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}
  {m : ℕ} {δ : ℝ}

theorem law_of_limit {v : E → ℝ} (hv : v ∈ closure (range fun θ => (K θ).prob)) :
    ∃ p : ProbDist E ℝ, p.prob = v := by
  have hn : v ∈ Ici (0 : E → ℝ) := by
    refine closure_minimal ?_ isClosed_Ici hv
    rintro _ ⟨θ,rfl⟩
    exact (K θ).nonneg
  have hs : v ∈ {q : E → ℝ | ∑ i, q i = 1} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_finsetSum _
      fun i _ => continuous_apply i) continuous_const) hv
    rintro _ ⟨θ,rfl⟩
    exact (K θ).sum_eq_one
  exact ⟨⟨v,hn,hs⟩,rfl⟩

theorem localMenu_limits (K : Channel Θ E ℝ) (f : Θ → A) (m : ℕ) :
    (∀ p : ProbDist E ℝ, p.prob ∈ closure (range fun θ => (K θ).prob) →
      LocalMenu K f p m) ↔ FiniteOverlap K f m := by
  classical
  refine ⟨fun h => ?_,fun h p _ => LocalMenu.of_overlap h p⟩
  let T := closure (range fun θ => (K θ).prob)
  have ht : IsCompact T := by
    refine (isCompact_Icc (a := (0 : E → ℝ)) (b := 1)).of_isClosed_subset
      isClosed_closure ?_
    intro v hv
    obtain ⟨p,rfl⟩ := law_of_limit hv
    exact ⟨p.nonneg,p.le_one⟩
  constructor
  · have cover (x : T) : ∃ d > 0, ∃ s : Finset A,
        ∀ θ, dist x.val (K θ).prob < d → f θ ∈ s := by
      obtain ⟨p,hp⟩ := law_of_limit x.property
      obtain ⟨d,hd,s,_,h'⟩ := h p (hp.symm ▸ x.property)
      exact ⟨d,hd,s,by rwa [← hp]⟩
    choose d hd s hs using cover
    obtain ⟨t,hu⟩ := ht.elim_finite_subcover (fun x : T => Metric.ball x.val (d x))
      (fun _ => Metric.isOpen_ball)
      (fun v hv => mem_iUnion.mpr ⟨⟨v,hv⟩,Metric.mem_ball_self (hd _)⟩)
    refine (t.finite_toSet.biUnion (t := fun x => (s x : Set A))
      fun x _ => (s x).finite_toSet).subset ?_
    rintro _ ⟨θ,rfl⟩
    obtain ⟨x,hx,hl⟩ := mem_iUnion₂.mp (hu (subset_closure ⟨θ,rfl⟩))
    exact mem_iUnion₂.mpr ⟨x,hx,hs x θ (by rw [dist_comm]; exact hl)⟩
  intro s v hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp
  have hv : v ∈ T := by
    refine closure_mono ?_ (hs a ha)
    rintro _ ⟨θ,_,rfl⟩
    exact ⟨θ,rfl⟩
  obtain ⟨p,rfl⟩ := law_of_limit hv
  exact (h p hv).card hs

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem resolution_limits_iff (K : Channel Θ E ℝ) (f : Θ → A)
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hl : ((m : ℝ) + 1) * δ < 1) :
    (∃ C : Regions E A, Confidence K f C δ ∧ ∀ p : ProbDist E ℝ,
      p.prob ∈ closure (range fun θ => (K θ).prob) → C.resolution p m = 1) ↔
      FiniteOverlap K f m := by
  rw [← localMenu_limits]
  exact ⟨fun ⟨_,h,hC⟩ p hp => h.localMenu (by rwa [hC p hp]),
    fun h => ⟨_,Dyadic.confidence K f hδ,fun p hp => (h p hp).resolution hδ hp⟩⟩

end Rati.Learning.Classification
