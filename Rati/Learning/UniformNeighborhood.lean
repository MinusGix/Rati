/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.LabelOverlap

/-!
# A uniform neighborhood for finite overlap

At each point in the compact cube omit every label whose closed
set of laws misses that point. Finiteness makes this possible on
an open neighborhood. A Lebesgue number gives one radius for
the entire experiment.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {m : ℕ} {K : Channel Θ E ℝ} {f : Θ → A}

/-- A data-dependent list of size at most `m` which works within a
single positive tolerance, even at laws outside the model. -/
theorem FiniteOverlap.neighborhood (h : FiniteOverlap K f m) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ S : ProbDist E ℝ → Finset A,
      (∀ q, (S q).card ≤ m) ∧
      ∀ q θ, dist q.prob (K θ).prob < r → f θ ∈ S q := by
  classical
  let T (p : E → ℝ) := range f \ {a | p ∈ closure (laws K f a)}
  let U (p : E → ℝ) := ⋂ a ∈ T p, (closure (laws K f a))ᶜ
  have ho (p : E → ℝ) : IsOpen (U p) :=
    h.1.sdiff.isOpen_biInter fun _ _ => isClosed_closure.isOpen_compl
  have hi (p : E → ℝ) : p ∈ U p :=
    mem_iInter₂.mpr fun _ ha => ha.2
  obtain ⟨d,hd,hu⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc (a := (0 : E → ℝ)) (b := 1)) ho
    (fun p _ => mem_iUnion.mpr ⟨p,hi p⟩)
  have cover (q : ProbDist E ℝ) : ∃ p, Metric.ball q.prob d ⊆ U p :=
    hu q.prob ⟨q.nonneg,q.le_one⟩
  choose center hc using cover
  let S (q : ProbDist E ℝ) :=
    h.1.toFinset.filter (fun a => center q ∈ closure (laws K f a))
  refine ⟨min d 1,⟨lt_min hd one_pos,min_le_right _ _⟩,S,
    fun q => h.2 (S q) (center q) fun _ ha => (Finset.mem_filter.mp ha).2,?_⟩
  intro q θ hθ
  have hf : f θ ∈ range f := mem_range_self θ
  refine Finset.mem_filter.mpr ⟨h.1.mem_toFinset.mpr hf,?_⟩
  by_contra ht
  have hy : (K θ).prob ∈ U (center q) :=
    hc q (Metric.mem_ball.mpr (by rw [dist_comm]; exact hθ.trans_le (min_le_left _ _)))
  exact mem_iInter₂.mp hy (f θ) ⟨hf,ht⟩ (subset_closure (mem_laws K f θ))

end Rati.Learning.Classification
