/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.LocalMenu

/-!
# A nonempty set of answers from an empirical distribution

Retain every label on a law lying within the tolerance of the best
fit. The best fit need not be attained.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}
  {p q : ProbDist E ℝ} {r : ℝ} {m : ℕ}

/-- Labels of all laws within `r` of the best empirical fit. -/
def nearBest (K : Channel Θ E ℝ) (f : Θ → A) (q : ProbDist E ℝ) (r : ℝ) : Set A :=
  {a | ∃ θ, f θ = a ∧ ∀ u, dist q.prob (K θ).prob < dist q.prob (K u).prob + r}

theorem mem_nearBest {θ : Θ} (h : dist q.prob (K θ).prob < r) :
    f θ ∈ nearBest K f q r :=
  ⟨θ,rfl,fun _ => h.trans_le (le_add_of_nonneg_left dist_nonneg)⟩

theorem nearBest_nonempty [Nonempty Θ] (K : Channel Θ E ℝ) (f : Θ → A)
    (q : ProbDist E ℝ) (hr : 0 < r) : (nearBest K f q r).Nonempty := by
  let d (θ : Θ) := dist q.prob (K θ).prob
  have hb : BddBelow (range d) := ⟨0,by rintro _ ⟨θ,rfl⟩; exact dist_nonneg⟩
  obtain ⟨θ,hθ⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ i, d i) hr)
  exact ⟨f θ,θ,rfl,fun u => hθ.trans_le (by gcongr; exact ciInf_le hb u)⟩

/-- One fixed finite menu suffices at every nearby empirical distribution
and every small enough positive tolerance. The model can have missing
limit points. -/
theorem LocalMenu.nearBest (h : LocalMenu K f p m)
    (hp : p.prob ∈ closure (range fun θ => (K θ).prob)) :
    ∃ d ∈ Ioc (0 : ℝ) 1, ∃ s : Finset A, s.card ≤ m ∧
      ∀ q : ProbDist E ℝ, dist q.prob p.prob < d → ∀ r ≤ d,
        Classification.nearBest K f q r ⊆ ↑s := by
  obtain ⟨c,hc,s,hcard,h⟩ := h
  let d := min (c / 4) 1
  have hd : 0 < d := by unfold d; positivity
  have hdc : d ≤ c / 4 := min_le_left _ _
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hp d hd
  refine ⟨d,⟨hd,min_le_right _ _⟩,s,hcard,?_⟩
  rintro q hq r hr a ⟨θ,rfl,hθ⟩
  apply h
  have hqu := (dist_triangle q.prob p.prob (K u).prob).trans_lt (add_lt_add hq hu)
  rw [dist_comm] at hq
  exact (dist_triangle p.prob q.prob (K θ).prob).trans_lt
    (by linarith only [hθ u,hqu,hq,hr,hdc])

end Rati.Learning.Classification
