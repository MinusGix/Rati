/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.StreamLearning

/-!
# Simultaneous continuity for all events at a finite deadline

Even when labels form an infinite set, a finite deadline permits only
finitely many events. This allows the rival labels to vary as their laws
approach a target.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {E : Type*} [Fintype E]

/-- One neighborhood controls all probabilities of events on `n` draws. -/
theorem chance_near (p : ProbDist E ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q : ProbDist E ℝ, dist p.prob q.prob < d →
      ∀ P, (p.iid n).chance P ≤ (q.iid n).chance P + ε := by
  classical
  let C (s : Set (Fin n → E)) := Rule.pure fun w => decide (w ∈ s)
  have h (s : Set (Fin n → E)) : ∀ᶠ v : E → ℝ in 𝓝 p.prob,
      (C s).response p.prob true ≤ (C s).response v true + ε := by
    have ht := ((C s).response_continuous true).continuousAt (x := p.prob)
    exact (ht.add_const ε).eventually_const_le (lt_add_of_pos_right _ hε)
  obtain ⟨d,hd,h'⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr h)
  refine ⟨d,hd,fun q hq P => ?_⟩
  have hl := h' (Metric.mem_ball.mpr (by rw [dist_comm]; exact hq)) {w | P w}
  simpa only [C,Rule.pure_chance,decide_eq_true_eq,mem_ofPred_eq] using hl

end Rati.Learning.Classification
