/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.Experiment
import Rati.Cartesian.Decision

/-!
# From a physical experiment to a decision problem

The finite search below runs outside the experiment. Its objective can compare
installations that change more than one location in the physical history.
-/

namespace Rati.Physics

open Cartesian

variable {I E O A : Type}

/-- Interpret interventions as choices and contexts as environment states. -/
abbrev Experiment.toFrame (X : Experiment I E O) : CartesianFrame O := ⟨I, E, X.run⟩

/-- A sufficient summary preserves the value of every intervention for every utility
and every finite prior, provided the prior is transported along the summary map.
The reduced experiment works simultaneously for all those evaluations. -/
theorem Experiment.Sufficient.preserves_value [Nonempty O] [Fintype E] [Fintype A]
    [DecidableEq A] {X : Experiment I E O} {view : E → A} (h : X.Sufficient view) :
    ∃ Y : Experiment I A O, (∀ i e, Y.run i (view e) = X.run i e) ∧
      ∀ (μ : E → ℚ) (u : O → ℚ) (i : I),
        (∑ a, (∑ e, if view e = a then μ e else 0) * u (Y.run i a)) =
        ∑ e, μ e * u (X.run i e) := by
  obtain ⟨decode, hd⟩ := (X.sufficient_iff_decoder view).mp h
  let Y : Experiment I A O := ⟨fun i a => decode a i⟩
  let φ : ChuHom Y.toFrame X.toFrame := ⟨id, view, hd⟩
  exact ⟨Y, hd, fun μ u i => WeightedFrame.eu_eq_of_hom_pushforward φ μ u i⟩

/-- Finite updateless search over a nonempty menu of interventions.
A tie goes to the earlier entry. Search runs outside the VM. -/
def selectBest {V : Type} [LinearOrder V] (u : I → V) (p : I) : List I → I
  | [] => p
  | q :: qs =>
    let best := selectBest u q qs
    if u p < u best then best else p

theorem selectBest_spec {V : Type} [LinearOrder V] (u : I → V) (p : I) (ps : List I) :
    selectBest u p ps ∈ p :: ps ∧ ∀ q ∈ p :: ps, u q ≤ u (selectBest u p ps) := by
  induction ps generalizing p with
  | nil => simp [selectBest]
  | cons r rs ih =>
    obtain ⟨hm, hbest⟩ := ih r
    simp only [selectBest]
    split
    · rename_i h
      refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h.le
      · exact hbest q hq
    · rename_i h
      refine ⟨List.mem_cons_self, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_rfl
      · exact (hbest q hq).trans (le_of_not_gt h)

/-- If a cheaper evaluator approximates every candidate to within ε,
the selected intervention loses at most 2ε against any intervention on the menu.
Both evaluations must refer to the same deployment protocol. -/
theorem approximate_choice (actual estimate : I → ℚ) (p : I) (ps : List I)
    (ε : ℚ) (good : ∀ r ∈ p :: ps, |estimate r - actual r| ≤ ε)
    (q : I) (hq : q ∈ p :: ps) :
    actual q ≤ actual (selectBest estimate p ps) + 2 * ε := by
  obtain ⟨hm, hbest⟩ := selectBest_spec estimate p ps
  linarith [(abs_le.mp (good _ hm)).2, (abs_le.mp (good q hq)).1, hbest q hq]

end Rati.Physics
