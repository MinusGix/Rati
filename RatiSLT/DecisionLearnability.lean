/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FeasibleReports

/-! # Almost sure learning of an optimal action

If any observation-based rule eventually makes an optimal choice
under every state in the support, then so does every Bayes rule.
The rule is allowed to change its mind among optimal actions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {i j : Θ} {n : ℕ} {s : Stream}
open Channel
variable {A : Type*} [Fintype A] [Nonempty A] {w : Θ → A → ℝ}

def learnsAction (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (w : Θ → A → ℝ) (d : ∀ n, Row n → A) :=
  ∀ i, 0 < π i → ∀ᵐ s ∂(F i).actionLaw (x i),
    ∀ᶠ n in atTop, stateOptimal w i (d n (history coord n s))

omit [Fintype A] [Nonempty A] in
theorem learnsAction.compatible {d : ∀ n, Row n → A}
    (hd : learnsAction π F x w d) : compatible π F x w := by
  intro i hi
  filter_upwards [(achieves.feasible (ok := stateOptimal w) (d := d) (π := π)
    (F := F) (x := x) hd) i hi] with s hs
  obtain ⟨a, ha⟩ := hs
  exact ⟨a, fun j hj ho => ha j ⟨hj, ho⟩⟩

omit [Fintype A] in
theorem compatible.learns [Finite A] {d : ∀ n, Row n → A} (h : compatible π F x w)
    (hd : ∀ n a, posteriorOptimal ((recordChannel F x n).reversal π a).prob w (d n a)) :
    learnsAction π F x w d := by
  intro i hi
  filter_upwards [h.ae_eventual hi] with s hs
  filter_upwards [hs] with n hn
  exact hn _ (hd n _) i hi (self_overlap _ _ _)

omit [Fintype A] in
theorem compatible_iff_learns [Finite A] :
    compatible π F x w ↔ ∃ d, learnsAction π F x w d := by
  let _ := Fintype.ofFinite A
  refine ⟨fun h => ?_, fun ⟨_, hd⟩ => hd.compatible⟩
  exact ⟨fun n a => bayesAction ((recordChannel F x n).reversal π a).prob w,
    h.learns (fun _ _ => bayesAction_optimal _ _)⟩

theorem value_iff_learns :
    Tendsto (fun n => (recordChannel F x n).bayesValue π w)
      atTop (𝓝 (informedValue π.prob w)) ↔ ∃ d, learnsAction π F x w d := by
  rw [decision_success_iff, compatible_iff_learns]

/-- If no single action is optimal on a positive-probability
overlap, the limiting value gap is strictly positive. -/
theorem recordLoss_pos_iff :
    0 < recordLoss π F x w ↔ ¬ compatible π F x w := by
  rw [← recordLoss_zero_iff]
  exact (recordLoss_nonneg _ _ _ _).lt_iff_ne.trans ne_comm

end Rati.SLT.DiscountProbe.ProbePlan
