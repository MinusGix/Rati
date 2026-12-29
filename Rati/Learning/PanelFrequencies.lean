/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PanelQuestions

/-!
# Reading a probability table from one-bit reports

For each record, count yes answers only among people assigned
to that record. These estimates of the different entries need
not sum to one. Their simultaneous error still has an exponential
bound, with the number of repeats per question as sample size.
-/

noncomputable section
namespace Rati.Learning.Panel.OneBit
open Filter Set Classification
open scoped Topology

variable {Θ : Type*} {E : ℕ → Type*} [∀ n, Fintype (E n)] {k L N : ℕ}

/-- L answers to each question. The estimates are separate sample means. -/
def frequencies (u : cost E k L ≤ N) (bits : Fin N → Bool) (y : E k) :=
  (L : ℝ)⁻¹ * ∑ j : Fin L, if bits (group y u j) then (1 : ℝ) else 0

variable [∀ n, DecidableEq (E n)] (P : Design Θ E) {n : ℕ}

theorem frequencies_eq [NeZero L] (h : k ≤ n) (u : cost E k L ≤ N)
    (w : Fin N → E n) (y : E k) :
    frequencies u (messages P w) y =
      (ProbDist.empirical (P.take h ∘ (w ∘ group y u))).expect
        (fun z => if z = y then 1 else 0) := by
  rw [frequencies, ProbDist.empirical_expect]
  simp only [messages_group P w h u, decide_eq_true_eq, Function.comp_apply]

theorem entry_tail [NeZero L] (x : Θ) (h : k ≤ n) (u : cost E k L ≤ N) (y : E k)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ((P.law n x).iid N).chance
        (fun w => r ≤ |frequencies u (messages P w) y - P.law k x y|) ≤
      2 * Real.exp (-L * r ^ 2 / 4) := by
  have e := (P.law k x).mean_tail L (f := fun z => if z = y then 1 else 0)
    (fun _ => by split <;> norm_num) ⟨hr.1.le, hr.2⟩
  have p : (P.law k x).expect (fun z => if z = y then 1 else 0) = P.law k x y := by
    simp [ProbDist.expect]
  rw [p, ← P.truncate h x, ProbDist.iid_map_chance,
    ProbDist.iid_select_chance _ (group y u), P.truncate h x] at e
  simp_rw [frequencies_eq P h u]
  exact e

/-- One-bit simultaneous confidence for all prefixes of the chosen length. -/
theorem tail [NeZero L] (x : Θ) (h : k ≤ n) (u : cost E k L ≤ N)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    ((P.law n x).iid N).chance
        (fun w => r ≤ dist (frequencies u (messages P w)) (P.law k x).prob) ≤
      errorBound (E k) L r := by
  let bad (y : E k) (w : Fin N → E n) :=
    r ≤ |frequencies u (messages P w) y - P.law k x y|
  refine le_trans ?_ ((((P.law n x).iid N).chance_union bad).trans ?_)
  · apply ProbDist.chance_mono
    intro w hw
    by_contra! g
    refine (not_lt.mpr hw) ((dist_pi_lt_iff hr.1).mpr fun y => ?_)
    rw [Real.dist_eq]
    exact lt_of_not_ge (g y)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun y _ => entry_tail P x h u y hr)).trans ?_
  simp [errorBound]

end Rati.Learning.Panel.OneBit
