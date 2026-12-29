/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.FlipFair
import RatiSLT.FollowupProbe

/-!
# The exact effect of changing one action

If the intervention leaves the subsequent probe settings unchanged,
changing one sign shifts log likelihood by exactly twice the signed
half log odds at that time. The statement holds on every longer record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open Channel
open scoped Topology

variable {k m n : ℕ} {s : Stream}

theorem toggle_history (h : k ≤ m) (s : Stream) :
    history coord k (toggle m s) = history coord k s := by
  funext i
  simp only [history, coord, toggle, ite_eq_right (i.isLt.trans_le h).ne]

def setting (H : ProbePlan) (s : Stream) (n : ℕ) := H.pick n (history coord n s)

theorem fixed_after (H : ProbePlan) (d : ℕ → ℝ) (a : Row k → ℝ) (s : Stream)
    (h : k ≤ m) (i : ℕ) :
    setting (H.followup (fixed d) a) (toggle m s) i =
      setting (H.followup (fixed d) a) s i := by
  unfold setting
  rcases le_total i m with v | v
  · rw [toggle_history v]
  rw [followup_after _ _ _ (h.trans v), followup_after _ _ _ (h.trans v), toggle_history h]
  rfl

theorem log_law_sum (H : ProbePlan) (s : Stream) (n : ℕ) :
    Real.log (H.law 1 n (history coord n s)) =
      ∑ i ∈ Finset.range n, Real.log (choice (setting H s i) (s i)) := by
  rw [law_apply, likelihood, Real.log_prod (fun _ _ => (choice_pos _ _).ne')]
  simp only [mul_one]
  exact Fin.sum_univ_eq_sum_range (fun i => Real.log (choice (setting H s i) (s i))) n

theorem toggle_log_law (H : ProbePlan) (h : ∀ i, setting H (toggle m s) i = setting H s i)
    (a : m < n) :
    Real.log (H.law 1 n (history coord n (toggle m s))) -
      Real.log (H.law 1 n (history coord n s)) = -2 * sign (s m) * setting H s m := by
  rw [log_law_sum, log_law_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr a)]
  · rw [h, toggle, ite_eq_left rfl]
    have w (u : ℝ) (b) := log_ratio u b
    simp only [Real.log_div (choice_pos _ _).ne' (choice_pos _ _).ne'] at w
    simp only [choice_zero, ProbDist.uniform_apply] at w
    have b := w (setting H s m) (!(s m))
    have c := w (setting H s m) (s m)
    have e : sign (!(s m)) = - sign (s m) := by cases s m <;> norm_num [sign]
    rw [e] at b
    linarith only [b, c]
  intro i _ v
  rw [h, toggle, ite_eq_right v, sub_self]

end Rati.SLT.DiscountProbe.ProbePlan
