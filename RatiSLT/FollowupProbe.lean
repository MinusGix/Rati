/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalDecisions

/-! # A follow-up signal selected after a finite prefix

At the first k steps the logit process can be arbitrary. Thereafter
a common feedback plan probes a signal selected by the prefix. For
two hypotheses that select the same signal the likelihood ratio
freezes. Otherwise the common plan decides whether they separate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {s : Stream} {d e : Row k → ℝ}

/-- Use signal 1 with this plan. The initial plan supplies the
actual half log odds for the first k observations. -/
def followup (H J : ProbePlan) (d : Row k → ℝ) : ProbePlan where
  pick n a := if h : k ≤ n then J.pick n a * d (initial h a) else H.pick n a

theorem followup_before (H J : ProbePlan) (d : Row k → ℝ) (hn : n < k) (a : Row n) :
    (H.followup J d).pick n a = H.pick n a := by
  simp only [followup, dite_eq_right hn.not_ge]

theorem followup_after (H J : ProbePlan) (d : Row k → ℝ) (hn : k ≤ n) (s : Stream) :
    (H.followup J d).pick n (history coord n s) =
      J.pick n (history coord n s) * d (history coord k s) := by
  simp only [followup, dite_eq_left hn]
  rfl

theorem followup_law (H J : ProbePlan) (d : Row k → ℝ) (a : Row k) :
    (H.followup J d).law 1 k a = H.law 1 k a := by
  rw [law_apply, law_apply]
  have he : (H.followup J d).probes a = H.probes a :=
    funext fun i => H.followup_before J d i.isLt _
  rw [he]

theorem followup_vanishes (H J : ProbePlan) (d : Row k → ℝ) (s : Stream)
    (h : Tendsto (fun i => J.pick i (history coord i s)) atTop (𝓝 0)) :
    Tendsto (fun i => (H.followup J d).pick i (history coord i s)) atTop (𝓝 0) := by
  have he := h.mul_const (d (history coord k s))
  rw [zero_mul] at he
  exact he.congr' ((eventually_ge_atTop k).mono fun _ hn => (H.followup_after J d hn s).symm)

theorem followup_prediction (H J : ProbePlan) (d : Row k → ℝ) (hn : k ≤ n) (s : Stream) :
    (H.followup J d).prediction 1 n (history coord n s) =
      J.prediction (d (history coord k s)) n (history coord n s) := by
  rw [prediction, followup_after _ _ _ hn, mul_one]
  rfl

theorem followup_overlap (H V J : ProbePlan) (d e : Row k → ℝ) (s : Stream) :
    s ∈ (H.followup J d).overlapSet 1 (V.followup J e) 1 ↔
      s ∈ J.overlapSet (d (history coord k s)) J (e (history coord k s)) := by
  simp only [overlapSet, mem_ofPred_eq]
  rw [← summable_nat_add_iff k, ← summable_nat_add_iff k
    (f := J.hellinger _ J _ coord s)]
  have he (n : ℕ) :
      (H.followup J d).hellinger 1 (V.followup J e) 1 coord s (n + k) =
        J.hellinger (d (history coord k s)) J (e (history coord k s)) coord s (n + k) := by
    rw [hellinger, followup_prediction _ _ _ (Nat.le_add_left k n),
      followup_prediction _ _ _ (Nat.le_add_left k n)]
    rfl
  simp_rw [he]

theorem followup_grows (H : ProbePlan) (hg : J.FairGrowth) (d : Row k → ℝ) :
    ∀ᵐ s ∂(H.followup J d).actionLaw 1, J.Growing coord s := by
  have ha (a : Row k) := transfer_overlap ((stationary_growth J (d a)).mpr hg)
    (H.followup J d) 1
  filter_upwards [ae_all_iff.mpr ha] with s hs
  apply hs (history coord k s)
  rw [← summable_nat_add_iff k]
  have he (n : ℕ) : (H.followup J d).hellinger 1 J (d (history coord k s)) coord s (n + k) =
      J.hellinger (d (history coord k s)) J (d (history coord k s)) coord s (n + k) := by
    rw [hellinger, followup_prediction _ _ _ (Nat.le_add_left k n)]
    rfl
  simp_rw [he]
  exact (summable_nat_add_iff k).mpr (self_overlap _ _ _)

theorem followup_ratio (H V J : ProbePlan) {d e : Row k → ℝ}
    (he : d (history coord k s) = e (history coord k s)) (hn : k ≤ n) :
    (H.followup J d).likelihoodRatio 1 (V.followup J e) 1 coord s n =
      H.likelihoodRatio 1 V 1 coord s k := by
  induction n, hn using Nat.le_induction with
  | base => rw [likelihoodRatio, followup_law, followup_law]; rfl
  | succ n hn ih =>
    rw [likelihoodRatio, history_succ, law_follow, law_follow,
      followup_after _ _ _ hn, followup_after _ _ _ hn, he,
      mul_div_mul_right _ _ (choice_pos _ _).ne']
    exact ih

end Rati.SLT.DiscountProbe.ProbePlan
