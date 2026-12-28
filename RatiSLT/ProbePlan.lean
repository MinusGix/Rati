/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryAnytime
import RatiSLT.Protocol

/-! # Retaining the history of a feedback plan

A single plan determines a coherent family of finite experiments.
On the fair law, the same IID action stream realizes every plan.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

/-- The action at step n is preceded by the choice of a probe from the n
earlier actions. All horizons use the same choices on shared prefixes. -/
structure ProbePlan where
  pick : (n : ℕ) → Row n → ℝ

namespace ProbePlan

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {H : ProbePlan} {u v c : ℝ} {n : ℕ}

def Bounded (H : ProbePlan) := ∀ n a, |H.pick n a| ≤ 1

def fixed (d : ℕ → ℝ) : ProbePlan := ⟨fun n _ => d n⟩

def probes (H : ProbePlan) (a : Row n) (i : Fin n) : ℝ :=
  H.pick i (initial i.isLt.le a)

theorem Bounded.probes_le (h : H.Bounded) (a : Row n) (i : Fin n) : |H.probes a i| ≤ 1 :=
  h _ _

def feedback (H : ProbePlan) (n : ℕ) : FeedbackPlan n Bool ℝ where
  select := H.probes
  causal a b i he := by
    unfold probes
    congr 1
    exact funext fun j => he (Fin.castLE i.isLt.le j) j.isLt

def experiment (H : ProbePlan) (n : ℕ) := Protocol.feedback (H.feedback n)

def law (H : ProbePlan) (u : ℝ) (n : ℕ) := (H.experiment n).law u

theorem law_apply (H : ProbePlan) (u : ℝ) (a : Row n) :
    H.law u n a = likelihood (H.probes a) a u := rfl

theorem law_pos (H : ProbePlan) (u : ℝ) (a : Row n) : 0 < H.law u n a :=
  likelihood_pos (H.probes a) a u

def info (H : ProbePlan) (n : ℕ) (a : Row n) := strength (H.probes a)

def clock (H : ProbePlan) (n : ℕ) (a : Row n) := 2 + H.info n a

def residual (H : ProbePlan) (u : ℝ) (n : ℕ) (a : Row n) :=
  score (H.probes a) u a

theorem clock_ge (H : ProbePlan) (a : Row n) : 2 ≤ H.clock n a :=
  le_add_of_nonneg_right (strength_nonneg _)

theorem probes_follow (H : ProbePlan) (a : Row n) (b : Bool) (i : Fin n) :
    H.probes (follow a b) i.castSucc = H.probes a i := by
  change H.pick i (initial _ (follow a b)) = _
  unfold probes
  congr 1
  funext j
  exact Fin.snoc_castSucc (α := fun _ => Bool) b a (Fin.castLE i.isLt.le j)

theorem probes_last (H : ProbePlan) (a : Row n) (b : Bool) :
    H.probes (follow a b) (Fin.last n) = H.pick n a := by
  change H.pick n (initial _ (follow a b)) = _
  congr 1
  funext j
  exact Fin.snoc_castSucc (α := fun _ => Bool) b a j

theorem law_follow (H : ProbePlan) (u : ℝ) (a : Row n) (b : Bool) :
    H.law u (n + 1) (follow a b) = H.law u n a * choice (H.pick n a * u) b := by
  rw [law_apply, likelihood, Fin.prod_univ_castSucc, probes_last]
  simp only [probes_follow, law_apply, likelihood]
  simp only [follow, Fin.snoc_castSucc, Fin.snoc_last]

theorem coherent (H : ProbePlan) (u : ℝ) : Coherent (fun n a => H.law u n a) := by
  refine ⟨fun _ _ => (H.law_pos _ _).le, fun n a => ?_⟩
  rw [law_follow, law_follow, ← mul_add, ← Fintype.sum_bool (choice _).prob,
    ProbDist.sum_eq_one, mul_one]

theorem clock_follow (H : ProbePlan) (a : Row n) (b : Bool) :
    H.clock (n + 1) (follow a b) = H.clock n a + H.pick n a ^ 2 := by
  rw [clock, info, strength, Fin.sum_univ_castSucc, probes_last]
  simp only [probes_follow, clock, info, strength, add_assoc]

theorem residual_follow (H : ProbePlan) (u : ℝ) (a : Row n) (b : Bool) :
    H.residual u (n + 1) (follow a b) =
      H.residual u n a + scoreTerm (H.pick n a) u b := by
  rw [residual, score, Fin.sum_univ_castSucc, probes_last]
  simp only [probes_follow, residual, score]
  simp only [follow, Fin.snoc_castSucc, Fin.snoc_last]

def Follows (P : Measure Ω) (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) : Prop :=
  ∀ n, MeasurePreserving (history X n) P (H.law u n).toPMF.toMeasure

omit [IsProbabilityMeasure P] in
theorem follows_fixed {d : ℕ → ℝ} (hx : IsProbeSample P d u X) :
    Follows P (fixed d) u X := by
  intro n
  have hh : IsProbeSample P (fun i : Fin n => d i) u (fun i : Fin n => X i) :=
    ⟨fun i => hx.law i, hx.indep.precomp Fin.val_injective⟩
  exact hh.joint_law

omit [IsProbabilityMeasure P] in
theorem follows_fair (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (H : ProbePlan) :
    Follows P H 0 X := by
  intro n
  have hh : H.law 0 n = (fixed (fun _ => 0)).law 0 n := by
    ext
    simp [law_apply, likelihood]
  rw [hh]
  apply follows_fixed (d := fun _ => 0) _ n
  exact ⟨fun i => by rw [mul_zero]; exact hiid.measurePreserving i, hiid.indep⟩

end ProbePlan
end Rati.SLT.DiscountProbe
