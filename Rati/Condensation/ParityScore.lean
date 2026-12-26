/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCovariance

/-!
# Recover both partitions by maximizing signed covariance
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}

abbrev Rule (X : Type) := Bool → X → Bool

def applyRule (a : Rule X) (x : Bool → E → X) (w : E) :=
  (a false (x false w),a true (x true w))

/-- Local bit maps on the observed alphabet, extended arbitrarily
outside the support. No surjectivity convention is needed. -/
def labels (x : Bool → E → X) (b : E → Bool × Bool) : Rule X :=
  fun i => Function.extend (x i) (Words.read i ∘ b) (fun _ => false)

theorem labels_spec (e : Experiment n μ x b) : applyRule (labels x b) x = b := by
  funext w
  exact Prod.ext (congrFun ((e.reads false).extend_comp (fun _ => false)) w)
    (congrFun ((e.reads true).extend_comp (fun _ => false)) w)

private theorem agree (a : Rule X) (i : Bool) :
    agreement μ x b i (NoisyParity.sign ∘ a i) = 1 - 2 * err μ b (applyRule a x) i := by
  have step (u v) : NoisyParity.sign v * NoisyParity.sign u = 1 - 2 * miss u v := by
    cases u <;> cases v <;> norm_num [NoisyParity.sign,miss]
  rw [err,← ProbDist.expect_const_mul,← μ.p.expect_const 1,← ProbDist.expect_sub]
  apply ProbDist.expect_congr
  intro w
  cases i
  · exact step (b w).1 (a false (x false w))
  exact step (b w).2 (a true (x true w))

variable [Fintype X]

/-- The estimator can use any table, including one with missing cells. -/
def score (P : ProbDist (X × X) ℝ) (a : Rule X) :=
  let f := fun z : X × X => NoisyParity.sign (a false z.1)
  let g := fun z : X × X => NoisyParity.sign (a true z.2)
  P.expect (fun z => f z * g z) - P.expect f * P.expect g

open Classical in
/-- Distribution of the two reports. -/
def observed (μ : Law E) (x : Bool → E → X) :=
  μ.p.map (reports x)

/-- The score gap equals twice the correlation times the wrong sign
probability, evaluated on independent draws of a row and column. -/
theorem score_eq (e : Experiment n μ x b) (a : Rule X) :
    score (observed μ x) a = (1 - 2 * n.p) * (1 - 2 * mismatch μ b (applyRule a x)) := by
  simp only [score,observed,ProbDist.expect_map]
  have eq := rank_one e (NoisyParity.sign ∘ a false) (NoisyParity.sign ∘ a true)
  rw [agree,agree] at eq
  rw [mismatch_eq]
  exact eq.trans (by ring)

theorem hit (e : Experiment n μ x b) :
    score (observed μ x) (labels x b) = 1 - 2 * n.p := by
  rw [score_eq e,labels_spec e]
  simp [mismatch,miss]

theorem gap (e : Experiment n μ x b) (a : Rule X) :
    ∃ k, (1 - 2 * n.p) * errors μ b (orientBy k ∘ applyRule a x) ≤
      1 - 2 * n.p - score (observed μ x) a := by
  obtain ⟨k,_,h⟩ := align μ b (applyRule a x)
  refine ⟨k,?_⟩
  rw [score_eq e]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - 2 * n.p by linarith [n.small])]

theorem upper (e : Experiment n μ x b) (a : Rule X) :
    score (observed μ x) a ≤ 1 - 2 * n.p := by
  rw [score_eq e]
  have pos : 0 ≤ mismatch μ b (applyRule a x) := by
    unfold mismatch
    rw [← μ.p.expect_const 0]
    apply μ.p.expect_mono
    intro w
    rw [← μ.p.expect_const 0]
    exact μ.p.expect_mono fun v => by unfold miss; split <;> norm_num
  exact mul_le_of_le_one_right (by linarith [n.small]) (by linarith only [pos])

end Rati.Condensation.NoisyParity.Refined.Fit
