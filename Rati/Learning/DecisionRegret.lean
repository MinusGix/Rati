/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ReadoutApproximation
import Rati.Learning.Gains

/-!
# A decision test at the posteriors of a reference experiment

Write the value lost under any randomized readout and decision
rule as the mean regret at the original posteriors. Unused
outputs of the reference have weight zero.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]

def reward (p : ProbDist Θ ℝ) (u : Θ → A → ℝ) (a : A) :=
  p.expect fun θ => u θ a

def regret (p : ProbDist Θ ℝ) (u : Θ → A → ℝ) (a : A) :=
  finMax (reward p u) - reward p u a

theorem regret_nonneg (p : ProbDist Θ ℝ) (u : Θ → A → ℝ) (a : A) :
    0 ≤ regret p u a := sub_nonneg.mpr (le_finMax _ _)

theorem best (p : ProbDist Θ ℝ) (u : Θ → A → ℝ) : ∃ a, regret p u a = 0 := by
  obtain ⟨a,e⟩ := finMax_exists (reward p u)
  exact ⟨a,sub_eq_zero.mpr e⟩

theorem regret_le_one (p : ProbDist Θ ℝ) {u : Θ → A → ℝ} (h : UnitPayoff u) (a : A) :
    regret p u a ≤ 1 := by
  have l : 0 ≤ reward p u a := (p.expect_const 0).symm.trans_le
    (p.expect_mono fun θ => (h θ a).1)
  have r : finMax (reward p u) ≤ 1 := finMax_le_iff.mpr fun b =>
    (p.expect_mono fun θ => (h θ b).2).trans_eq (p.expect_const 1)
  exact (sub_le_self _ l).trans r

variable (B : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (u : Θ → A → ℝ)

/-- No optimal action can be shared by two distinct posteriors. -/
def Separates : Prop :=
  ∀ y z, 0 < B.marginal π y → 0 < B.marginal π z → ∀ a,
    regret (B.reversal π y) u a = 0 → regret (B.reversal π z) u a = 0 →
      B.reversal π y = B.reversal π z

/-- A lower bound on the loss from any suboptimal action. -/
def Margin (d : ℝ) : Prop :=
  ∀ y, 0 < B.marginal π y → ∀ a,
    regret (B.reversal π y) u a = 0 ∨ d ≤ regret (B.reversal π y) u a

theorem margin_exists [Nonempty Y] : ∃ d, 0 < d ∧ Margin B π u d := by
  classical
  let loss := fun w : Y × A => regret (B.reversal π w.1) u w.2
  let v := fun w => if loss w = 0 then 1 else loss w
  obtain ⟨w,e⟩ := finMin_exists v
  refine ⟨finMin v,?_,fun y _ a => ?_⟩
  · rw [e]
    unfold v
    split
    · exact zero_lt_one
    next h => exact lt_of_le_of_ne (regret_nonneg _ _ _) (Ne.symm h)
  by_cases h : loss (y,a) = 0
  · exact Or.inl h
  exact Or.inr ((finMin_le v (y,a)).trans_eq (ite_eq_right h))

omit [Nonempty A] [Fintype A] in
theorem column (y : Y) (a : A) :
    (∑ θ, B θ y * weighted π u θ a) =
      B.marginal π y * reward (B.reversal π y) u a := by
  rw [reward,ProbDist.expect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← mul_assoc,reversal_bayes,weighted]
  ring

theorem value :
    B.bayesValue π u = (B.marginal π).expect fun y => finMax (reward (B.reversal π y) u) := by
  rw [bayesValue,optimum_sum,ProbDist.expect]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [column,finMax_mul_nonneg ((B.marginal π).nonneg y)]

omit [Nonempty A] [Fintype A] in
theorem readout_payoff (G : Channel Y Z ℝ) (f : Z → A) :
    (G.comp B).payoff (weighted π u) f =
      (B.marginal π).expect fun y =>
        (G y).expect fun z => reward (B.reversal π y) u (f z) := by
  simp only [payoff,score,ProbDist.expect,comp_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_left_comm (B.marginal π y),← column,Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => by ring

theorem loss (G : Channel Y Z ℝ) (f : Z → A) :
    B.bayesValue π u - (G.comp B).payoff (weighted π u) f =
      (B.marginal π).expect fun y =>
        (G y).expect fun z => regret (B.reversal π y) u (f z) := by
  rw [value,readout_payoff,← ProbDist.expect_sub]
  apply ProbDist.expect_congr
  intro y
  simp only [regret,ProbDist.expect_sub,ProbDist.expect_const]

theorem deterministic_loss (f : Y → A) :
    B.bayesValue π u - B.payoff (weighted π u) f =
      (B.marginal π).expect fun y => regret (B.reversal π y) u (f y) := by
  classical
  have h := loss B π u Channel.id f
  rw [id_comp] at h
  simpa only [show ∀ y : Y, (Channel.id : Channel Y Y ℝ) y =
    ProbDist.dirac y from fun _ => rfl,ProbDist.expect_dirac] using h

end Rati.Learning.Channel.DecisionTest
