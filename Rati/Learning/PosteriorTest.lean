/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DecisionRegret

/-!
# One action per distinct posterior

Score an announced posterior with the bounded quadratic (Brier)
score. The optimal action is unique. Only posteriors of observations
with positive mass occur in the menu.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math

variable {Θ Y A : Type*} [Fintype Θ] [Fintype Y] [Fintype A] [Nonempty A]
    (B : Channel Θ Y ℝ) (π : ProbDist Θ ℝ)

/-- Ignore impossible outputs and combine equal posteriors. -/
def Answers := {p : ProbDist Θ ℝ // ∃ y, 0 < B.marginal π y ∧ B.reversal π y = p}

namespace Answers

def prob (a : Answers B π) : ProbDist Θ ℝ := a.val

theorem represented (a : Answers B π) :
    ∃ y, 0 < B.marginal π y ∧ B.reversal π y = prob B π a := a.property

theorem injective : Function.Injective (prob B π) := by
  intro a b e
  exact Subtype.ext e

instance : Fintype (Answers B π) := by
  choose f _ e using represented B π
  have u : Function.Injective f := fun a b h =>
    injective B π ((e a).symm.trans ((congrArg _ h).trans (e b)))
  exact Fintype.ofInjective f u

instance : Nonempty (Answers B π) := by
  obtain ⟨y,_,w⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((B.marginal π).sum_eq_one.trans_ne one_ne_zero)
  exact ⟨⟨_,y,lt_of_le_of_ne ((B.marginal π).nonneg y) (Ne.symm w),rfl⟩⟩

end Answers

def quadratic (θ : Θ) (q : ProbDist Θ ℝ) := q θ + (1 - ∑ x, (q x)^2) / 2

theorem quadratic_unit : UnitPayoff (quadratic (Θ := Θ)) := by
  intro θ q
  have l : ∑ x, (q x)^2 ≤ 1 :=
    (Finset.sum_le_sum (g := q.prob) fun i _ => by
      rw [sq]
      exact mul_le_of_le_one_right (q.nonneg i) (q.le_one i)).trans_eq q.sum_eq_one
  have r : (q θ)^2 ≤ ∑ x, (q x)^2 :=
    Finset.single_le_sum (f := fun i => (q i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ θ)
  unfold quadratic
  exact ⟨by linarith only [l,q.nonneg θ],by linarith only [r,sq_nonneg (1 - q θ)]⟩

theorem quadratic_gap (p q : ProbDist Θ ℝ) :
    reward p quadratic p - reward p quadratic q = (∑ x, (p x - q x)^2) / 2 := by
  have e (v : ProbDist Θ ℝ) : reward p quadratic v =
      (∑ x, p x * v x) + (1 - ∑ x, (v x)^2) / 2 := by
    rw [reward]
    simp only [quadratic,ProbDist.expect_add,ProbDist.expect_const]
    rfl
  rw [e,e]
  have w : (∑ x, (p x - q x)^2) = (∑ x, (p x)^2) - 2 * (∑ x, p x * q x) +
      ∑ x, (q x)^2 := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [w]
  simp only [sq]
  ring

def forecast (θ : Θ) (a : Answers B π) := quadratic θ (Answers.prob B π a)

theorem forecast_unit : UnitPayoff (forecast B π) :=
  fun θ a => quadratic_unit θ (Answers.prob B π a)

theorem forecast_regret {y : Y} (m : 0 < B.marginal π y) (a : Answers B π) :
    regret (B.reversal π y) (forecast B π) a =
      (∑ x, (B.reversal π y x - Answers.prob B π a x)^2) / 2 := by
  let p := B.reversal π y
  let b : Answers B π := ⟨p,y,m,rfl⟩
  have t : finMax (reward p (forecast B π)) = reward p quadratic p := by
    refine le_antisymm (finMax_le_iff.mpr fun c => ?_) (le_finMax (reward p (forecast B π)) b)
    apply sub_nonneg.mp
    change 0 ≤ reward p quadratic p - reward p quadratic (Answers.prob B π c)
    rw [quadratic_gap]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two
  rw [regret,t]
  exact quadratic_gap p (Answers.prob B π a)

theorem forecast_best {y : Y} (m : 0 < B.marginal π y) (a : Answers B π) :
    regret (B.reversal π y) (forecast B π) a = 0 ↔ B.reversal π y = Answers.prob B π a := by
  rw [forecast_regret B π m]
  constructor
  · intro h
    ext θ
    have v := Finset.single_le_sum (f := fun i => (B.reversal π y i - Answers.prob B π a i)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ θ)
    nlinarith only [h,v]
  intro e
  simp [e]

theorem forecast_separates : Separates B π (forecast B π) :=
  fun _ _ l r a u v =>
    ((forecast_best B π l a).mp u).trans ((forecast_best B π r a).mp v).symm

variable {B π}

theorem Separates.card {u : Θ → A → ℝ} (s : Separates B π u) :
    Fintype.card (Answers B π) ≤ Fintype.card A := by
  choose y p e using Answers.represented B π
  choose a h using fun b => best (B.reversal π (y b)) u
  apply Fintype.card_le_of_injective a
  intro b c q
  apply Answers.injective B π
  rw [← e b,← e c]
  exact s _ _ (p b) (p c) _ (h b) (by rw [q]; exact h c)

end Rati.Learning.Channel.DecisionTest
