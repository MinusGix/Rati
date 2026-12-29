/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ResidualTests
import Rati.Learning.DecisionTransfer

/-!
# A single bounded task for extra information

For a complete experiment, combine the independent binary bets
into one decision. Declining every offer is optimal under the
reference. The observer of a rival may accept one offer. Positive
value witnesses extra information and bounds its worst advantage.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math

variable {Θ Y Z A : Type} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]
    (B : Channel Θ Y ℝ) (K : Channel Θ Z ℝ)

def offer (u : Θ → ((Θ → ℝ) →ₗ[ℝ] ℝ)) (θ : Θ) : Option Θ → ℝ
  | none => 0
  | some i => bet (u i) θ true

variable (u : Θ → ((Θ → ℝ) →ₗ[ℝ] ℝ))

theorem decline : 0 ≤ K.optimum (offer u) := by
  simpa [payoff,score,offer,ProbDist.expect] using
    payoff_le_optimum K (offer u) (fun _ => none)

theorem offer_le (i : Θ) : K.optimum (bet (u i)) ≤ K.optimum (offer u) := by
  classical
  apply finMax_le_iff.mpr
  intro d
  let r (z) := if d z then some i else none
  apply le_trans _ (payoff_le_optimum K (offer u) r)
  apply le_of_eq
  apply congrArg K.score
  funext θ z
  cases h : d z <;> simp [r,h,offer,bet]

theorem no_offer (a : ∀ i, B.optimum (bet (u i)) = 0) : B.optimum (offer u) = 0 := by
  classical
  refine le_antisymm ?_ (decline _ _)
  rw [optimum_sum]
  refine Finset.sum_nonpos fun y _ => finMax_le_iff.mpr fun d => ?_
  cases d with
  | none => simp [offer]
  | some i =>
    have t := (payoff_le_optimum B (bet (u i)) (fun z => decide (z = y))).trans_eq (a i)
    simpa [payoff,score,ProbDist.expect,bet,offer,mul_ite] using t

variable [Nonempty Θ] {π : ProbDist Θ ℝ}

/-- Shift each row and scale the whole table. One prescribed
full-support prior works for all competitors. -/
theorem at_prior (v : Θ → A → ℝ) (p : ∀ θ, 0 < π θ) :
    ∃ w : Θ → A → ℝ, UnitPayoff w ∧ ∃ d : ℝ, 0 < d ∧
      ∀ {D : Type} [Fintype D] (L : Channel Θ D ℝ),
        L.optimum v = (∑ θ, finMin (v θ)) + d * L.bayesValue π w := by
  let d := (1 + spread v) / finMin π.prob
  have h := min_prior_pos p
  have hd : 0 < d := div_pos (add_pos_of_pos_of_nonneg zero_lt_one (spread_nonneg v)) h
  have r (θ a) : v θ a - finMin (v θ) ∈ Icc 0 (d * π θ) := by
    refine ⟨sub_nonneg.mpr (finMin_le _ a),?_⟩
    have t : finMax (v θ) - finMin (v θ) ≤ spread v :=
      Finset.single_le_sum (f := fun i => finMax (v i) - finMin (v i))
        (fun i _ => sub_nonneg.mpr (finMin_le_finMax _)) (Finset.mem_univ θ)
    have e : d * finMin π.prob = 1 + spread v := div_mul_cancel₀ _ h.ne'
    have b := mul_le_mul_of_nonneg_left (finMin_le π.prob θ) hd.le
    linarith only [e,t,b,le_finMax (v θ) a]
  obtain ⟨w,b,e⟩ := test_rows (w := fun θ => d * π θ)
    (u := fun θ a => v θ a - finMin (v θ)) (fun θ => mul_pos hd (p θ) |>.le) r
  refine ⟨w,fun θ i => ⟨b.1 θ i,b.2 θ i⟩,d,hd,fun L => ?_⟩
  apply row_affine L _ hd.le
  intro θ a
  rw [weighted,← mul_assoc,e]
  ring

variable {B}

theorem extra_test (a : B.Complete) (p : ∀ θ, 0 < π θ) :
    ∃ w : Θ → Option Θ → ℝ, UnitPayoff w ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {D : Type} [Fintype D] [Nonempty D] (L : Channel Θ D ℝ),
        B.deficiency L ≤ C * (L.bayesValue π w - B.bayesValue π w) := by
  obtain ⟨v,b,t⟩ := a.state_bets
  obtain ⟨w,u,d,h,e⟩ := at_prior (offer v) p
  refine ⟨w,u,2*d,mul_pos two_pos h,fun L => ?_⟩
  have m := simulates_iff_deficiency.mp (t L (decline L v) (offer_le L v))
  linarith only [m,e L,e B,no_offer B v b]

end Rati.Learning.Channel.DecisionTest
