/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DecisionRegret

/-!
# One separating task controls every bounded task

For a readout of a fixed reference experiment, replace each action
of the test by a best downstream action at the posterior it identifies.
The least nonzero test regret pays for every possible mistake. This
argument applies to a supplied test decoder as well as an optimal one.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math

variable {Θ Y Z A D : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]
    [Fintype D] [Nonempty D] {B : Channel Θ Y ℝ} {K : Channel Θ Z ℝ}
    {π : ProbDist Θ ℝ} {u : Θ → A → ℝ} {v : Θ → D → ℝ} {d c : ℝ}

theorem Separates.actions (h : Separates B π u) (v : Θ → D → ℝ) :
    ∃ r : A → D, ∀ y, 0 < B.marginal π y → ∀ a, regret (B.reversal π y) u a = 0 →
      regret (B.reversal π y) v (r a) = 0 := by
  suffices ∀ a, ∃ b, ∀ y, 0 < B.marginal π y → regret (B.reversal π y) u a = 0 →
      regret (B.reversal π y) v b = 0 by
    choose r e using this
    exact ⟨r,fun y p a => e a y p⟩
  intro a
  by_cases e : ∃ y, 0 < B.marginal π y ∧ regret (B.reversal π y) u a = 0
  · obtain ⟨y,p,m⟩ := e
    obtain ⟨b,q⟩ := best (B.reversal π y) v
    exact ⟨b,fun z l k => by rw [h z y l p a k m,q]⟩
  exact ⟨Classical.arbitrary D,fun y p m => False.elim (e ⟨y,p,m⟩)⟩

theorem Separates.decoders (h : Separates B π u) (hd : 0 < d) (m : Margin B π u d)
    (b : UnitPayoff v) :
    ∃ r : A → D, ∀ (G : Channel Y Z ℝ) (f : Z → A),
      d * (B.bayesValue π v - (G.comp B).payoff (weighted π v) (r ∘ f)) ≤
        B.bayesValue π u - (G.comp B).payoff (weighted π u) f := by
  obtain ⟨r,e⟩ := h.actions v
  refine ⟨r,fun G f => ?_⟩
  rw [loss,loss,← ProbDist.expect_const_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases (B.marginal π).nonneg y |>.eq_or_lt with w|w
  · simp only [← w,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ w.le
  dsimp only
  rw [← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro z
  rcases m y w (f z) with k|k
  · rw [Function.comp_apply,e y w _ k,mul_zero,k]
  exact (mul_le_of_le_one_right hd.le (regret_le_one _ b _)).trans k

theorem Separates.bayes (h : Separates B π u) (hd : 0 < d) (m : Margin B π u d)
    (k : B.BlackwellDominates K) (b : UnitPayoff v) :
    d * (B.bayesValue π v - K.bayesValue π v) ≤ B.bayesValue π u - K.bayesValue π u := by
  classical
  obtain ⟨G,rfl⟩ := k
  obtain ⟨r,e⟩ := h.decoders (Z := Z) hd m b
  obtain ⟨f,q⟩ := finMax_exists ((G.comp B).payoff (weighted π u))
  have l : (G.comp B).payoff (weighted π v) (r ∘ f) ≤ (G.comp B).bayesValue π v :=
    le_finMax ((G.comp B).payoff (weighted π v)) (r ∘ f)
  have w : (G.comp B).bayesValue π u = (G.comp B).payoff (weighted π u) f := q
  rw [w]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left l (B.bayesValue π v)) hd.le).trans (e G f)

omit [Fintype D] [Nonempty D] in
/-- Change the decision prior while keeping the prescribed test
under its original prior. A density ratio replaces the number of states. -/
theorem scale_prior {ρ : ProbDist Θ ℝ} (hc : 0 ≤ c) (p : ∀ θ, c * ρ θ ≤ π θ)
    (b : UnitPayoff v) :
    ∃ w : Θ → D → ℝ, UnitPayoff w ∧ ∀ θ i, weighted π w θ i = c * weighted ρ v θ i := by
  have a (θ i) : c * weighted ρ v θ i ∈ Icc 0 (π θ) := by
    rw [weighted,← mul_assoc]
    have t := mul_nonneg hc (ρ.nonneg θ)
    exact ⟨mul_nonneg t (b θ i).1,(mul_le_of_le_one_right t (b θ i).2).trans (p θ)⟩
  obtain ⟨w,l,e⟩ := test_rows (u := fun θ i => c * weighted ρ v θ i) π.nonneg a
  exact ⟨w,fun θ i => ⟨l.1 θ i,l.2 θ i⟩,e⟩

theorem scale_value {ρ : ProbDist Θ ℝ} (hc : 0 ≤ c) {w : Θ → D → ℝ}
    (e : ∀ θ i, weighted π w θ i = c * weighted ρ v θ i) (B : Channel Θ Y ℝ) :
    B.bayesValue π w = c * B.bayesValue ρ v := by
  have t := row_affine B (u := weighted π w) (v := weighted ρ v)
    (fun _ => 0) hc (fun θ i => by rw [zero_add]; exact e θ i)
  simpa only [Finset.sum_const_zero,zero_add,bayesValue] using t

variable [Nonempty Θ] [Nonempty Y]

theorem Separates.recovery (h : Separates B π u) (hd : 0 < d) (m : Margin B π u d)
    (hc : 0 < c) (p : ∀ θ, c ≤ π θ) (k : B.BlackwellDominates K) :
    d * c * K.deficiency B ≤ B.bayesValue π u - K.bayesValue π u := by
  obtain ⟨ρ,v,b,e⟩ := (worst_problem K B).1
  have l (θ) := (mul_le_of_le_one_right hc.le (ρ.le_one θ)).trans (p θ)
  obtain ⟨w,g,j⟩ := scale_prior hc.le l b
  have r := h.bayes hd m k g
  rw [scale_value hc.le j B,scale_value hc.le j K] at r
  rw [e]
  linarith only [r]

end Rati.Learning.Channel.DecisionTest
