/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Randomization

/-!
# Comparison by bounded statistical decision problems
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math Set

variable {Θ Y Z A : Type*} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {ε : ℝ}

/-- A utility in [0,1] on states and actions, weighted by a prior. -/
def weighted (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) (x : Θ) (a : A) := π x * u x a

def UnitPayoff (u : Θ → A → ℝ) := ∀ x a, u x a ∈ Icc 0 1

theorem spread_nonneg [Nonempty A] (u : Θ → A → ℝ) : 0 ≤ spread u :=
  Finset.sum_nonneg fun x _ => sub_nonneg.mpr (finMin_le_finMax (u x))

theorem spread_weighted [Nonempty A] (π : ProbDist Θ ℝ) {u : Θ → A → ℝ} (h : UnitPayoff u) :
    spread (weighted π u) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum (g := π.prob) fun x _ => ?_) π.sum_eq_one.le
  have b := (le_finMin_iff (f := weighted π u x)).mpr fun a =>
    mul_nonneg (π.nonneg x) (h x a).1
  exact (sub_le_self _ b).trans (finMax_le_iff.mpr fun a =>
    mul_le_of_le_one_right (π.nonneg x) (h x a).2)

/-- Bayes value of the best rule after observing the channel. -/
def bayesValue [Nonempty A] (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) :=
  K.optimum (weighted π u)

theorem Simulates.bayes [Nonempty A] (p : 0 ≤ ε) (h : K.Simulates L ε)
    (π : ProbDist Θ ℝ) {u : Θ → A → ℝ} (b : UnitPayoff u) :
    L.bayesValue π u ≤ K.bayesValue π u + ε :=
  (h.optimum_le _).trans
    (add_le_add_right (mul_le_of_le_one_right p (spread_weighted π b)) _)

theorem row_affine [Nonempty A] (K : Channel Θ Y ℝ) {u v : Θ → A → ℝ}
    (c : Θ → ℝ) {s : ℝ} (p : 0 ≤ s) (e : ∀ x a, u x a = c x + s * v x a) :
    K.optimum u = (∑ x, c x) + s * K.optimum v := by
  classical
  have h (d : Y → A) : K.payoff u d = (∑ x, c x) + s * K.payoff v d := by
    simp only [payoff,score,ProbDist.expect,e,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]
    simp [Finset.mul_sum,mul_left_comm]
  apply le_antisymm
  · refine finMax_le_iff.mpr fun d => ?_
    rw [h]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (le_finMax _ d) p) _
  obtain ⟨d,b⟩ := finMax_exists (K.payoff v)
  exact (congrArg (fun t => (∑ x, c x) + s * t) b).trans_le ((h d).symm.trans_le
    (le_finMax (K.payoff u) d))

/-- Remove row constants and put each row's range into the prior.
Constant rows use zero weight. -/
theorem normalize [Nonempty Θ] [Nonempty A] (u : Θ → A → ℝ) :
    ∃ (π : ProbDist Θ ℝ) (v : Θ → A → ℝ), UnitPayoff v ∧
      ∀ x a, u x a = finMin (u x) + spread u * weighted π v x a := by
  let w (x : Θ) := finMax (u x) - finMin (u x)
  have b (x) : 0 ≤ w x := sub_nonneg.mpr (finMin_le_finMax (u x))
  obtain ⟨π,k⟩ : ∃ π : ProbDist Θ ℝ, ∀ x, spread u * π x = w x := by
    rcases (spread_nonneg u).eq_or_lt with e|p
    · refine ⟨ProbDist.uniform,fun x => ?_⟩
      rw [← e,zero_mul]
      exact (b x).antisymm ((Finset.single_le_sum (f := w)
        (fun i _ => b i) (Finset.mem_univ x)).trans_eq e.symm)
    change 0 < ∑ i, w i at p
    exact ⟨ProbDist.ofNonnegWeights w b p,fun x => mul_div_cancel₀ (w x) p.ne'⟩
  let v (x : Θ) (a : A) := (u x a - finMin (u x)) / w x
  have z (x a) : u x a - finMin (u x) ∈ Icc 0 (w x) :=
    ⟨sub_nonneg.mpr (finMin_le _ a),sub_le_sub_right (le_finMax (u x) a) _⟩
  refine ⟨π,v,fun x a => ?_,fun x a => ?_⟩
  · exact ⟨div_nonneg (z x a).1 (b x),div_le_one_of_le₀ (z x a).2 (b x)⟩
  rw [weighted,← mul_assoc,k]
  rcases (b x).eq_or_lt with e|p
  · have r := (z x a).2.trans_eq e.symm
    rw [← e,zero_mul,add_zero]
    exact le_antisymm (sub_nonpos.mp r) (finMin_le _ _)
  rw [show w x * v x a = u x a - finMin (u x) from
    mul_div_cancel₀ (u x a - finMin (u x)) p.ne']
  ring

/-- The finite randomization criterion. The smallest uniform simulation
error is precisely the tolerance required to transfer every bounded
decision problem. It suffices to test as many actions as L has outputs. -/
theorem bayes_iff [Nonempty Θ] [Nonempty Z] (p : 0 ≤ ε) :
    K.Simulates L ε ↔ ∀ (π : ProbDist Θ ℝ) (u : Θ → Z → ℝ), UnitPayoff u →
      L.bayesValue π u ≤ K.bayesValue π u + ε := by
  refine ⟨fun h π _ b => h.bayes p π b,fun f => (optimum_iff p).mpr fun u => ?_⟩
  obtain ⟨π,v,b,h⟩ := normalize u
  have r := spread_nonneg u
  rw [row_affine L _ r h,row_affine K _ r h,add_assoc]
  exact add_le_add_right
    ((mul_le_mul_of_nonneg_left (f π v b) r).trans_eq (by
      rw [mul_add,mul_comm _ ε]; rfl)) _

theorem blackwell_bayes_iff [Nonempty Θ] [Nonempty Z] :
    K.BlackwellDominates L ↔ ∀ (π : ProbDist Θ ℝ) (u : Θ → Z → ℝ), UnitPayoff u →
      L.bayesValue π u ≤ K.bayesValue π u := by
  rw [← simulates_zero,bayes_iff le_rfl]
  simp only [add_zero]

end Rati.Learning.Channel
