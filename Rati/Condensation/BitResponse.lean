/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitPartition
import Rati.Condensation.BalancedDraw

/-!
# The derivative as a sum of individual responses
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Finset
variable {σ : Law Bool} {n : ℕ} {f : (Fin n → Bool) → Bool}

private def scale (σ : Law Bool) (v : Bool → ℝ) :=
  σ.p true * σ.p false * (v true - v false)

private theorem letter (σ : Law Bool) (v : Bool → ℝ) (b : Bool) :
    σ.p b * (v b - σ.p.expect v) =
      scale σ v * aeval (σ.p true) (derivative (weight b)) := by
  have e := σ.p.sum_eq_one
  rw [Fintype.sum_bool] at e
  rw [scale,ProbDist.expect,Fintype.sum_bool]
  have h : σ.p false = 1 - σ.p true := by linarith only [e]
  cases b <;> simp [weight,h] <;> ring

private theorem word (σ : Law Bool) (v : Bool → ℝ) (w : Fin n → Bool) :
    (σ.iid n).p w * (∑ i, (v (w i) - σ.p.expect v)) =
      scale σ v * aeval (σ.p true) (derivative (∏ i, weight (w i))) := by
  rw [derivative_prod_finset,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [map_mul,map_prod,iid_apply,← prod_erase_mul _ _ (mem_univ i),mul_assoc,letter]
  simp only [weight_prob]
  ring

theorem response_label {D : Type} [DecidableEq D] (σ : Law Bool)
    (f : (Fin n → Bool) → D) (d : D) (v : Bool → ℝ) :
    (∑ i : Fin n, (σ.iid n).p.expect (fun w =>
      hit d (f w) * (v (w i) - σ.p.expect v))) =
      scale σ v * aeval (σ.p true) (derivative (massPoly f d)) := by
  simp only [massPoly, map_sum, Finset.mul_sum, ProbDist.expect]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro w _
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  by_cases e : f w = d
  · simpa only [e,hit,ite_true,one_mul,ProbDist.expect] using word σ v w
  simp [e,hit]

theorem response (σ : Law Bool) (f : (Fin n → Bool) → Bool) (v : Bool → ℝ) :
    (∑ i : Fin n, (σ.iid n).p.expect (fun w =>
      hit true (f w) * (v (w i) - σ.p.expect v))) =
      scale σ v * aeval (σ.p true) (derivative (massPoly f true)) :=
  response_label σ f true v

theorem row_centered {D : Type} [DecidableEq D] {q : ℝ}
    {d : D} {g : (Fin n → Bool) → D}
    (a : aeval (σ.p true) (massPoly g d) = q)
    (b : aeval (σ.p true) (derivative (massPoly g d)) = 0) :
    CountCentered σ (fun w => hit d (g w) - q) := by
  let u (w : Fin n → Bool) := hit d (g w)
  have l : (σ.iid n).p.expect u = q := by
    rw [mass_eval] at a
    refine Eq.trans ?_ a
    apply sum_congr rfl
    intro w _
    by_cases e : g w = d <;> simp [e,u,hit]
  change CountCentered σ (fun w => u w - q)
  refine ⟨by rw [ProbDist.expect_sub,ProbDist.expect_const,l, sub_self],fun v => ?_⟩
  refine Eq.trans ?_ ((response_label σ g d v).trans (by rw [b, mul_zero]))
  apply sum_congr rfl
  intro i _
  have z : (σ.iid n).p.expect (fun w => v (w i)) = σ.p.expect v := (σ.iid_at n i).expect v
  change _ = (σ.iid n).p.expect (fun w => u w * (v (w i) - σ.p.expect v))
  simp only [sub_mul,mul_sub,
    ProbDist.expect_sub,ProbDist.expect_const_mul,ProbDist.expect_mul_const,l,z]

/-- Zero derivative means that every additive count has zero
covariance with the output. Individual coordinates may still matter. -/
theorem balanced (a : aeval (σ.p true) (massPoly f true) = σ.p true)
    (b : aeval (σ.p true) (derivative (massPoly f true)) = 0) :
    BalancedDraw σ σ f := by
  let g (w : Fin n → Bool) := hit true (f w)
  have h : CountCentered σ (fun w => g w - σ.p true) := row_centered a b
  intro d
  cases d
  · have y : (fun w => hit false (f w) - σ.p false) = fun w => -(g w - σ.p true) := by
      have t := σ.p.sum_eq_one
      rw [Fintype.sum_bool] at t
      funext w
      cases e : f w <;> simp [hit,g,e] <;> linarith only [t]
    rw [y]
    have neg (u : (Fin n → Bool) → ℝ) :
        (σ.iid n).p.expect (fun w => -u w) = -(σ.iid n).p.expect u := by
      simp [ProbDist.expect,Finset.sum_neg_distrib]
    exact ⟨by rw [neg,h.mean,neg_zero],fun v => by
      simp only [neg_mul, neg, Finset.sum_neg_distrib, h.total, neg_zero]⟩
  exact h

end Rati.Condensation.Law.BitPoly
