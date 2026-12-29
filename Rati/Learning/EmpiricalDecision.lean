/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.UnitTail
import Rati.Learning.DecisionCertificate

/-!
# One-sided validation of a decision value

A rule chosen in advance supplies a lower bound. An optimum computed
on the validation data supplies an upper bound. The second direction
requires a concentration inequality for just one fixed population
optimizer even if the observation alphabet is very large.
-/

noncomputable section
namespace Rati.Learning.Channel.Validation
open Set Rati.Math ProbDist

variable {Θ Z A : Type} [Fintype Θ] [Fintype Z] [Fintype A] [Nonempty A]
  {N : ℕ} [NeZero N] (π : ProbDist Θ ℝ) (K : Channel Θ Z ℝ)
  (u : Θ → A → ℝ)

/-- Realized reward averaged over labelled data. -/
def average (f : Z → A) (w : Fin N → Θ × Z) :=
  (empirical w).expect fun x => u x.1 (f x.2)

open Classical in
/-- Use the best decoder on this same sample. -/
def best (w : Fin N → Θ × Z) := finMax fun f => average u f w

omit [Fintype A] [Nonempty A] in
theorem reward (f : Z → A) :
    (K.joint π).expect (fun x => u x.1 (f x.2)) = K.payoff (weighted π u) f := by
  simp only [ProbDist.expect, Fintype.sum_prod_type, joint_apply, payoff, score, weighted]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun z _ => ?_
  ring

theorem best_eq (w : Fin N → Θ × Z) :
    best u w = ∑ z, finMax fun a => ∑ θ, empirical w (θ, z) * u θ a := by
  classical
  let s := fun z a => ∑ θ, empirical w (θ, z) * u θ a
  have e (d : Z → A) : average u d w = ∑ z, s z (d z) := by
    rw [average, ProbDist.expect, Fintype.sum_prod_type, Finset.sum_comm]
  apply le_antisymm
  · refine finMax_le_iff.mpr fun d => ?_
    rw [e]
    exact Finset.sum_le_sum fun z _ => le_finMax (s z) (d z)
  choose d h using fun z => finMax_exists (s z)
  exact (Finset.sum_congr rfl fun z _ => h z).trans_le
    ((e d).symm.trans_le (le_finMax (fun f => average u f w) d))

variable {u} (a : UnitPayoff u) {r : ℝ}
include a

/-- A successful held-out decoder certifies a lower bound. -/
theorem lower (N : ℕ) [NeZero N] (f : Z → A) (hr : 0 ≤ r) :
    ((K.joint π).iid N).chance (fun w => K.bayesValue π u + r ≤ average u f w) ≤
      Real.exp (-2 * N * r ^ 2) := by
  refine le_trans ?_ ((K.joint π).unit_upper (f := fun x => u x.1 (f x.2))
    (fun x => a _ _) N hr)
  apply chance_mono
  intro w h
  rw [reward]
  change r ≤ average u f w - _
  exact le_sub_iff_add_le'.mpr
    ((add_le_add_left (payoff_le_optimum K (weighted π u) f) r).trans h)

/-- A low training optimum certifies an upper bound. The unknown
population optimizer is fixed before the data are drawn. -/
theorem upper (N : ℕ) [NeZero N] (hr : 0 ≤ r) :
    ((K.joint π).iid N).chance (fun w => best u w + r ≤ K.bayesValue π u) ≤
      Real.exp (-2 * N * r ^ 2) := by
  classical
  obtain ⟨f, e⟩ := DecisionTest.optimal_rule K π u
  refine le_trans ?_ ((K.joint π).unit_lower (f := fun x => u x.1 (f x.2))
    (fun x => a _ _) N hr)
  apply chance_mono
  intro w h
  rw [reward, ← e]
  exact le_sub_iff_add_le'.mpr
    ((add_le_add_left (le_finMax (fun d => average u d w) f) r).trans h)

end Rati.Learning.Channel.Validation
