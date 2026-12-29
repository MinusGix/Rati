/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DecisionStability

/-!
# A sharp lower bound on the number of labels for preserving all values

Restrict a task to the actions reachable from the smaller alphabet.
A best restriction exists. If it retains the reference value, the
restricted task is itself a certificate. Otherwise the lost value
bounds both directions of approximate simulation taken together.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math Filter
open scoped Topology

variable {Θ Y Z A : Type} [Fintype Θ] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A] {B : Channel Θ Y ℝ} {π : ProbDist Θ ℝ} {u : Θ → A → ℝ}

def restricted (u : Θ → A → ℝ) (f : Z → A) (θ : Θ) (z : Z) := u θ (f z)

omit [Fintype Θ] [Fintype A] [Fintype Z] [Nonempty A] in
theorem restricted_unit (v : UnitPayoff u) (f : Z → A) : UnitPayoff (restricted u f) :=
  fun i z => v i (f z)

theorem restricted_value [Nonempty Z] (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ)
    (u : Θ → A → ℝ) (f : Z → A) :
    K.bayesValue π (restricted u f) ≤ K.bayesValue π u := by
  classical
  exact finMax_le_iff.mpr fun d => payoff_le_optimum K (weighted π u) (f ∘ d)

theorem Certifies.restrict [Nonempty Z] (h : Certifies B π u) {f : Z → A}
    (e : B.bayesValue π u ≤ B.bayesValue π (restricted u f)) :
    Certifies B π (restricted u f) :=
  fun K k a => h K k (e.trans (a.trans (restricted_value K π u f)))

variable [Nonempty Θ] [Nonempty Y] [Nonempty Z]

/-- A strict positive error floor uniform over *all* experiments on
the small alphabet, including ones unrelated to the reference. -/
theorem Certifies.short (h : Certifies B π u) (v : UnitPayoff u)
    (small : Fintype.card Z < Fintype.card (Answers B π)) :
    ∃ r > 0, ∀ K : Channel Θ Z ℝ, r ≤ B.deficiency K + K.deficiency B := by
  classical
  obtain ⟨f, l⟩ := finMax_exists fun f : Z → A => B.bayesValue π (restricted u f)
  refine ⟨B.bayesValue π u - B.bayesValue π (restricted u f),
    sub_pos.mpr (lt_of_not_ge fun e => small.not_ge (Certifies.card (h.restrict e))), ?_⟩
  intro K
  obtain ⟨g, a⟩ := optimal_rule K π u
  have b : K.bayesValue π u ≤ K.bayesValue π (restricted u g) :=
    a.trans_le (payoff_le_optimum K (weighted π (restricted u g)) (fun z => z))
  have c : B.bayesValue π (restricted u g) ≤ B.bayesValue π (restricted u f) :=
    (le_finMax (fun d : Z → A => B.bayesValue π (restricted u d)) g).trans_eq l
  linarith only [b, c, bayes_le_deficiency K B π v,
    bayes_le_deficiency B K π (restricted_unit v g)]

/-- The limit experiment itself forces a minimum alphabet size.
No relation between successive observations is required. -/
theorem limit_card (K : ℕ → Channel Θ Z ℝ) (a : LimitExperiment K B)
    (p : ∀ θ, 0 < π θ) : Fintype.card (Answers B π) ≤ Fintype.card Z := by
  by_contra! e
  obtain ⟨r, q, h⟩ := Certifies.short (forecast_certifies B p) (forecast_unit B π) e
  have b := a.2.add a.1
  rw [add_zero] at b
  exact q.not_ge (ge_of_tendsto b (Eventually.of_forall fun n => h (K n)))

end Rati.Learning.Channel.DecisionTest
