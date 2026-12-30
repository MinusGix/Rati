/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EquilibriumDynamics
import Rati.Math.RationalMinimax

/-!
# Exact rational saddles for finite infra-distributions

The pure payoff matrix evaluates each action under each affine measure.
The policy has unit mass, so averaging those entries preserves the affine
offset exactly. Rational minimax then gives a single pair attaining zero
duality gap, complementing the approximate solvers in `EquilibriumDynamics`.
-/

namespace Rati.LogicalInduction.EquilibriumDynamics

open Rati.Math Rati.Cartesian Rati.Cartesian.InfraBayesian
  Rati.LogicalInduction.ReflectiveOracle

variable {A E : Type} [Fintype A] [Nonempty A] [Fintype E]

/-- Against a fixed affine measure, mixing cannot beat the best pure action. -/
theorem aMeasure_eval_mixedPayoff_le_finMax (μ : AMeasure E) (U : A → E → ℚ)
    {σ : A → ℚ} (hσ : IsMixed σ) :
    μ.eval (mixedPayoff U σ) ≤ finMax (fun a => μ.eval (U a)) := by
  rw [aMeasure_eval_mixedPayoff μ U hσ]
  let f := fun a => μ.eval (U a)
  calc
    _ ≤ ∑ a, σ a * finMax f := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (le_finMax f a) (hσ.1 a)
    _ = finMax f := by rw [← Finset.sum_mul, hσ.2, one_mul]

/-- The policy's lower expectation, the best pure reply to Nature's mixture,
and the payoff at the mixed pair coincide. Each player is a best response
to the other and optimizes its own worst-case guarantee. -/
theorem infra_exact_minimax_rat (Θ : InfraDist E) (U : A → E → ℚ) :
    ∃ (σ : A → ℚ) (lam : Θ.Idx → ℚ) (_ : IsMixed σ) (hlam : IsMixed lam),
      let μ := infraMix Θ lam hlam.1
      let v := Θ.eval (mixedPayoff U σ)
      finMax (fun a => μ.eval (U a)) = v ∧ μ.eval (mixedPayoff U σ) = v ∧
      (∀ σ' : A → ℚ, IsMixed σ' →
        μ.eval (mixedPayoff U σ') ≤ v ∧ Θ.eval (mixedPayoff U σ') ≤ v) ∧
      (∀ (lam' : Θ.Idx → ℚ) (hlam' : IsMixed lam'),
        let μ' := infraMix Θ lam' hlam'.1
        v ≤ μ'.eval (mixedPayoff U σ) ∧ v ≤ finMax (fun a => μ'.eval (U a))) := by
  obtain ⟨σ,lam,z,hσ,hlam,lo,hi⟩ := rational_minimax (fun a i => (Θ.val i).eval (U a))
  let μ := infraMix Θ lam hlam.1
  have floor : z ≤ Θ.eval (mixedPayoff U σ) := by
    apply le_finMin_iff.mpr
    intro i
    rw [aMeasure_eval_mixedPayoff _ U hσ]
    exact lo i
  have cap : finMax (fun a => μ.eval (U a)) ≤ z := by
    apply finMax_le_iff.mpr
    intro a
    rw [infraMix_eval]
    exact hi a
  have l := infraEval_le_infraMix Θ hlam (mixedPayoff U σ)
  have r := aMeasure_eval_mixedPayoff_le_finMax μ U hσ
  have eq := (cap.trans floor).antisymm (l.trans r)
  refine ⟨σ, lam, hσ, hlam, eq, (r.trans_eq eq).antisymm l, ?_, ?_⟩
  · intro σ' hσ'
    have h := (aMeasure_eval_mixedPayoff_le_finMax μ U hσ').trans_eq eq
    exact ⟨h, (infraEval_le_infraMix Θ hlam _).trans h⟩
  · intro lam' hlam'
    have h := infraEval_le_infraMix Θ hlam' (mixedPayoff U σ)
    exact ⟨h, h.trans (aMeasure_eval_mixedPayoff_le_finMax _ U hσ)⟩

/-- Under full ignorance the two rational mixtures on the original and
dual Cartesian frames close the randomized Chu minimax gap exactly. -/
theorem chu_exact_minimax_rat {W : Type} (C : CartesianFrame W)
    [Fintype C.Agent] [Nonempty C.Agent] [Fintype C.Env] [Nonempty C.Env] (U : W → ℚ) :
    ∃ (σ : C.Agent → ℚ) (τ : C.Env → ℚ), IsMixed σ ∧ IsMixed τ ∧
      finMax (fun a : C.Agent => ∑ e : C.Env, τ e * U (C.dual.eval e a)) =
      finMin (fun e : C.Env => ∑ a : C.Agent, σ a * U (C.eval a e)) := by
  classical
  obtain ⟨σ,τ,hσ,hτ,eq,_⟩ := infra_exact_minimax_rat (InfraDist.fullIgnorance (E := C.Env))
    (fun a e => U (C.eval a e))
  refine ⟨σ, τ, hσ, hτ, ?_⟩
  rw [InfraDist.eval_fullIgnorance] at eq
  refine Eq.trans (congrArg finMax (funext fun a => ?_)) eq
  rw [infraMix_eval]
  exact Finset.sum_congr rfl fun e _ =>
    congrArg (τ e * ·) (AMeasure.eval_dirac e (fun e' => U (C.eval a e'))).symm

end Rati.LogicalInduction.EquilibriumDynamics
