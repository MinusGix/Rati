/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DecisionAlphabet

/-!
# Exactly how many record labels preserve all decision values?

Choose a single decision problem on the limit experiment and store its
optimal action at the present horizon. When the tested experiment is
finite the resulting alphabet is minimal even among randomized stores.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math Filter
open scoped Topology

variable {Θ Z Y A : Type} [Fintype Θ] [Fintype Z] [Fintype Y]
  [Fintype A] [Nonempty A] [Nonempty Θ] [Nonempty Y] [Nonempty Z]
  {B : Channel Θ Y ℝ} {π : ProbDist Θ ℝ} {u : Θ → A → ℝ}

omit [Nonempty Θ] [Nonempty Y] [Nonempty Z] in
theorem encode [DecidableEq Z] (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ)
    (u : Θ → A → ℝ) (e : A ↪ Z) :
    ∃ d : Y → Z, K.bayesValue π u ≤ ((ofDet d).comp K).bayesValue π u := by
  obtain ⟨f, h⟩ := optimal_rule K π u
  refine ⟨e ∘ f, h.trans_le (le_trans ?_
    (payoff_le_optimum ((ofDet (e ∘ f)).comp K) (weighted π u) (Function.invFun e)))⟩
  rw [det_payoff, ← Function.comp_assoc, (Function.leftInverse_invFun e.injective).id,
    Function.id_comp]

variable {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  {F : ∀ n, Channel Θ (I n) ℝ}

theorem Certifies.encode_limit [DecidableEq Z] (h : Certifies B π u)
    (v : UnitPayoff u) (p : ∀ θ, 0 < π θ) (b : LimitExperiment F B) (e : A ↪ Z) :
    ∃ d : ∀ n, I n → Z, LimitExperiment (fun n => (ofDet (d n)).comp (F n)) B := by
  choose d a using fun n => encode (F n) π u e
  let G := fun n => (ofDet (d n)).comp (F n)
  have l (n) : (F n).BlackwellDominates (G n) := ⟨_, rfl⟩
  have k : Tendsto (fun n => B.deficiency (G n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => deficiency_nonneg)
      (fun n => deficiency_mono (BlackwellDominates.refl B) (l n)) b.2
  refine ⟨d, (Certifies.limit_iff h v p k).mpr ?_⟩
  have r := k.const_add (B.bayesValue π u)
  rw [add_zero] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (b.bayes π v) r a
    (fun n => sub_le_iff_le_add'.mp (bayes_le_deficiency B (G n) π v))

theorem deterministic [DecidableEq Z] (b : LimitExperiment F B) (p : ∀ θ, 0 < π θ)
    (e : Fintype.card (Answers B π) ≤ Fintype.card Z) :
    ∃ d : ∀ n, I n → Z, LimitExperiment (fun n => (ofDet (d n)).comp (F n)) B := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le e
  exact Certifies.encode_limit (forecast_certifies B p) (forecast_unit B π) p b j

theorem storage_iff (b : LimitExperiment F B) (p : ∀ θ, 0 < π θ) :
    (∃ G : ∀ n, Channel (I n) Z ℝ, LimitExperiment (fun n => (G n).comp (F n)) B) ↔
      Fintype.card (Answers B π) ≤ Fintype.card Z := by
  classical
  refine ⟨fun ⟨_, l⟩ => limit_card _ l p, fun e => ?_⟩
  obtain ⟨d, l⟩ := deterministic b p e
  exact ⟨fun n => ofDet (d n), l⟩

end Rati.Learning.Channel.DecisionTest
