/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Cartesian.InfraBayesian
import Rati.LogicalInduction.TrainableInfra
import Rati.LogicalInduction.BanditDefensiveLI

/-!
# Persistent-Parameter Coupled `InfraPOMDP` Learning & Multi-Step `infraUpdate` Dynamic Consistency

This module develops **100% `ℝ`-free** persistent-parameter Knightian learning in finite
`InfraPOMDP`s purely over `ℚ`, uniting state-space augmentation `(Θ × S)`, multi-step `infraUpdate`
dynamic consistency, Knightian Value of Information, and exact counterexample separations against
both memoryless rectangularization and naive credal-Bayes updating:

## Main Results

1. **§1 Persistent-Parameter Coupled `InfraPOMDP` & `(Θ × S)` State-Space Augmentation**:
   * `CoupledInfraPOMDP Θ S A O`: unknown static parameter `θ : Θ` with Knightian prior
     `prior : InfraDist Θ` inducing parameter-dependent transitions `trans θ`, observations
     `obs θ`, and rewards `rew θ`.
   * `CoupledInfraPOMDP.toAugmentedPOMDP`: lifts a `CoupledInfraPOMDP` to an
     `InfraPOMDP (Θ × S) A O` preserving `θ` identically across steps, with monadic initial belief
     `initBelief initS := prior.bind (fun θ => initS.bind (fun s => InfraDist.pure (θ, s)))`.
   * **`augmented_belief_step_eval`**: exact monadic Bellman interchange for stepping augmented
     `(Θ × S)` beliefs via `InfraDist.eval_bind`.
   * **`augmented_state_restores_monad_bellman`**: closed-loop `ObsPolicy` evaluation on
     `toAugmentedPOMDP` equals backward dynamic programming over `(Θ × S)` (directly lifting
     `BanditDefensiveLI.infraPOMDP_obsPolicy_bellman_interchange`), showing that augmenting state
     with the persistent parameter `θ` restores exact monadic dynamic consistency.
   * **`coupled_infraUpdate_chain_exact`** & **`coupled_infraUpdate_chain_dynamic_consistency`**:
     chaining two sequential `infraUpdate` observations `E₁` (with `u_off1`, `Z₁ > 0`) and `E₂`
     (with `u_off2`, `Z₂ > 0`) satisfies exact ex-ante scaling
     `Θ.eval f = (Z₁ * Z₂) * ((Θ.infraUpdate E₁ ...).infraUpdate E₂ ...).eval f` for every payoff
     `f` agreeing with `u_off1` outside `E₁` and with `u_off2` on `E₁ \ E₂`.

2. **§2 Knightian Value of Information & Strict 3-Way Learning Separation**:
   * Defines `openLoopVal`, `closedLoopVal`, `optOpenLoopVal`, `optClosedLoopVal`, and
     rectangularized (memoryless-Murphy) evaluation `rectPolicyVal` / `optRectPolicyVal`.
   * **`infra_value_of_information_nonneg`**: for EVERY finite `CoupledInfraPOMDP` and EVERY
     horizon `H`, every open-loop policy is weakly dominated by `optClosedLoopVal`.
   * **`rectPolicyVal_le_closedLoopVal_of_fullIgnorance`**: under `InfraDist.fullIgnorance`,
     persistent-parameter closed-loop evaluation weakly dominates rectangularized evaluation for
     every policy `π`.
   * **`infra_learning_strictly_beats_rectangular_and_open_loop`**: 2-parameter (`Θ = Bool`),
     3-action (`probe`, `betTrue`, `betFalse`), 2-step Knightian Tiger / Probe-and-Exploit
     problem proving strict 3-way separation: every open-loop policy has value `≤ 0`, every
     rectangularized policy has value `≤ 0`, while persistent-parameter closed-loop probing and
     exploiting achieves exact worst-case value `+1 > 0`.

3. **§3 Naive Credal-Bayes Updating Breaks Multi-Step `InfraPOMDP` Optimality vs. `infraUpdate`**:
   * Lifts `InfraBayesian.credal_bayes_reverses_preference` into a concrete 2-step
     observation-and-choice `CoupledInfraPOMDP` (`credalFailPOMDP`).
   * **`credal_bayes_fails_pomdp_vs_infraUpdate`**: proves that ex-ante `π_good` strictly beats
     `π_bad` (`1/12 < 1/8`), Kosoy's `infraUpdate` preserves the exact strict ranking
     (`1/3 < 1/2`), whereas naive `credalBayesUpdate` reverses the strict ranking (`1/2 < 2/3`),
     causing the credal-Bayes agent to pick the ex-ante strictly suboptimal policy `π_bad`.

4. **§4 Kernel-Verified Concrete Rational Benchmarks**:
   * **`bench_coupled_tiger_learning`**: verifies exact open-loop (`0`), rectangularized (`0`),
     and persistent-parameter closed-loop (`+1`) optimal values on `tigerPOMDP`.
   * **`bench_infraUpdate_2step_chain`**: verifies exact 2-step `infraUpdate` scaling with distinct
     off-event payoffs (`u_off1 = 1`, `u_off2 = 2`) and strict preference preservation even when
     a Murphy hypothesis assigns zero mass to the second observation event!
-/

namespace Rati.LogicalInduction.InfraPOMDPLearning

open scoped BigOperators
open Rati.Math Rati.Cartesian.InfraBayesian Rati.LogicalInduction.BanditDefensiveLI

/-! ## §1 Persistent-Parameter Coupled `InfraPOMDP` & `(Θ × S)` State-Space Augmentation -/

section CoupledInfraPOMDP

/-- A finite persistent-parameter **Coupled Knightian `InfraPOMDP`** over `ℚ`:
an unknown static environment parameter `θ : Θ` (governed by Knightian prior `prior : InfraDist Θ`)
parameterizes the transition kernel `trans θ`, observation kernel `obs θ`, and reward `rew θ`. -/
structure CoupledInfraPOMDP (Θ S A O : Type) [Fintype Θ] [Fintype S] [Fintype O] where
  /-- Knightian prior over the static environment parameter `θ : Θ`. -/
  prior : InfraDist Θ
  /-- Parameter-indexed Knightian transition infra-kernel `trans θ s a : InfraDist S`. -/
  trans : Θ → S → A → InfraDist S
  /-- Every transition `sa`-measure has sub-unit mass `≤ 1`. -/
  trans_mass_le_one : ∀ θ s a (i : (trans θ s a).Idx), ((trans θ s a).val i).mass ≤ 1
  /-- Parameter-indexed Knightian observation infra-kernel `obs θ s : InfraDist O`. -/
  obs : Θ → S → InfraDist O
  /-- Every observation `sa`-measure has sub-unit mass `≤ 1`. -/
  obs_mass_le_one : ∀ θ s (i : (obs θ s).Idx), ((obs θ s).val i).mass ≤ 1
  /-- Parameter-indexed immediate stage reward `rew θ s a`. -/
  rew : Θ → S → A → ℚ
  /-- Rational discount factor `γ ∈ [0, 1)`. -/
  γ : ℚ
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1

variable {Θ S A O : Type} [Fintype Θ] [Fintype S] [Fintype O]

/-- Helper: every Dirac measure in `InfraDist.pure x` has mass `1`. -/
private theorem pure_mass_eq_one {X : Type} [Fintype X] [DecidableEq X]
    (x : X) (i : (InfraDist.pure x).Idx) : ((InfraDist.pure x).val i).mass = 1 := by
  unfold InfraDist.pure InfraDist.singleton AMeasure.mass AMeasure.dirac
  simp

/-- **Augmented-State `InfraPOMDP (Θ × S) A O` (`toAugmentedPOMDP`)**:
embeds the persistent parameter `θ : Θ` into the state `(θ, s)` and preserves `θ` identically
across transitions via `(P.trans p.1 p.2 a).bind (fun s' => InfraDist.pure (p.1, s'))`. -/
def CoupledInfraPOMDP.toAugmentedPOMDP [DecidableEq Θ] [DecidableEq S]
    (P : CoupledInfraPOMDP Θ S A O) : InfraPOMDP (Θ × S) A O where
  trans p a := (P.trans p.1 p.2 a).bind (fun s' => InfraDist.pure (p.1, s'))
  trans_mass_le_one p a idx := by
    change (((P.trans p.1 p.2 a).val idx.1).bind
      (fun s' => (InfraDist.pure (p.1, s')).val (idx.2 s'))).mass ≤ 1
    rw [AMeasure.mass_bind]
    simp_rw [fun s' => pure_mass_eq_one (p.1, s') (idx.2 s'), mul_one]
    exact P.trans_mass_le_one p.1 p.2 a idx.1
  obs p := P.obs p.1 p.2
  obs_mass_le_one p i := P.obs_mass_le_one p.1 p.2 i
  rew p a := P.rew p.1 p.2 a
  γ := P.γ
  γ_nonneg := P.γ_nonneg
  γ_lt_one := P.γ_lt_one

/-- Initial augmented Knightian belief over `(Θ × S)`:
`prior.bind (fun θ => initS.bind (fun s => InfraDist.pure (θ, s)))`. -/
def CoupledInfraPOMDP.initBelief [DecidableEq Θ] [DecidableEq S]
    (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S) : InfraDist (Θ × S) :=
  P.prior.bind (fun θ => initS.bind (fun s => InfraDist.pure (θ, s)))

/-- Exact monadic evaluation of `initBelief`. -/
theorem CoupledInfraPOMDP.initBelief_eval [DecidableEq Θ] [DecidableEq S]
    (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S) (V : Θ × S → ℚ) :
    (P.initBelief initS).eval V = P.prior.eval (fun θ => initS.eval (fun s => V (θ, s))) := by
  unfold CoupledInfraPOMDP.initBelief
  rw [InfraDist.eval_bind]
  congr 1; funext θ
  rw [InfraDist.eval_bind]
  congr 1; funext s
  exact InfraDist.eval_pure (θ, s) V

/-- Exact evaluation of a single augmented transition: `θ` is preserved identically. -/
theorem CoupledInfraPOMDP.toAugmentedPOMDP_trans_eval [DecidableEq Θ] [DecidableEq S]
    (P : CoupledInfraPOMDP Θ S A O) (p : Θ × S) (a : A) (V : Θ × S → ℚ) :
    (P.toAugmentedPOMDP.trans p a).eval V = (P.trans p.1 p.2 a).eval (fun s' => V (p.1, s')) := by
  unfold CoupledInfraPOMDP.toAugmentedPOMDP
  dsimp only
  rw [InfraDist.eval_bind]
  congr 1; funext s'
  exact InfraDist.eval_pure (p.1, s') V

/-- **Theorem 1.1 (`augmented_belief_step_eval`)**:
Stepping the augmented `(Θ × S)` belief satisfies exact monadic Bellman interchange via
`InfraDist.eval_bind`, preserving the persistent parameter `p.1` identically! -/
theorem augmented_belief_step_eval [DecidableEq Θ] [DecidableEq S]
    (P : CoupledInfraPOMDP Θ S A O) (b : InfraDist (Θ × S)) (a : A) (V : Θ × S → ℚ) :
    (P.toAugmentedPOMDP.beliefStep b a).eval V =
      b.eval (fun p => (P.trans p.1 p.2 a).eval (fun s' => V (p.1, s'))) := by
  rw [infraPOMDP_belief_step_eval]
  congr 1; funext p
  exact P.toAugmentedPOMDP_trans_eval p a V

/-- Corollary specializing `augmented_belief_step_eval` to the monadic initial belief
`P.initBelief initS`. -/
theorem augmented_initBelief_step_eval [DecidableEq Θ] [DecidableEq S]
    (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S) (a : A) (V : Θ × S → ℚ) :
    (P.toAugmentedPOMDP.beliefStep (P.initBelief initS) a).eval V =
      P.prior.eval (fun θ => initS.eval (fun s =>
        (P.trans θ s a).eval (fun s' => V (θ, s')))) := by
  rw [augmented_belief_step_eval, P.initBelief_eval]

/-- Unfolding a step of `policyStateVal` on `toAugmentedPOMDP` explicitly displays persistence of
the static parameter `θ`. -/
theorem CoupledInfraPOMDP.toAugmentedPOMDP_policyStateVal_step [DecidableEq Θ] [DecidableEq S]
    (P : CoupledInfraPOMDP Θ S A O) {H : ℕ} (a : A) (cont : O → ObsPolicy A O H) (p : Θ × S) :
    P.toAugmentedPOMDP.policyStateVal (ObsPolicy.step a cont) p =
      P.rew p.1 p.2 a + P.γ * (P.trans p.1 p.2 a).eval (fun s' =>
        (P.obs p.1 s').eval (fun o =>
          P.toAugmentedPOMDP.policyStateVal (cont o) (p.1, s'))) := by
  change P.rew p.1 p.2 a + P.γ * (P.toAugmentedPOMDP.trans p a).eval (fun p' =>
      (P.obs p'.1 p'.2).eval (fun o => P.toAugmentedPOMDP.policyStateVal (cont o) p')) = _
  rw [P.toAugmentedPOMDP_trans_eval]

/-- **Theorem 1.2 (`augmented_state_restores_monad_bellman`)**:
Augmenting state with the persistent parameter `θ` restores **exact monadic Bellman dynamic
consistency**: closed-loop `ObsPolicy` lookahead on `toAugmentedPOMDP` via
`b.bind (P.toAugmentedPOMDP.rewardObsKernel a)` coincides identically with backward dynamic
programming over `(Θ × S)` (directly lifting `infraPOMDP_obsPolicy_bellman_interchange`)! -/
theorem augmented_state_restores_monad_bellman [DecidableEq Θ] [DecidableEq S] [DecidableEq O]
    (P : CoupledInfraPOMDP Θ S A O) {H : ℕ} (b : InfraDist (Θ × S))
    (a : A) (cont : O → ObsPolicy A O H) :
    (b.bind (P.toAugmentedPOMDP.rewardObsKernel a)).eval
        (fun po => P.toAugmentedPOMDP.policyStateVal (cont po.2) po.1) =
      b.eval (P.toAugmentedPOMDP.policyStateVal (ObsPolicy.step a cont)) ∧
    (b.bind (P.toAugmentedPOMDP.rewardObsKernel a)).eval
        (fun po => P.toAugmentedPOMDP.policyStateVal (cont po.2) po.1) =
      b.eval (fun p =>
        P.rew p.1 p.2 a + P.γ * (P.trans p.1 p.2 a).eval (fun s' =>
          (P.obs p.1 s').eval (fun o =>
            P.toAugmentedPOMDP.policyStateVal (cont o) (p.1, s')))) := by
  have hbell := infraPOMDP_obsPolicy_bellman_interchange P.toAugmentedPOMDP b a cont
  refine ⟨hbell, ?_⟩
  rw [hbell]
  congr 1; funext p
  exact P.toAugmentedPOMDP_policyStateVal_step a cont p

/-- Multi-step open-loop monadic Bellman interchange on `toAugmentedPOMDP`, lifting
`infraPOMDP_bellman_monad_interchange`. -/
theorem augmented_openLoop_bellman_interchange [DecidableEq Θ] [DecidableEq S]
    (P : CoupledInfraPOMDP Θ S A O) (π : ℕ → A) (V : Θ × S → ℚ) (H : ℕ)
    (b : InfraDist (Θ × S)) :
    (P.toAugmentedPOMDP.rewardRollout π H b).eval V =
      b.eval (P.toAugmentedPOMDP.horizonStateVal π V H) :=
  infraPOMDP_bellman_monad_interchange P.toAugmentedPOMDP π V H b

end CoupledInfraPOMDP

section MultiStepInfraUpdateChain

variable {E : Type} [Fintype E]

/-- Helper: if two payoffs agree everywhere on `E₁`, then `Θ.infraUpdate E₁ ...` evaluates them
identically (since `infraUpdate` sets weight `m e = 0` outside `E₁`). -/
theorem infraUpdate_eval_congr_on (Θ : InfraDist E)
    (E₁ : E → Prop) [DecidablePred E₁] (u_off : E → ℚ) (Z : ℚ) (hZ : 0 < Z)
    {f g : E → ℚ} (hfg : ∀ e, E₁ e → f e = g e) :
    (Θ.infraUpdate E₁ u_off Z hZ).eval f = (Θ.infraUpdate E₁ u_off Z hZ).eval g := by
  unfold InfraDist.eval InfraDist.infraUpdate AMeasure.eval AMeasure.infraUpdate
  congr 1; funext i
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : E₁ e
  · simp [h1, hfg e h1]
  · simp [h1]

/-- **Theorem 1.3 (`coupled_infraUpdate_chain_exact`)**:
For **ANY** `InfraDist E`, chaining two sequential `infraUpdate` observations `E₁` (with off-event
utility `u_off1` and global normalizer `Z₁ > 0`) followed by `E₂` (with a potentially DIFFERENT
off-event utility `u_off2` and global normalizer `Z₂ > 0`) preserves **exact ex-ante scaling**:
`Θ.eval f = (Z₁ * Z₂) * ((Θ.infraUpdate E₁ u_off1 Z₁ hZ₁).infraUpdate E₂ u_off2 Z₂ hZ₂).eval f`
for every payoff `f` agreeing with `u_off1` outside `E₁` and with `u_off2` on `E₁ \ E₂`! -/
theorem coupled_infraUpdate_chain_exact (Θ : InfraDist E)
    (E₁ E₂ : E → Prop) [DecidablePred E₁] [DecidablePred E₂]
    (u_off1 u_off2 f : E → ℚ)
    (hf₁ : ∀ e, ¬ E₁ e → f e = u_off1 e)
    (hf₂ : ∀ e, E₁ e → ¬ E₂ e → f e = u_off2 e)
    (Z₁ Z₂ : ℚ) (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) :
    Θ.eval f =
      (Z₁ * Z₂) *
        ((Θ.infraUpdate E₁ u_off1 Z₁ hZ₁).infraUpdate E₂ u_off2 Z₂ hZ₂).eval f := by
  let Θ₁ : InfraDist E := Θ.infraUpdate E₁ u_off1 Z₁ hZ₁
  let f' : E → ℚ := fun e => if E₁ e then f e else u_off2 e
  have hf'_on1 : ∀ e, E₁ e → f e = f' e := fun e h1 => by simp [f', h1]
  have hf'_off2 : ∀ e, ¬ E₂ e → f' e = u_off2 e := fun e h2 => by
    dsimp only [f']
    by_cases h1 : E₁ e
    · simp [h1, hf₂ e h1 h2]
    · simp [h1]
  have hstep1 : Θ.eval f = Z₁ * Θ₁.eval f :=
    Θ.infraUpdate_exact_scaling E₁ u_off1 f hf₁ Z₁ hZ₁
  have hcongr1 : Θ₁.eval f = Θ₁.eval f' :=
    infraUpdate_eval_congr_on Θ E₁ u_off1 Z₁ hZ₁ hf'_on1
  have hstep2 : Θ₁.eval f' = Z₂ * (Θ₁.infraUpdate E₂ u_off2 Z₂ hZ₂).eval f' :=
    Θ₁.infraUpdate_exact_scaling E₂ u_off2 f' hf'_off2 Z₂ hZ₂
  have hcongr2 :
      (Θ₁.infraUpdate E₂ u_off2 Z₂ hZ₂).eval f' =
        (Θ₁.infraUpdate E₂ u_off2 Z₂ hZ₂).eval f := by
    unfold InfraDist.eval InfraDist.infraUpdate AMeasure.eval AMeasure.infraUpdate
    congr 1; funext i
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : E₁ e
    · simp only [f', h1, ↓reduceIte]
    · dsimp only [Θ₁, InfraDist.infraUpdate, AMeasure.infraUpdate]
      simp [h1]
  rw [hstep1, hcongr1, hstep2, hcongr2]
  ring

/-- **2-Step Chain Dynamic Consistency Corollary**
(`coupled_infraUpdate_chain_dynamic_consistency`):
Chaining two sequential `infraUpdate`s preserves both weak (`≤`) and strict (`<`) ex-ante
preference rankings identically across any two payoffs `f, g` agreeing with `u_off1` outside `E₁`
and with `u_off2` on `E₁ \ E₂`. -/
theorem coupled_infraUpdate_chain_dynamic_consistency (Θ : InfraDist E)
    (E₁ E₂ : E → Prop) [DecidablePred E₁] [DecidablePred E₂]
    (u_off1 u_off2 f g : E → ℚ)
    (hf₁ : ∀ e, ¬ E₁ e → f e = u_off1 e) (hf₂ : ∀ e, E₁ e → ¬ E₂ e → f e = u_off2 e)
    (hg₁ : ∀ e, ¬ E₁ e → g e = u_off1 e) (hg₂ : ∀ e, E₁ e → ¬ E₂ e → g e = u_off2 e)
    (Z₁ Z₂ : ℚ) (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) :
    (Θ.eval f ≤ Θ.eval g ↔
      ((Θ.infraUpdate E₁ u_off1 Z₁ hZ₁).infraUpdate E₂ u_off2 Z₂ hZ₂).eval f ≤
        ((Θ.infraUpdate E₁ u_off1 Z₁ hZ₁).infraUpdate E₂ u_off2 Z₂ hZ₂).eval g) ∧
    (Θ.eval f < Θ.eval g ↔
      ((Θ.infraUpdate E₁ u_off1 Z₁ hZ₁).infraUpdate E₂ u_off2 Z₂ hZ₂).eval f <
        ((Θ.infraUpdate E₁ u_off1 Z₁ hZ₁).infraUpdate E₂ u_off2 Z₂ hZ₂).eval g) := by
  rw [coupled_infraUpdate_chain_exact Θ E₁ E₂ u_off1 u_off2 f hf₁ hf₂ Z₁ Z₂ hZ₁ hZ₂,
      coupled_infraUpdate_chain_exact Θ E₁ E₂ u_off1 u_off2 g hg₁ hg₂ Z₁ Z₂ hZ₁ hZ₂]
  have hZ : 0 < Z₁ * Z₂ := mul_pos hZ₁ hZ₂
  exact ⟨mul_le_mul_iff_right₀ hZ, mul_lt_mul_iff_right₀ hZ⟩

end MultiStepInfraUpdateChain

/-! ## §2 Knightian Value of Information & Strict 3-Way Learning Separation -/

section ValueOfInformation

/-- Equivalence identifying horizon-`0` observation policies with `Unit`. -/
def obsPolicyEquivZero (A O : Type) : ObsPolicy A O 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ObsPolicy.stop
  left_inv π := by cases π; rfl
  right_inv u := by cases u; rfl

/-- Equivalence splitting a horizon-`(H + 1)` observation policy into its first action and
observation-contingent continuation policy. -/
def obsPolicyEquivSucc (A O : Type) (H : ℕ) :
    ObsPolicy A O (H + 1) ≃ A × (O → ObsPolicy A O H) where
  toFun
    | ObsPolicy.step a cont => (a, cont)
  invFun p := ObsPolicy.step p.1 p.2
  left_inv π := by cases π; rfl
  right_inv p := by cases p; rfl

/-- Finiteness of closed-loop observation policies `ObsPolicy A O H` for finite `A, O`. -/
noncomputable instance instFintypeObsPolicy {A O : Type} [Fintype A] [Fintype O] [DecidableEq O] :
    ∀ {H : ℕ}, Fintype (ObsPolicy A O H)
  | 0 => Fintype.ofEquiv Unit (obsPolicyEquivZero A O).symm
  | H + 1 =>
    letI : Fintype (ObsPolicy A O H) := instFintypeObsPolicy (H := H)
    Fintype.ofEquiv (A × (O → ObsPolicy A O H)) (obsPolicyEquivSucc A O H).symm

/-- Nonemptiness of closed-loop observation policies `ObsPolicy A O H` when `A` is nonempty. -/
instance instNonemptyObsPolicy {A O : Type} [Nonempty A] :
    ∀ {H : ℕ}, Nonempty (ObsPolicy A O H)
  | 0 => ⟨ObsPolicy.stop⟩
  | H + 1 =>
    letI : Nonempty (ObsPolicy A O H) := instNonemptyObsPolicy (H := H)
    ⟨ObsPolicy.step (Classical.arbitrary A) (fun _ => Classical.arbitrary (ObsPolicy A O H))⟩

/-- Embed an open-loop action plan `ol : Fin H → A` as an observation-ignoring `ObsPolicy A O H`. -/
def openLoopToObsPolicy {A O : Type} : ∀ {H : ℕ}, (Fin H → A) → ObsPolicy A O H
  | 0, _ => ObsPolicy.stop
  | _ + 1, ol => ObsPolicy.step (ol 0) (fun _ => openLoopToObsPolicy (fun i => ol i.succ))

variable {Θ S A O : Type} [Fintype Θ] [Fintype S] [Fintype O]

/-- **Closed-Loop Observation-Contingent Value (`closedLoopVal`)** of policy `π : ObsPolicy A O H`
on the persistent-parameter augmented POMDP `P.toAugmentedPOMDP`. -/
def CoupledInfraPOMDP.closedLoopVal [DecidableEq Θ] [DecidableEq S]
    (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S) {H : ℕ} (π : ObsPolicy A O H) : ℚ :=
  (P.initBelief initS).eval (P.toAugmentedPOMDP.policyStateVal π)

/-- **Open-Loop Policy Value (`openLoopVal`)** of an observation-blind action plan
`ol : Fin H → A` on `P.toAugmentedPOMDP`. -/
def CoupledInfraPOMDP.openLoopVal [DecidableEq Θ] [DecidableEq S]
    (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S) {H : ℕ} (ol : Fin H → A) : ℚ :=
  P.closedLoopVal initS (openLoopToObsPolicy ol)

/-- **Optimal Closed-Loop Value (`optClosedLoopVal`)** across all finite-horizon observation
policies `ObsPolicy A O H`. -/
noncomputable def CoupledInfraPOMDP.optClosedLoopVal [DecidableEq Θ] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq O]
    (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S) (H : ℕ) : ℚ :=
  finMax (fun π : ObsPolicy A O H => P.closedLoopVal initS π)

/-- **Optimal Open-Loop Value (`optOpenLoopVal`)** across all finite-horizon open-loop plans
`Fin H → A`. -/
def CoupledInfraPOMDP.optOpenLoopVal [DecidableEq Θ] [DecidableEq S]
    [Fintype A] [Nonempty A]
    (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S) (H : ℕ) : ℚ :=
  finMax (fun ol : Fin H → A => P.openLoopVal initS ol)

/-- **Theorem 2.1 (`infra_value_of_information_nonneg`)**:
For **EVERY** finite `CoupledInfraPOMDP`, **EVERY** initial state belief `initS`, **EVERY**
horizon `H`, and **EVERY** open-loop policy `ol : Fin H → A`, the optimal closed-loop value
weakly dominates `ol` (`openLoopVal ≤ optClosedLoopVal`)! -/
theorem infra_value_of_information_nonneg [DecidableEq Θ] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq O]
    (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S) (H : ℕ) (ol : Fin H → A) :
    P.openLoopVal initS ol ≤ P.optClosedLoopVal initS H :=
  le_finMax (fun π : ObsPolicy A O H => P.closedLoopVal initS π) (openLoopToObsPolicy ol)

/-- Corollary: `optOpenLoopVal ≤ optClosedLoopVal` for every finite `CoupledInfraPOMDP`. -/
theorem optOpenLoopVal_le_optClosedLoopVal [DecidableEq Θ] [DecidableEq S]
    [Fintype A] [Nonempty A] [DecidableEq O]
    (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S) (H : ℕ) :
    P.optOpenLoopVal initS H ≤ P.optClosedLoopVal initS H :=
  finMax_le_iff.mpr fun ol => infra_value_of_information_nonneg P initS H ol

/-- **Rectangularized (Memoryless-Murphy) State Value (`rectPolicyStateVal`)**:
After each observation `o`, Murphy **forgets** the previous parameter `θ` and freshly re-selects
a parameter `θ'` from `P.prior` before evaluating the continuation policy `cont o`. -/
def CoupledInfraPOMDP.rectPolicyStateVal (P : CoupledInfraPOMDP Θ S A O) :
    ∀ {H : ℕ}, ObsPolicy A O H → Θ → S → ℚ
  | 0, ObsPolicy.stop, _, _ => 0
  | _ + 1, ObsPolicy.step a cont, θ, s =>
    P.rew θ s a + P.γ * (P.trans θ s a).eval (fun s' =>
      (P.obs θ s').eval (fun o =>
        P.prior.eval (fun θ' => P.rectPolicyStateVal (cont o) θ' s')))

/-- **Rectangularized Policy Value (`rectPolicyVal`)** under initial belief `(P.prior, initS)`. -/
def CoupledInfraPOMDP.rectPolicyVal (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S)
    {H : ℕ} (π : ObsPolicy A O H) : ℚ :=
  P.prior.eval (fun θ => initS.eval (fun s => P.rectPolicyStateVal π θ s))

/-- **Optimal Rectangularized Policy Value (`optRectPolicyVal`)** across all `ObsPolicy A O H`. -/
noncomputable def CoupledInfraPOMDP.optRectPolicyVal
    [Fintype A] [Nonempty A] [DecidableEq O]
    (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S) (H : ℕ) : ℚ :=
  finMax (fun π : ObsPolicy A O H => P.rectPolicyVal initS π)

/-- Pointwise dominance of persistent-parameter evaluation over rectangularized evaluation when
`P.prior = InfraDist.fullIgnorance` (forgetting `θ` only expands Murphy's adversarial power!). -/
theorem rectPolicyStateVal_le_persistent_of_fullIgnorance [DecidableEq Θ] [DecidableEq S]
    [Nonempty Θ] (P : CoupledInfraPOMDP Θ S A O)
    (hprior : P.prior = InfraDist.fullIgnorance) :
    ∀ {H : ℕ} (π : ObsPolicy A O H) (θ : Θ) (s : S),
      P.rectPolicyStateVal π θ s ≤ P.toAugmentedPOMDP.policyStateVal π (θ, s)
  | 0, ObsPolicy.stop, _, _ => le_rfl
  | _ + 1, ObsPolicy.step a cont, θ, s => by
    rw [P.toAugmentedPOMDP_policyStateVal_step]
    unfold CoupledInfraPOMDP.rectPolicyStateVal
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ P.γ_nonneg)
    refine (P.trans θ s a).eval_mono fun s' => ?_
    refine (P.obs θ s').eval_mono fun o => ?_
    rw [hprior, InfraDist.eval_fullIgnorance]
    exact le_trans (finMin_le (fun θ' => P.rectPolicyStateVal (cont o) θ' s') θ)
      (rectPolicyStateVal_le_persistent_of_fullIgnorance P hprior (cont o) θ s')

/-- Under `InfraDist.fullIgnorance`, persistent-parameter closed-loop evaluation weakly dominates
rectangularized evaluation for **every** observation policy `π`. -/
theorem rectPolicyVal_le_closedLoopVal_of_fullIgnorance [DecidableEq Θ] [DecidableEq S]
    [Nonempty Θ] (P : CoupledInfraPOMDP Θ S A O) (initS : InfraDist S)
    (hprior : P.prior = InfraDist.fullIgnorance) {H : ℕ} (π : ObsPolicy A O H) :
    P.rectPolicyVal initS π ≤ P.closedLoopVal initS π := by
  unfold CoupledInfraPOMDP.rectPolicyVal CoupledInfraPOMDP.closedLoopVal
  rw [P.initBelief_eval]
  refine P.prior.eval_mono fun θ => ?_
  refine initS.eval_mono fun s => ?_
  exact rectPolicyStateVal_le_persistent_of_fullIgnorance P hprior π θ s

/-! ### 3-Way Knightian Tiger / Probe-and-Exploit Separation -/

/-- Three actions in the 2-step Knightian Tiger / Probe-and-Exploit problem:
* `probe`: zero immediate reward, activates sensor (`s' = true`) revealing `o = θ` noiselessly.
* `betTrue`: pays `+2` if `θ = true` else `-2`, reveals nothing (`o = false`).
* `betFalse`: pays `+2` if `θ = false` else `-2`, reveals nothing (`o = false`). -/
inductive TigerAction
  | probe
  | betTrue
  | betFalse
  deriving DecidableEq, Repr

instance : Fintype TigerAction where
  elems := {.probe, .betTrue, .betFalse}
  complete a := by cases a <;> simp

instance : Nonempty TigerAction := ⟨.probe⟩

/-- Stationary reward function for the Knightian Tiger problem (independent of physical state `s`,
so probing confers ZERO reward bonus — only pure information!). With discount `γ = 1/2`, the
step-2 discounted payoff is `+1` if correct, `-1` if wrong, and `0` for `probe`. -/
def tigerRew (θ : Bool) (_s : Bool) : TigerAction → ℚ
  | .probe => 0
  | .betTrue => if θ then 2 else -2
  | .betFalse => if θ then -2 else 2

/-- Concrete 2-parameter (`Θ = Bool`, `prior = fullIgnorance`), 3-action, 2-step Knightian
learning problem (`tigerPOMDP`):
* Physical state `s : Bool` records whether the sensor was probed (`true`) or not (`false`).
* Transition: `probe ↦ pure true`, `betTrue / betFalse ↦ pure false`.
* Observation: `obs θ true = pure θ` (noiseless revelation), `obs θ false = pure false` (blind).
* Discount: `γ = 1/2`. -/
def tigerPOMDP : CoupledInfraPOMDP Bool Bool TigerAction Bool where
  prior := InfraDist.fullIgnorance
  trans _ _ a :=
    match a with
    | .probe => InfraDist.pure true
    | .betTrue => InfraDist.pure false
    | .betFalse => InfraDist.pure false
  trans_mass_le_one _ _ a _ := by
    cases a <;>
      simp [InfraDist.pure, InfraDist.singleton, AMeasure.mass, AMeasure.dirac]
  obs θ s := if s then InfraDist.pure θ else InfraDist.pure false
  obs_mass_le_one θ s _ := by
    cases s <;>
      simp [InfraDist.pure, InfraDist.singleton, AMeasure.mass, AMeasure.dirac]
  rew := tigerRew
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

/-- Initial physical state belief for `tigerPOMDP`: starts unprobed (`s = false`). -/
def tigerInitS : InfraDist Bool := InfraDist.pure false

/-- Persistent-parameter closed-loop learning policy:
Step 1: play `probe` (reward `0`, observe `o = θ`).
Step 2: play `betTrue` if `o = true` else `betFalse` (discounted reward `+1` for BOTH `θ`!). -/
def tigerProbeExploitPolicy : ObsPolicy TigerAction Bool 2 :=
  ObsPolicy.step .probe (fun o =>
    ObsPolicy.step (if o then .betTrue else .betFalse) (fun _ => ObsPolicy.stop))

/-- Always-probe safe baseline policy achieving exact value `0` under open-loop, rectangularized,
and persistent evaluations alike. -/
def tigerAlwaysProbePolicy : ObsPolicy TigerAction Bool 2 :=
  ObsPolicy.step .probe (fun _ => ObsPolicy.step .probe (fun _ => ObsPolicy.stop))

private theorem tigerRew_sum_zero (s : Bool) (a : TigerAction) :
    tigerRew true s a + tigerRew false s a = 0 := by
  cases a <;> norm_num [tigerRew]

private theorem tigerRew_min_le_zero (s : Bool) (a : TigerAction) :
    min (tigerRew true s a) (tigerRew false s a) ≤ 0 := by
  cases a <;> norm_num [tigerRew]

private theorem tiger_eval_step2 (θ s : Bool) (a : TigerAction) :
    tigerPOMDP.toAugmentedPOMDP.policyStateVal
      (ObsPolicy.step a (fun _ => ObsPolicy.stop)) (θ, s) = tigerRew θ s a := by
  rw [tigerPOMDP.toAugmentedPOMDP_policyStateVal_step]
  cases a <;> simp [tigerPOMDP, InfraPOMDP.policyStateVal]

private theorem tiger_rect_step2 (θ s : Bool) (a : TigerAction) :
    tigerPOMDP.rectPolicyStateVal
      (ObsPolicy.step a (fun _ => ObsPolicy.stop)) θ s = tigerRew θ s a := by
  unfold CoupledInfraPOMDP.rectPolicyStateVal
  cases a <;>
    simp [tigerPOMDP, CoupledInfraPOMDP.rectPolicyStateVal, finMin_bool]

private theorem tiger_closedLoopVal_eq (π : ObsPolicy TigerAction Bool 2) :
    tigerPOMDP.closedLoopVal tigerInitS π =
      min (tigerPOMDP.toAugmentedPOMDP.policyStateVal π (true, false))
        (tigerPOMDP.toAugmentedPOMDP.policyStateVal π (false, false)) := by
  unfold CoupledInfraPOMDP.closedLoopVal
  rw [tigerPOMDP.initBelief_eval]
  change (InfraDist.fullIgnorance (E := Bool)).eval
      (fun θ => (InfraDist.pure false).eval (fun s =>
        tigerPOMDP.toAugmentedPOMDP.policyStateVal π (θ, s))) = _
  rw [InfraDist.eval_fullIgnorance, finMin_bool]
  simp only [InfraDist.eval_pure]

private theorem tiger_rectPolicyVal_eq (π : ObsPolicy TigerAction Bool 2) :
    tigerPOMDP.rectPolicyVal tigerInitS π =
      min (tigerPOMDP.rectPolicyStateVal π true false)
        (tigerPOMDP.rectPolicyStateVal π false false) := by
  unfold CoupledInfraPOMDP.rectPolicyVal
  change (InfraDist.fullIgnorance (E := Bool)).eval
      (fun θ => (InfraDist.pure false).eval (fun s =>
        tigerPOMDP.rectPolicyStateVal π θ s)) = _
  rw [InfraDist.eval_fullIgnorance, finMin_bool]
  simp only [InfraDist.eval_pure]

private theorem tiger_policyStateVal_2step (θ s : Bool) (a₁ : TigerAction)
    (a₂ : Bool → TigerAction) :
    tigerPOMDP.toAugmentedPOMDP.policyStateVal
      (ObsPolicy.step a₁ (fun o => ObsPolicy.step (a₂ o) (fun _ => ObsPolicy.stop))) (θ, s) =
      tigerRew θ s a₁ + (1 / 2 : ℚ) *
        match a₁ with
        | .probe => tigerRew θ true (a₂ θ)
        | .betTrue => tigerRew θ false (a₂ false)
        | .betFalse => tigerRew θ false (a₂ false) := by
  rw [tigerPOMDP.toAugmentedPOMDP_policyStateVal_step]
  simp_rw [tiger_eval_step2]
  cases a₁ <;> simp [tigerPOMDP]

private theorem tiger_rectPolicyStateVal_2step (θ s : Bool) (a₁ : TigerAction)
    (a₂ : Bool → TigerAction) :
    tigerPOMDP.rectPolicyStateVal
      (ObsPolicy.step a₁ (fun o => ObsPolicy.step (a₂ o) (fun _ => ObsPolicy.stop))) θ s =
      tigerRew θ s a₁ + (1 / 2 : ℚ) *
        match a₁ with
        | .probe => min (tigerRew true true (a₂ θ)) (tigerRew false true (a₂ θ))
        | .betTrue => min (tigerRew true false (a₂ false)) (tigerRew false false (a₂ false))
        | .betFalse => min (tigerRew true false (a₂ false)) (tigerRew false false (a₂ false)) := by
  unfold CoupledInfraPOMDP.rectPolicyStateVal
  simp_rw [tiger_rect_step2]
  cases a₁ <;> simp [tigerPOMDP, finMin_bool]

private theorem openLoopToObsPolicy_two (ol : Fin 2 → TigerAction) :
    openLoopToObsPolicy (O := Bool) ol =
      ObsPolicy.step (ol 0) (fun _ => ObsPolicy.step (ol 1) (fun _ => ObsPolicy.stop)) :=
  rfl

/-- Every open-loop 2-step policy on `tigerPOMDP` has worst-case total value `≤ 0`. -/
theorem tiger_openLoop_le_zero (ol : Fin 2 → TigerAction) :
    tigerPOMDP.openLoopVal tigerInitS ol ≤ 0 := by
  unfold CoupledInfraPOMDP.openLoopVal
  rw [openLoopToObsPolicy_two, tiger_closedLoopVal_eq,
    tiger_policyStateVal_2step, tiger_policyStateVal_2step]
  cases h0 : ol 0
  · have h1 := tigerRew_sum_zero false .probe
    have h2 := tigerRew_sum_zero true (ol 1)
    cases le_total
      (tigerRew true false .probe + (1 / 2 : ℚ) * tigerRew true true (ol 1))
      (tigerRew false false .probe + (1 / 2 : ℚ) * tigerRew false true (ol 1)) with
    | inl hle => rw [min_eq_left hle]; linarith
    | inr hge => rw [min_eq_right hge]; linarith
  · have h1 := tigerRew_sum_zero false .betTrue
    have h2 := tigerRew_sum_zero false (ol 1)
    cases le_total
      (tigerRew true false .betTrue + (1 / 2 : ℚ) * tigerRew true false (ol 1))
      (tigerRew false false .betTrue + (1 / 2 : ℚ) * tigerRew false false (ol 1)) with
    | inl hle => rw [min_eq_left hle]; linarith
    | inr hge => rw [min_eq_right hge]; linarith
  · have h1 := tigerRew_sum_zero false .betFalse
    have h2 := tigerRew_sum_zero false (ol 1)
    cases le_total
      (tigerRew true false .betFalse + (1 / 2 : ℚ) * tigerRew true false (ol 1))
      (tigerRew false false .betFalse + (1 / 2 : ℚ) * tigerRew false false (ol 1)) with
    | inl hle => rw [min_eq_left hle]; linarith
    | inr hge => rw [min_eq_right hge]; linarith

/-- Every rectangularized (memoryless-Murphy) 2-step policy on `tigerPOMDP` — even closed-loop! —
has worst-case total value `≤ 0`. -/
theorem tiger_rect_le_zero (π : ObsPolicy TigerAction Bool 2) :
    tigerPOMDP.rectPolicyVal tigerInitS π ≤ 0 := by
  cases π with
  | step a₁ cont =>
    have hcont : ∀ o : Bool, ∃ a₂ : TigerAction,
        cont o = ObsPolicy.step a₂ (fun _ => ObsPolicy.stop) := by
      intro o
      cases h : cont o with
      | step a₂ cont₂ =>
        refine ⟨a₂, ?_⟩
        congr 1; funext o'; cases cont₂ o'; rfl
    choose a₂ ha₂ using hcont
    have hcont_eq : cont = fun o => ObsPolicy.step (a₂ o) (fun _ => ObsPolicy.stop) :=
      funext ha₂
    rw [hcont_eq, tiger_rectPolicyVal_eq,
      tiger_rectPolicyStateVal_2step, tiger_rectPolicyStateVal_2step]
    have hstep : ∀ θ : Bool,
        tigerRew θ false a₁ + (1 / 2 : ℚ) *
          (match a₁ with
            | .probe => min (tigerRew true true (a₂ θ)) (tigerRew false true (a₂ θ))
            | .betTrue => min (tigerRew true false (a₂ false)) (tigerRew false false (a₂ false))
            | .betFalse => min (tigerRew true false (a₂ false)) (tigerRew false false (a₂ false))) ≤
          tigerRew θ false a₁ := by
      intro θ
      cases a₁
      · linarith [tigerRew_min_le_zero true (a₂ θ)]
      · linarith [tigerRew_min_le_zero false (a₂ false)]
      · linarith [tigerRew_min_le_zero false (a₂ false)]
    exact le_trans (min_le_min (hstep true) (hstep false)) (tigerRew_min_le_zero false a₁)

/-- Exact evaluation of the persistent-parameter closed-loop learning policy
`tigerProbeExploitPolicy`: achieves worst-case total value `+1`! -/
theorem tiger_probeExploit_closedLoopVal :
    tigerPOMDP.closedLoopVal tigerInitS tigerProbeExploitPolicy = 1 := by
  unfold tigerProbeExploitPolicy
  rw [tiger_closedLoopVal_eq, tiger_policyStateVal_2step, tiger_policyStateVal_2step]
  norm_num [tigerRew]

/-- Every 2-step closed-loop policy on `tigerPOMDP` has value `≤ 1` (proving
`tigerProbeExploitPolicy` is globally optimal!). -/
theorem tiger_closedLoop_le_one (π : ObsPolicy TigerAction Bool 2) :
    tigerPOMDP.closedLoopVal tigerInitS π ≤ 1 := by
  cases π with
  | step a₁ cont =>
    have hcont : ∀ o : Bool, ∃ a₂ : TigerAction,
        cont o = ObsPolicy.step a₂ (fun _ => ObsPolicy.stop) := by
      intro o
      cases h : cont o with
      | step a₂ cont₂ =>
        refine ⟨a₂, ?_⟩
        congr 1; funext o'; cases cont₂ o'; rfl
    choose a₂ ha₂ using hcont
    have hcont_eq : cont = fun o => ObsPolicy.step (a₂ o) (fun _ => ObsPolicy.stop) :=
      funext ha₂
    rw [hcont_eq, tiger_closedLoopVal_eq,
      tiger_policyStateVal_2step, tiger_policyStateVal_2step]
    cases a₁
    · exact le_trans (min_le_left _ _) (by cases a₂ true <;> norm_num [tigerRew])
    · cases a₂ false <;> norm_num [tigerRew]
    · cases a₂ false <;> norm_num [tigerRew]

/-- **FLAGSHIP 3-WAY LEARNING SEPARATION THEOREM
(`infra_learning_strictly_beats_rectangular_and_open_loop`)**:
On the 2-parameter, 2-step Knightian Tiger / Probe-and-Exploit problem `tigerPOMDP`:
1. **Every open-loop policy** has worst-case total value `≤ 0`;
2. **Every rectangularized policy** (even closed-loop, when Murphy forgets `θ` at step 2) has
   worst-case total value `≤ 0`;
3. **Persistent-parameter closed-loop learning** (`tigerProbeExploitPolicy`) achieves exact
   worst-case total value `+1 > 0` — strictly beating BOTH every open-loop policy AND every
   rectangularized policy! -/
theorem infra_learning_strictly_beats_rectangular_and_open_loop :
    (∀ ol : Fin 2 → TigerAction, tigerPOMDP.openLoopVal tigerInitS ol ≤ 0) ∧
    (∀ π : ObsPolicy TigerAction Bool 2, tigerPOMDP.rectPolicyVal tigerInitS π ≤ 0) ∧
    tigerPOMDP.closedLoopVal tigerInitS tigerProbeExploitPolicy = 1 ∧
    (0 : ℚ) < tigerPOMDP.closedLoopVal tigerInitS tigerProbeExploitPolicy :=
  ⟨tiger_openLoop_le_zero, tiger_rect_le_zero, tiger_probeExploit_closedLoopVal, by
    rw [tiger_probeExploit_closedLoopVal]; norm_num⟩

end ValueOfInformation

/-! ## §3 Naive Credal-Bayes Updating Breaks Multi-Step `InfraPOMDP` Optimality vs. `infraUpdate` -/

section CredalBayesPOMDPFailure

/-- Actions in the 2-step observation-and-choice `InfraPOMDP` lifting
`InfraBayesian.credal_bayes_reverses_preference`:
* `observe`: step-1 observation action (reward `0`), revealing Heads (`true`) vs Tails (`false`).
* `chooseSafe`: corresponds to `betA 0` (`H₁ ↦ 2/3, H₂ ↦ 2/3, T ↦ 0`), ex-ante suboptimal.
* `chooseRisky`: corresponds to `betB 0` (`H₁ ↦ 1/2, H₂ ↦ 1, T ↦ 0`), ex-ante optimal. -/
inductive CredalAction
  | observe
  | chooseSafe
  | chooseRisky
  deriving DecidableEq, Repr

instance : Fintype CredalAction where
  elems := {.observe, .chooseSafe, .chooseRisky}
  complete a := by cases a <;> simp

instance : Nonempty CredalAction := ⟨.observe⟩

/-- Concrete 2-step observation-and-choice `CoupledInfraPOMDP` lifting
`InfraBayesian.coinCredal` (`μ₁ = (1/2, 0, 1/2)`, `μ₂ = (0, 1/4, 3/4)` on `{H₁, H₂, T}`):
* Prior over `CoinWorld`: `coinCredal`.
* Observation: noiselessly reports `decide (isHeads w)` (`true` on `{H₁, H₂}`, `false` on `T`).
* Stage rewards: `observe ↦ 0`, `chooseSafe ↦ betA 0 w`, `chooseRisky ↦ betB 0 w`.
* Discount: `γ = 1/2`. -/
def credalFailPOMDP : CoupledInfraPOMDP CoinWorld Unit CredalAction Bool where
  prior := coinCredal
  trans _ _ _ := InfraDist.pure ()
  trans_mass_le_one _ _ _ i := (pure_mass_eq_one () i).le
  obs w _ := InfraDist.pure (decide (isHeads w))
  obs_mass_le_one w _ i := (pure_mass_eq_one (decide (isHeads w)) i).le
  rew w _ a :=
    match a with
    | .observe => 0
    | .chooseSafe => betA 0 w
    | .chooseRisky => betB 0 w
  γ := 1 / 2
  γ_nonneg := by norm_num
  γ_lt_one := by norm_num

/-- Ex-ante optimal 2-step policy `π_good`: observe Heads/Tails, then play `chooseRisky` (`betB 0`)
upon observing Heads (`o = true`) and `observe` (`0`) on Tails. -/
def credalPolicyGood : ObsPolicy CredalAction Bool 2 :=
  ObsPolicy.step .observe (fun o =>
    ObsPolicy.step (if o then .chooseRisky else .observe) (fun _ => ObsPolicy.stop))

/-- Ex-ante suboptimal 2-step policy `π_bad`: observe Heads/Tails, then play `chooseSafe` (`betA 0`)
upon observing Heads (`o = true`) and `observe` (`0`) on Tails. -/
def credalPolicyBad : ObsPolicy CredalAction Bool 2 :=
  ObsPolicy.step .observe (fun o =>
    ObsPolicy.step (if o then .chooseSafe else .observe) (fun _ => ObsPolicy.stop))

/-- Step-2 continuation payoff of `chooseRisky` (executed by `π_good` on Heads). -/
def credalGoodPayoff (w : CoinWorld) : ℚ :=
  credalFailPOMDP.rew w () .chooseRisky

/-- Step-2 continuation payoff of `chooseSafe` (executed by `π_bad` on Heads). -/
def credalBadPayoff (w : CoinWorld) : ℚ :=
  credalFailPOMDP.rew w () .chooseSafe

private theorem credalFail_step2 (w : CoinWorld) (s : Unit) (a : CredalAction) :
    credalFailPOMDP.toAugmentedPOMDP.policyStateVal
      (ObsPolicy.step a (fun _ => ObsPolicy.stop)) (w, s) =
      credalFailPOMDP.rew w () a := by
  rw [credalFailPOMDP.toAugmentedPOMDP_policyStateVal_step]
  simp [credalFailPOMDP, InfraPOMDP.policyStateVal]

/-- Exact ex-ante closed-loop values of `credalPolicyBad` (`1/12`) and `credalPolicyGood` (`1/8`)
on `credalFailPOMDP`. -/
theorem credalFail_exAnte_vals :
    credalFailPOMDP.closedLoopVal (InfraDist.pure ()) credalPolicyBad = 1 / 12 ∧
    credalFailPOMDP.closedLoopVal (InfraDist.pure ()) credalPolicyGood = 1 / 8 := by
  have hcr := credal_bayes_reverses_preference
  have hcrisp : ∀ i : Bool, (coinCredal.val i).IsCrisp := fun i => (coinCredal_isProb i).2
  have hval_bad : ∀ w : CoinWorld,
      credalFailPOMDP.toAugmentedPOMDP.policyStateVal credalPolicyBad (w, ()) =
        (1 / 2 : ℚ) * betA 0 w := by
    intro w
    unfold credalPolicyBad
    rw [credalFailPOMDP.toAugmentedPOMDP_policyStateVal_step]
    simp_rw [credalFail_step2]
    cases w <;> simp [credalFailPOMDP, isHeads, betA]
  have hval_good : ∀ w : CoinWorld,
      credalFailPOMDP.toAugmentedPOMDP.policyStateVal credalPolicyGood (w, ()) =
        (1 / 2 : ℚ) * betB 0 w := by
    intro w
    unfold credalPolicyGood
    rw [credalFailPOMDP.toAugmentedPOMDP_policyStateVal_step]
    simp_rw [credalFail_step2]
    cases w <;> simp [credalFailPOMDP, isHeads, betB]
  constructor
  · unfold CoupledInfraPOMDP.closedLoopVal
    rw [credalFailPOMDP.initBelief_eval]
    change coinCredal.eval (fun w => (InfraDist.pure ()).eval (fun s =>
      credalFailPOMDP.toAugmentedPOMDP.policyStateVal credalPolicyBad (w, s))) = _
    simp_rw [InfraDist.eval_pure, hval_bad]
    rw [coinCredal.eval_smul hcrisp (by norm_num) (betA 0), hcr.1]
    norm_num
  · unfold CoupledInfraPOMDP.closedLoopVal
    rw [credalFailPOMDP.initBelief_eval]
    change coinCredal.eval (fun w => (InfraDist.pure ()).eval (fun s =>
      credalFailPOMDP.toAugmentedPOMDP.policyStateVal credalPolicyGood (w, s))) = _
    simp_rw [InfraDist.eval_pure, hval_good]
    rw [coinCredal.eval_smul hcrisp (by norm_num) (betB 0), hcr.2.1]
    norm_num

/-- **FLAGSHIP POMDP DYNAMIC-CONSISTENCY SEPARATION
(`credal_bayes_fails_pomdp_vs_infraUpdate`)**:
Lifting `InfraBayesian.credal_bayes_reverses_preference` into the 2-step `InfraPOMDP`
`credalFailPOMDP`:
1. **Ex-ante POMDP optimality**: `credalPolicyGood` strictly beats `credalPolicyBad`
   (`1/12 < 1/8`);
2. **Kosoy's `infraUpdate` preserves POMDP optimality**: upon observing Heads (`isHeads`),
   `infraUpdate` preserves the exact strict ranking (`1/3 < 1/2`), so the sequential `infraUpdate`
   agent chooses `chooseRisky` (executing `credalPolicyGood`);
3. **Naive `credalBayesUpdate` breaks POMDP optimality**: upon observing Heads (`isHeads`),
   plain credal Bayes updating **reverses** the strict ranking (`1/2 < 2/3`), causing the naive
   credal-Bayes agent to choose `chooseSafe` (executing the strictly suboptimal
   `credalPolicyBad`)! -/
theorem credal_bayes_fails_pomdp_vs_infraUpdate :
    credalFailPOMDP.closedLoopVal (InfraDist.pure ()) credalPolicyBad <
      credalFailPOMDP.closedLoopVal (InfraDist.pure ()) credalPolicyGood ∧
    (credalFailPOMDP.prior.infraUpdate isHeads (fun _ => 0) (1 / 2) (by norm_num)).eval
        credalBadPayoff <
      (credalFailPOMDP.prior.infraUpdate isHeads (fun _ => 0) (1 / 2) (by norm_num)).eval
        credalGoodPayoff ∧
    (credalFailPOMDP.prior.credalBayesUpdate isHeads coinCredal_heads_pos).eval
        credalGoodPayoff <
      (credalFailPOMDP.prior.credalBayesUpdate isHeads coinCredal_heads_pos).eval
        credalBadPayoff := by
  have hex := credalFail_exAnte_vals
  have hcr := credal_bayes_reverses_preference
  refine ⟨?_, ?_, ?_⟩
  · linarith [hex.1, hex.2]
  · change (coinCredal.infraUpdate isHeads (fun _ => 0) (1 / 2) (by norm_num)).eval (betA 0) <
      (coinCredal.infraUpdate isHeads (fun _ => 0) (1 / 2) (by norm_num)).eval (betB 0)
    linarith [hcr.2.2.2.2.1, hcr.2.2.2.2.2]
  · change (coinCredal.credalBayesUpdate isHeads coinCredal_heads_pos).eval (betB 0) <
      (coinCredal.credalBayesUpdate isHeads coinCredal_heads_pos).eval (betA 0)
    linarith [hcr.2.2.1, hcr.2.2.2.1]

end CredalBayesPOMDPFailure

/-! ## §4 Kernel-Verified Concrete Rational Benchmarks -/

section Benchmarks

/-- **Kernel-Verified 3-Way Coupled Tiger Learning Benchmark (`bench_coupled_tiger_learning`)**:
Explicitly verifies in Lean's kernel on `tigerPOMDP`:
1. Optimal open-loop value is **exactly `0`** (achieved by always probing, whereas hedging
   `(betTrue, betFalse)` gets `-1`);
2. Optimal rectangularized value is **exactly `0`** (while `tigerProbeExploitPolicy` collapses to
   `-1` when Murphy forgets `θ` at step 2!);
3. Optimal persistent-parameter closed-loop value is **exactly `+1`** (achieved by
   `tigerProbeExploitPolicy`), strictly beating both `0` benchmarks! -/
theorem bench_coupled_tiger_learning :
    tigerPOMDP.optOpenLoopVal tigerInitS 2 = 0 ∧
    tigerPOMDP.openLoopVal tigerInitS ![.betTrue, .betFalse] = -1 ∧
    tigerPOMDP.optRectPolicyVal tigerInitS 2 = 0 ∧
    tigerPOMDP.rectPolicyVal tigerInitS tigerProbeExploitPolicy = -1 ∧
    tigerPOMDP.closedLoopVal tigerInitS tigerProbeExploitPolicy = 1 ∧
    tigerPOMDP.optClosedLoopVal tigerInitS 2 = 1 := by
  have hol_probe : tigerPOMDP.openLoopVal tigerInitS (fun _ : Fin 2 => .probe) = 0 := by
    unfold CoupledInfraPOMDP.openLoopVal
    rw [openLoopToObsPolicy_two, tiger_closedLoopVal_eq,
      tiger_policyStateVal_2step, tiger_policyStateVal_2step]
    norm_num [tigerRew]
  have hopt_ol : tigerPOMDP.optOpenLoopVal tigerInitS 2 = 0 := by
    apply le_antisymm
    · exact finMax_le_iff.mpr tiger_openLoop_le_zero
    · rw [← hol_probe]
      exact le_finMax (fun ol : Fin 2 → TigerAction => tigerPOMDP.openLoopVal tigerInitS ol)
        (fun _ => .probe)
  have hol_hedge : tigerPOMDP.openLoopVal tigerInitS ![.betTrue, .betFalse] = -1 := by
    unfold CoupledInfraPOMDP.openLoopVal
    rw [openLoopToObsPolicy_two, tiger_closedLoopVal_eq,
      tiger_policyStateVal_2step, tiger_policyStateVal_2step]
    norm_num [tigerRew]
  have hrect_probe : tigerPOMDP.rectPolicyVal tigerInitS tigerAlwaysProbePolicy = 0 := by
    unfold tigerAlwaysProbePolicy
    rw [tiger_rectPolicyVal_eq, tiger_rectPolicyStateVal_2step, tiger_rectPolicyStateVal_2step]
    norm_num [tigerRew]
  have hopt_rect : tigerPOMDP.optRectPolicyVal tigerInitS 2 = 0 := by
    apply le_antisymm
    · exact finMax_le_iff.mpr tiger_rect_le_zero
    · rw [← hrect_probe]
      exact le_finMax
        (fun π : ObsPolicy TigerAction Bool 2 => tigerPOMDP.rectPolicyVal tigerInitS π)
        tigerAlwaysProbePolicy
  have hrect_pe : tigerPOMDP.rectPolicyVal tigerInitS tigerProbeExploitPolicy = -1 := by
    unfold tigerProbeExploitPolicy
    rw [tiger_rectPolicyVal_eq, tiger_rectPolicyStateVal_2step, tiger_rectPolicyStateVal_2step]
    norm_num [tigerRew]
  have hopt_cl : tigerPOMDP.optClosedLoopVal tigerInitS 2 = 1 := by
    apply le_antisymm
    · exact finMax_le_iff.mpr tiger_closedLoop_le_one
    · rw [← tiger_probeExploit_closedLoopVal]
      exact le_finMax
        (fun π : ObsPolicy TigerAction Bool 2 => tigerPOMDP.closedLoopVal tigerInitS π)
        tigerProbeExploitPolicy
  exact ⟨hopt_ol, hol_hedge, hopt_rect, hrect_pe, tiger_probeExploit_closedLoopVal, hopt_cl⟩

/-- Event `E₂ := (· = .H₁)` for the 2-step `infraUpdate` chain benchmark on `CoinWorld`. -/
def isH₁ (w : CoinWorld) : Prop := w = .H₁

instance : DecidablePred isH₁ := fun w => inferInstanceAs (Decidable (w = .H₁))

/-- **Kernel-Verified 2-Step Sequential `infraUpdate` Chain Benchmark
(`bench_infraUpdate_2step_chain`)**:
Chains `E₁ = isHeads` (`u_off1 = 1`, `Z₁ = 1/2`) followed by `E₂ = isH₁` (`u_off2 = 2`, `Z₂ = 1/2`)
on `coinCredal` (where Murphy's second measure `μ₂ = (0, 1/4, 3/4)` assigns **zero mass** to `E₂`
yet tracks exact off-history utility via its affine offset `b`!), verifying:
1. Ex-ante values `coinCredal.eval f = 5/4` and `coinCredal.eval g = 1/2` (`g < f`);
2. After 2 sequential `infraUpdate`s (`Z₁ * Z₂ = 1/4`), updated values are `5` and `2`,
   satisfying exact ex-ante scaling `5/4 = (1/4) * 5` and `1/2 = (1/4) * 2` via
   `coupled_infraUpdate_chain_exact`;
3. Strict preference ranking `g < f` is preserved identically after the 2-step chain (`2 < 5`)! -/
theorem bench_infraUpdate_2step_chain :
    let u_off1 : CoinWorld → ℚ := fun _ => 1
    let u_off2 : CoinWorld → ℚ := fun _ => 2
    let f : CoinWorld → ℚ := fun | .H₁ => 4 | .H₂ => 2 | .T => 1
    let g : CoinWorld → ℚ := fun | .H₁ => 0 | .H₂ => 2 | .T => 1
    let Θ₂ := (coinCredal.infraUpdate isHeads u_off1 (1 / 2) (by norm_num)).infraUpdate
      isH₁ u_off2 (1 / 2) (by norm_num)
    coinCredal.eval f = 5 / 4 ∧
    coinCredal.eval g = 1 / 2 ∧
    Θ₂.eval f = 5 ∧
    Θ₂.eval g = 2 ∧
    coinCredal.eval f = ((1 / 2 : ℚ) * (1 / 2)) * Θ₂.eval f ∧
    coinCredal.eval g = ((1 / 2 : ℚ) * (1 / 2)) * Θ₂.eval g ∧
    Θ₂.eval g < Θ₂.eval f := by
  intro u_off1 u_off2 f g Θ₂
  have hsum : ∀ h : CoinWorld → ℚ, (∑ w : CoinWorld, h w) = h .H₁ + h .H₂ + h .T := by
    intro h
    change Finset.sum {.H₁, .H₂, .T} h = _
    simp [add_assoc]
  have hf_ex : coinCredal.eval f = 5 / 4 := by
    simp only [InfraDist.eval, AMeasure.eval, coinCredal, finMin_bool, hsum, f]
    norm_num
  have hg_ex : coinCredal.eval g = 1 / 2 := by
    simp only [InfraDist.eval, AMeasure.eval, coinCredal, finMin_bool, hsum, g]
    norm_num
  have hf_chain : coinCredal.eval f = ((1 / 2 : ℚ) * (1 / 2)) * Θ₂.eval f :=
    coupled_infraUpdate_chain_exact coinCredal isHeads isH₁ u_off1 u_off2 f
      (fun w hw => by cases w <;> simp [isHeads, f, u_off1] at hw ⊢)
      (fun w h1 h2 => by cases w <;> simp [isHeads, isH₁, f, u_off2] at h1 h2 ⊢)
      (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  have hg_chain : coinCredal.eval g = ((1 / 2 : ℚ) * (1 / 2)) * Θ₂.eval g :=
    coupled_infraUpdate_chain_exact coinCredal isHeads isH₁ u_off1 u_off2 g
      (fun w hw => by cases w <;> simp [isHeads, g, u_off1] at hw ⊢)
      (fun w h1 h2 => by cases w <;> simp [isHeads, isH₁, g, u_off2] at h1 h2 ⊢)
      (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  have hf2 : Θ₂.eval f = 5 := by linarith
  have hg2 : Θ₂.eval g = 2 := by linarith
  exact ⟨hf_ex, hg_ex, hf2, hg2, hf_chain, hg_chain, by linarith⟩

end Benchmarks

end Rati.LogicalInduction.InfraPOMDPLearning
