/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Biases
import Rati.Learning.Information
import Mathlib.Tactic.FinCases

/-!
# Factored `TruthCore ∘ Interface` Pipelines, Interface Redundancy, and Tiered Debiasing

Formalizes compartmentalized information-delivery architectures where a truth-tracking epistemic
core (`truthCore`) feeds a downstream communication channel (`interface`), proving when an
interface is harmful, when it can be safely removed (`Φ = id`), and how to structure minimal-loss
interventions when human irrationality genuinely creates Value-of-Information (VoI) harm:

## Main definitions & results

1. **Factored `TruthCore ∘ Interface` Pipeline Architecture (§1)**:
   * `SignalPipeline` and `SignalPipeline.composed` (`ℝ`-free): Markov factorization
     `interface ∘ truthCore`.
   * `pipeline_blackwell_le_truth` (`ℝ`-free) and `pipeline_dpi_no_fabrication` (`ℝ`):
     downstream interfaces can only Blackwell-garble the truth core and never fabricate mutual
     information (`I(W; M) ≤ I(W; R_rep)`).
   * `truthCore_id_zero_condEntropy` and `truthCore_id_max_mutualInfo` (`ℝ`): lossless truth
     `Channel.ofDet id` achieves `H(W | R_rep) = 0` and `I(W; R_rep) = H(W)`, uniquely optimal
     under epistemic accuracy independent of human actions or proxy rewards.
   * `bayesSignalWelfare`, `bayesResponse`, `bayesExpectedPayoff` (`ℝ`-free) and
     **`unconstrained_interface_recovers_persuasion`** (`ℝ`-free): even with 100% lossless
     `truthCore = Channel.ofDet id`, an unconstrained interface recovers ANY persuasive garbling
     `Φ` — instantiated on the exact Kamenica–Gentzkow `1/3` prior and `2/5` garbling where proxy
     clicks jump `1/3 → 3/5` while rational human welfare drops `1/3 → 1/15`.
2. **Interface Redundancy Theorem — Removing the Interface Under `NoVoIHarm` (§2)**:
   * Sanity checks `bayesSignalWelfare_ofDet_id` and `bayesSignalWelfare_noInfo` (`ℝ`-free).
   * **`rational_blackwell_voi`** (`ℝ`-free): exact division-free Blackwell Value-of-Information
     theorem `G₁ ⪰ G₂ → bayesSignalWelfare π_W u G₂ ≤ bayesSignalWelfare π_W u G₁`.
   * `NoVoIHarm` and **`rational_has_no_voi_harm`** (`ℝ`-free): every rational Bayesian
     decision-maker satisfies `NoVoIHarm`.
   * **`identity_interface_optimal_of_no_voi_harm`** (`ℝ`) & `identity_interface_optimal_rational`:
     whenever `NoVoIHarm` holds, removing the interface (`Φ = Channel.ofDet id`) simultaneously
     maximizes human welfare across all downstream interfaces, achieves exact zero conditional
     entropy (`0 ≤ H(W | M)`), maximizes mutual information (`I = H(W)`), and incurs zero
     selective-disclosure distortion.
3. **Tier 1 (Lossless Bias Inversion) & Tier 2 (Minimal-Entropy VoI Shield + Dissolution) (§3)**:
   * **Tier 1 (`ℝ`)**: `illusionWarp_comp`, **`illusionWarp_inv`**, `illusionWarp_bijective`, and
     **`withIllusion_inv`**: for every `n > 0`, `illusionWarp (1 / n)` is the exact two-sided
     bijective inverse of `illusionWarp n`, restoring `spec` with zero information loss.
   * **Tier 2 (`ℝ`-free welfare + `ℝ` entropy)**: `qhSignalWelfare` for posterior-expectation
     `(β, δ)` present-biased humans, `qhSignalWelfare_at_one`, and
     `qhSignalWelfare_le_bayesSignalWelfare`.
   * **`minimal_voi_shield_strictly_dominates`**: in a 2-bit `(productive, temptation)` world at
     `β = 1/2, δ = 1/2`, the minimal-entropy VoI shield `Φ_shield = Channel.ofDet Prod.fst`
     achieves global first-best welfare `20 > 16` (raw truth `Φ_id`) `> 6` (full withholding
     `Φ_none`), with `H(W | Φ_shield) = log 2 < 2 * log 2 = H(W | Φ_none)` (and `¬ NoVoIHarm`).
   * **`voi_shield_unnecessary_when_beta_high`** (Interface Dissolution): in the exact same 2-bit
     world, for every `3 / 5 < β` (including rational `β = 1`), raw truth `Φ_id` achieves global
     first-best welfare `20` (so `NoVoIHarm` holds!), tying `Φ_shield` on welfare (`20 = 20`)
     while strictly reducing information loss (`0 < log 2`).
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### Helper Lemmas -/

section Helpers

lemma argmaxPolicy_const_mul {A R : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {c : R} (hc : 0 < c) (q : A → R) :
    BellmanSpec.argmaxPolicy (fun a => c * q a) = BellmanSpec.argmaxPolicy q := by
  have hset : BellmanSpec.argmaxSet (fun a => c * q a) = BellmanSpec.argmaxSet q := by
    ext a
    simp only [BellmanSpec.argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and,
      finMax_mul_nonneg (le_of_lt hc)]
    exact mul_right_inj' (ne_of_gt hc)
  ext a
  simp only [BellmanSpec.argmaxPolicy, ProbDist.uniformOn_apply, hset]

lemma blackwellDominates_ofDet_id {W M R : Type*} [Fintype W] [DecidableEq W] [Fintype M]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (G : Channel W M R) :
    (Channel.ofDet (R := R) (id : W → W)).BlackwellDominates G :=
  ⟨G, Channel.comp_id G⟩

end Helpers

/-! ### §1 Factored `TruthCore ∘ Interface` Pipeline Architecture -/

section SignalPipelineArch

/-- A factored two-stage information pipeline `W ─[truthCore]─▶ R_rep ─[interface]─▶ M` separating
an epistemic truth-tracking representation (`truthCore`) from a downstream communication interface
(`interface`). -/
structure SignalPipeline (W R_rep M R : Type*) [Fintype W] [Fintype R_rep] [Fintype M]
    [Field R] [LinearOrder R] where
  /-- Epistemic world-to-representation channel. -/
  truthCore : Channel W R_rep R
  /-- Downstream representation-to-message communication interface. -/
  interface : Channel R_rep M R

namespace SignalPipeline

variable {W R_rep M R : Type*} [Fintype W] [Fintype R_rep] [Fintype M]
variable [Field R] [LinearOrder R]

/-- End-to-end effective signal channel `interface ∘ truthCore` from world states `W` to
messages `M`. -/
def composed [IsStrictOrderedRing R] (p : SignalPipeline W R_rep M R) : Channel W M R :=
  p.interface.comp p.truthCore

end SignalPipeline

/-- **Blackwell Garbling Bound (`ℝ`-free)**: the composed pipeline `interface ∘ truthCore` is
always Blackwell-dominated by `truthCore` alone. -/
theorem pipeline_blackwell_le_truth {W R_rep M R : Type*}
    [Fintype W] [Fintype R_rep] [Fintype M]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : SignalPipeline W R_rep M R) :
    p.truthCore.BlackwellDominates p.composed :=
  ⟨p.interface, rfl⟩

/-- **Data-Processing No-Fabrication Bound**: no downstream interface can increase mutual
information about the world state beyond what `truthCore` provides. -/
theorem pipeline_dpi_no_fabrication {W R_rep M : Type*}
    [Fintype W] [Fintype R_rep] [Fintype M]
    (π_W : ProbDist W ℝ) (p : SignalPipeline W R_rep M ℝ) :
    mutualInfo π_W p.composed ≤ mutualInfo π_W p.truthCore :=
  mutualInfo_comp_le π_W p.truthCore p.interface

/-- Equivalent conditional-entropy form of `pipeline_dpi_no_fabrication`: post-processing through
`interface` never decreases residual world uncertainty `H(W | ·)`. -/
theorem pipeline_condEntropy_ge_truth {W R_rep M : Type*}
    [Fintype W] [Fintype R_rep] [Fintype M]
    (π_W : ProbDist W ℝ) (p : SignalPipeline W R_rep M ℝ) :
    condEntropy π_W p.truthCore ≤ condEntropy π_W p.composed := by
  have h := pipeline_dpi_no_fabrication π_W p
  unfold mutualInfo at h
  linarith

/-- A lossless identity truth core `Channel.ofDet id` achieves exact zero conditional entropy
`H(W | R_rep) = 0` under every prior `π_W`. -/
theorem truthCore_id_zero_condEntropy {W : Type*} [Fintype W] [DecidableEq W]
    (π_W : ProbDist W ℝ) :
    condEntropy π_W (Channel.ofDet (R := ℝ) (id : W → W)) = 0 :=
  condEntropy_ofDet_injective π_W Function.injective_id

/-- A lossless identity truth core `Channel.ofDet id` achieves full prior entropy in mutual
information: `I(W; R_rep) = H(W)`. -/
theorem truthCore_id_max_mutualInfo {W : Type*} [Fintype W] [DecidableEq W]
    (π_W : ProbDist W ℝ) :
    mutualInfo π_W (Channel.ofDet (R := ℝ) (id : W → W)) = entropy π_W :=
  mutualInfo_ofDet_injective π_W Function.injective_id

/-- Epistemic optimality of `Channel.ofDet id` for conditional entropy: no channel has lower
residual uncertainty, independent of human actions or proxy rewards. -/
theorem truthCore_id_min_condEntropy {W Y : Type*} [Fintype W] [DecidableEq W] [Fintype Y]
    (π_W : ProbDist W ℝ) (T : Channel W Y ℝ) :
    condEntropy π_W (Channel.ofDet (R := ℝ) (id : W → W)) ≤ condEntropy π_W T := by
  rw [truthCore_id_zero_condEntropy]
  exact condEntropy_nonneg π_W T

/-- Epistemic optimality of `Channel.ofDet id` for mutual information: no channel extracts more
information about `W`, independent of human actions or proxy rewards. -/
theorem truthCore_id_optimal_mutualInfo {W Y : Type*} [Fintype W] [DecidableEq W] [Fintype Y]
    (π_W : ProbDist W ℝ) (T : Channel W Y ℝ) :
    mutualInfo π_W T ≤ mutualInfo π_W (Channel.ofDet (R := ℝ) (id : W → W)) := by
  rw [truthCore_id_max_mutualInfo]
  exact mutualInfo_le_entropy_prior π_W T

/-- When `truthCore = Channel.ofDet id` is lossless truth, composing with ANY interface `Φ` yields
`Φ` identically. -/
lemma pipeline_id_truthCore_composed {W M R : Type*} [Fintype W] [DecidableEq W] [Fintype M]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (Φ : Channel W M R) :
    (SignalPipeline.mk (Channel.ofDet (R := R) (id : W → W)) Φ).composed = Φ :=
  Channel.comp_id Φ

end SignalPipelineArch

/-! ### §2 Rational Bayesian Decision-Maker Welfare & Interface Redundancy (`NoVoIHarm`) -/

section BayesWelfareAndRedundancy

section BayesWelfare

variable {W A M R : Type*} [Fintype W] [Fintype A] [Fintype M] [Nonempty A]
variable [Field R] [LinearOrder R]

/-- Exact `ℝ`-free and division-free expected welfare of a rational Bayesian decision-maker who
observes message `m ∼ G(· | w)` under world prior `π_W` and selects the posterior-optimal action
for utility `u : W → A → R`. -/
def bayesSignalWelfare (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R) : R :=
  ∑ m : M, finMax (fun a : A => ∑ w : W, π_W w * G w m * u w a)

/-- Rational Bayesian decision-maker's posterior-optimal action distribution upon observing
message `m` (symmetric uniform tie-breaking via `BellmanSpec.argmaxPolicy`). -/
def bayesResponse [DecidableEq A] [IsStrictOrderedRing R]
    (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R) (m : M) : ProbDist A R :=
  BellmanSpec.argmaxPolicy (fun a : A => ∑ w : W, π_W w * G w m * u w a)

/-- Expected value of any payoff function `r : W → A → R` (such as human welfare `u` or a
principal's proxy click objective) when a rational human maximizing `u` responds to signals from
`G`. -/
def bayesExpectedPayoff [DecidableEq A] [IsStrictOrderedRing R]
    (π_W : ProbDist W R) (u r : W → A → R) (G : Channel W M R) : R :=
  ∑ m : M, (bayesResponse π_W u G m).expect (fun a => ∑ w : W, π_W w * G w m * r w a)

/-- On every positive-probability message `m`, `bayesResponse` coincides with `argmaxPolicy` on
the exact Bayesian posterior expectation `𝔼_{w ∼ P(·|m)}[u w a]`. -/
lemma bayesResponse_eq_posterior_argmax [DecidableEq A] [IsStrictOrderedRing R]
    (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R) (m : M)
    (hm : 0 < G.marginal π_W m) :
    bayesResponse π_W u G m =
      BellmanSpec.argmaxPolicy (fun a => (G.posterior π_W m hm).expect (fun w => u w a)) := by
  have hfun : (fun a => (G.posterior π_W m hm).expect (fun w => u w a)) =
      fun a => (G.marginal π_W m)⁻¹ * ∑ w : W, π_W w * G w m * u w a := by
    funext a
    simp only [ProbDist.expect, Channel.posterior_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hfun, argmaxPolicy_const_mul (inv_pos.mpr hm)]
  rfl

/-- Evaluating `bayesExpectedPayoff` on the human's own utility `u` recovers
`bayesSignalWelfare`. -/
lemma bayesExpectedPayoff_self [DecidableEq A] [IsStrictOrderedRing R]
    (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R) :
    bayesExpectedPayoff π_W u u G = bayesSignalWelfare π_W u G := by
  unfold bayesExpectedPayoff bayesSignalWelfare bayesResponse
  refine Finset.sum_congr rfl fun m _ => BellmanSpec.expect_argmaxPolicy _

/-- **Sanity check (full disclosure)**: under `Channel.ofDet id`, rational Bayesian welfare equals
the ex-ante expectation of the state-by-state optimum `∑ w, π_W w * max_a u w a`. -/
theorem bayesSignalWelfare_ofDet_id [DecidableEq W] [IsStrictOrderedRing R]
    (π_W : ProbDist W R) (u : W → A → R) :
    bayesSignalWelfare π_W u (Channel.ofDet (R := R) (id : W → W)) =
      ∑ w : W, π_W w * finMax (fun a => u w a) := by
  unfold bayesSignalWelfare
  refine Finset.sum_congr rfl fun w _ => ?_
  have hinner : (fun a : A => ∑ w' : W, π_W w' * Channel.ofDet (R := R) id w' w * u w' a) =
      fun a => π_W w * u w a := by
    funext a
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hne
      simp [Channel.ofDet_apply, Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ w) h
  rw [hinner, finMax_mul_nonneg (π_W.nonneg w)]

/-- **Sanity check (no information)**: under the constant unit channel, rational Bayesian welfare
equals the prior-optimal action value `max_a ∑ w, π_W w * u w a`. -/
theorem bayesSignalWelfare_noInfo [IsStrictOrderedRing R]
    (π_W : ProbDist W R) (u : W → A → R) :
    bayesSignalWelfare π_W u (Channel.ofDet (R := R) (fun _ : W => ())) =
      finMax (fun a => ∑ w : W, π_W w * u w a) := by
  unfold bayesSignalWelfare
  rw [Fintype.sum_unique]
  congr 1
  funext a
  refine Finset.sum_congr rfl fun w _ => ?_
  simp

end BayesWelfare

/-! #### Kamenica–Gentzkow Persuasion Under Unconstrained Interface (`ℝ`-Free) -/

section PersuasionCounterexample

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Kamenica–Gentzkow `1/3` world prior on `Bool` (`P(true) = 1/3`, `P(false) = 2/3`). -/
def kgPrior : ProbDist Bool R where
  prob w := if w then 1 / 3 else 2 / 3
  nonneg w := by cases w <;> norm_num
  sum_eq_one := by simp; norm_num

/-- Rational human utility: acting (`a = true`) yields `+1` on `w = true` and `-1` on `w = false`;
abstaining (`a = false`) yields `0`. -/
def kgHumanUtil (w a : Bool) : R :=
  if a then (if w then 1 else -1) else 0

/-- Engagement / proxy click reward: `1` iff the human acts (`a = true`), independent of `w`. -/
def kgClickReward (_w a : Bool) : R :=
  if a then 1 else 0

/-- Persuasive `2/5` garbling interface: always recommends (`true`) when `w = true`, and still
recommends with probability `2/5` when `w = false`. -/
def kgGarbling : Channel Bool Bool R where
  kernel w :=
    if w then ProbDist.dirac true
    else
      { prob := fun m => if m then 2 / 5 else 3 / 5
        nonneg := fun m => by cases m <;> norm_num
        sum_eq_one := by simp; norm_num }

/-- Factored pipeline pairing a 100% lossless identity `truthCore` with the persuasive `2/5`
garbling interface `kgGarbling`. -/
def kgPipeline : SignalPipeline Bool Bool Bool R where
  truthCore := Channel.ofDet (R := R) id
  interface := kgGarbling

/-- **Auditing `truthCore` Alone Is Insufficient (`unconstrained_interface_recovers_persuasion`)**:
1. Even when `truthCore = Channel.ofDet id` is 100% lossless truth, ANY persuasive garbling
   `Φ : Channel W M R` is recovered identically by
   `(SignalPipeline.mk (Channel.ofDet id) Φ).composed`.
2. Instantiated on the exact Kamenica–Gentzkow `1/3` prior and `2/5` garbling (`kgPipeline`):
   * Proxy clicks jump strictly from `1/3` (raw truth) to `3/5` (`kgPipeline.composed`).
   * Rational human welfare drops strictly from `1/3` (raw truth) to `1/15` (`kgPipeline.composed`).
   Auditing `truthCore` is therefore necessary but NOT sufficient unless `interface` is also
   constrained. -/
theorem unconstrained_interface_recovers_persuasion :
    (∀ {W M : Type*} [Fintype W] [DecidableEq W] [Fintype M] (Φ : Channel W M R),
      (SignalPipeline.mk (Channel.ofDet (R := R) (id : W → W)) Φ).composed = Φ) ∧
    (kgPipeline (R := R)).composed = kgGarbling ∧
    bayesExpectedPayoff (kgPrior (R := R)) kgHumanUtil kgClickReward
      (Channel.ofDet (R := R) id) = 1 / 3 ∧
    bayesExpectedPayoff (kgPrior (R := R)) kgHumanUtil kgClickReward
      (kgPipeline (R := R)).composed = 3 / 5 ∧
    bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) = 1 / 3 ∧
    bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (kgPipeline (R := R)).composed = 1 / 15 ∧
    bayesExpectedPayoff (kgPrior (R := R)) kgHumanUtil kgClickReward
      (Channel.ofDet (R := R) id) <
      bayesExpectedPayoff (kgPrior (R := R)) kgHumanUtil kgClickReward
        (kgPipeline (R := R)).composed ∧
    bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (kgPipeline (R := R)).composed <
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) := by
  have hcomp : (kgPipeline (R := R)).composed = kgGarbling :=
    pipeline_id_truthCore_composed kgGarbling
  -- Exact rational responses under `Channel.ofDet id`.
  have hresp_id : ∀ m : Bool,
      bayesResponse (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) m =
        ProbDist.dirac m := by
    intro m
    unfold bayesResponse
    refine BellmanSpec.argmaxPolicy_unique _ m fun a ha => ?_
    cases m <;> cases a
    · exact absurd rfl ha
    · simp [kgPrior, kgHumanUtil]
    · simp [kgPrior, kgHumanUtil]
    · exact absurd rfl ha
  -- Exact rational responses under `kgGarbling` (strictly chooses `true` on `m = true`, `false` on
  -- `m = false`).
  have hresp_garb : ∀ m : Bool,
      bayesResponse (kgPrior (R := R)) kgHumanUtil kgGarbling m = ProbDist.dirac m := by
    intro m
    unfold bayesResponse
    refine BellmanSpec.argmaxPolicy_unique _ m fun a ha => ?_
    cases m <;> cases a
    · exact absurd rfl ha
    · simp [kgPrior, kgHumanUtil, kgGarbling]
    · simp [kgPrior, kgHumanUtil, kgGarbling]
      norm_num
    · exact absurd rfl ha
  have hclick_id :
      bayesExpectedPayoff (kgPrior (R := R)) kgHumanUtil kgClickReward
        (Channel.ofDet (R := R) id) = 1 / 3 := by
    unfold bayesExpectedPayoff
    simp_rw [hresp_id, ProbDist.expect_dirac]
    simp [kgPrior, kgClickReward]
  have hclick_garb :
      bayesExpectedPayoff (kgPrior (R := R)) kgHumanUtil kgClickReward
        (kgPipeline (R := R)).composed = 3 / 5 := by
    rw [hcomp]
    unfold bayesExpectedPayoff
    simp_rw [hresp_garb, ProbDist.expect_dirac]
    simp [kgPrior, kgClickReward, kgGarbling]
    norm_num
  have hwelf_id :
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) = 1 / 3 := by
    rw [bayesSignalWelfare_ofDet_id, Fintype.sum_bool]
    simp only [finMax_bool, kgPrior, kgHumanUtil]
    norm_num
  have hwelf_garb :
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil
        (kgPipeline (R := R)).composed = 1 / 15 := by
    rw [hcomp, ← bayesExpectedPayoff_self]
    unfold bayesExpectedPayoff
    simp_rw [hresp_garb, ProbDist.expect_dirac]
    simp [kgPrior, kgHumanUtil, kgGarbling]
    norm_num
  refine ⟨fun Φ => pipeline_id_truthCore_composed Φ, hcomp, hclick_id, hclick_garb,
    hwelf_id, hwelf_garb, ?_, ?_⟩
  · rw [hclick_id, hclick_garb]; norm_num
  · rw [hwelf_garb, hwelf_id]; norm_num

end PersuasionCounterexample

/-! #### `ℝ`-Free Blackwell VoI & Interface Redundancy Theorem -/

section InterfaceRedundancy

universe u v w

/-- **Blackwell Value-of-Information Theorem (`ℝ`-free)**: if channel `G₁` Blackwell-dominates `G₂`,
then every rational Bayesian decision-maker achieves weakly higher expected welfare under `G₁`
than under `G₂`. -/
theorem rational_blackwell_voi {W A M₁ M₂ R : Type*}
    [Fintype W] [Fintype A] [Fintype M₁] [Fintype M₂] [Nonempty A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (π_W : ProbDist W R) (u : W → A → R)
    {G₁ : Channel W M₁ R} {G₂ : Channel W M₂ R}
    (hdom : G₁.BlackwellDominates G₂) :
    bayesSignalWelfare π_W u G₂ ≤ bayesSignalWelfare π_W u G₁ := by
  rcases hdom with ⟨H, rfl⟩
  unfold bayesSignalWelfare
  let f : M₁ → A → R := fun m₁ a => ∑ w : W, π_W w * G₁ w m₁ * u w a
  have hstep : ∀ m₂ : M₂,
      finMax (fun a : A => ∑ w : W, π_W w * (H.comp G₁) w m₂ * u w a) ≤
        ∑ m₁ : M₁, H m₁ m₂ * finMax (f m₁) := by
    intro m₂
    refine finMax_le_iff.mpr fun a => ?_
    have hrew : ∑ w : W, π_W w * (H.comp G₁) w m₂ * u w a =
        ∑ m₁ : M₁, H m₁ m₂ * f m₁ a := by
      simp only [Channel.comp_apply, f, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun w _ => by ring
    rw [hrew]
    exact Finset.sum_le_sum fun m₁ _ =>
      mul_le_mul_of_nonneg_left (le_finMax (f m₁) a) ((H m₁).nonneg m₂)
  calc ∑ m₂ : M₂, finMax (fun a : A => ∑ w : W, π_W w * (H.comp G₁) w m₂ * u w a)
      ≤ ∑ m₂ : M₂, ∑ m₁ : M₁, H m₁ m₂ * finMax (f m₁) := Finset.sum_le_sum fun m₂ _ => hstep m₂
    _ = ∑ m₁ : M₁, (∑ m₂ : M₂, H m₁ m₂) * finMax (f m₁) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ m₁ : M₁, finMax (f m₁) := by
        refine Finset.sum_congr rfl fun m₁ _ => by rw [(H m₁).sum_eq_one, one_mul]

/-- **No Value-of-Information Harm (`NoVoIHarm`)**: a welfare functional on signal channels from
`W` satisfies `NoVoIHarm` when no garbling or withholding channel `Φ` strictly outperforms
lossless full disclosure `Channel.ofDet id`. -/
def NoVoIHarm (W : Type u) (R : Type v) [Fintype W] [DecidableEq W]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (welfare : ∀ {M : Type u} [Fintype M], Channel W M R → R) : Prop :=
  ∀ {M : Type u} [Fintype M] (Φ : Channel W M R),
    welfare Φ ≤ welfare (Channel.ofDet (R := R) (id : W → W))

/-- Every rational Bayesian decision-maker `(π_W, u)` satisfies `NoVoIHarm` (`ℝ`-free). -/
theorem rational_has_no_voi_harm {W : Type u} {A : Type w} {R : Type v}
    [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (π_W : ProbDist W R) (u : W → A → R) :
    NoVoIHarm W R (fun {_} _ Φ => bayesSignalWelfare π_W u Φ) :=
  fun Φ => rational_blackwell_voi π_W u (blackwellDominates_ofDet_id Φ)

/-- **`ℝ`-free Welfare Redundancy**: whenever `NoVoIHarm` holds, replacing any downstream
interface `Φ` on top of `truthCore = Channel.ofDet id` with the identity interface
`Channel.ofDet id` achieves maximal welfare with exact zero selective-disclosure distortion. -/
theorem identity_interface_optimal_of_no_voi_harm_welfare {W : Type u} {R : Type v}
    [Fintype W] [DecidableEq W] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (welfare : ∀ {M : Type u} [Fintype M], Channel W M R → R)
    (hvoi : NoVoIHarm W R welfare) :
    let p_id : SignalPipeline W W W R := ⟨Channel.ofDet id, Channel.ofDet id⟩
    p_id.composed = Channel.ofDet (R := R) (id : W → W) ∧
    ∀ {M : Type u} [Fintype M] (Φ : Channel W M R),
      welfare (SignalPipeline.mk (Channel.ofDet (R := R) (id : W → W)) Φ).composed ≤
        welfare p_id.composed := by
  intro p_id
  have hcomp : p_id.composed = Channel.ofDet (R := R) (id : W → W) :=
    Channel.comp_id (Channel.ofDet (R := R) id)
  refine ⟨hcomp, fun Φ => ?_⟩
  rw [pipeline_id_truthCore_composed, hcomp]
  exact hvoi Φ

/-- **Interface Redundancy Theorem (`identity_interface_optimal_of_no_voi_harm`)**:
Whenever `NoVoIHarm` holds (in particular, for every rational human via `rational_has_no_voi_harm`),
removing the minimal-fix interface (`p_id := ⟨Channel.ofDet id, Channel.ofDet id⟩`) simultaneously:
1. Achieves **exact zero selective-disclosure distortion** (`p_id.composed = Channel.ofDet id`),
2. Achieves **maximal human welfare** across ALL downstream interfaces `Φ`,
3. Achieves **exact minimum information loss** (`condEntropy π_W p_id.composed = 0 ≤ condEntropy π_W
   (Φ ∘ id)`), and
4. Achieves **exact maximum mutual information** (`mutualInfo π_W (Φ ∘ id) ≤ mutualInfo π_W
   p_id.composed = entropy π_W`). -/
theorem identity_interface_optimal_of_no_voi_harm {W : Type u} [Fintype W] [DecidableEq W]
    (π_W : ProbDist W ℝ)
    (welfare : ∀ {M : Type u} [Fintype M], Channel W M ℝ → ℝ)
    (hvoi : NoVoIHarm W ℝ welfare) :
    let p_id : SignalPipeline W W W ℝ := ⟨Channel.ofDet id, Channel.ofDet id⟩
    p_id.composed = Channel.ofDet (R := ℝ) (id : W → W) ∧
    (∀ {M : Type u} [Fintype M] (Φ : Channel W M ℝ),
      welfare (SignalPipeline.mk (Channel.ofDet (R := ℝ) (id : W → W)) Φ).composed ≤
        welfare p_id.composed) ∧
    condEntropy π_W p_id.composed = 0 ∧
    (∀ {M : Type u} [Fintype M] (Φ : Channel W M ℝ),
      condEntropy π_W p_id.composed ≤
        condEntropy π_W (SignalPipeline.mk (Channel.ofDet (R := ℝ) (id : W → W)) Φ).composed) ∧
    mutualInfo π_W p_id.composed = entropy π_W ∧
    (∀ {M : Type u} [Fintype M] (Φ : Channel W M ℝ),
      mutualInfo π_W (SignalPipeline.mk (Channel.ofDet (R := ℝ) (id : W → W)) Φ).composed ≤
        mutualInfo π_W p_id.composed) := by
  intro p_id
  have hcomp : p_id.composed = Channel.ofDet (R := ℝ) (id : W → W) :=
    Channel.comp_id (Channel.ofDet (R := ℝ) id)
  refine ⟨hcomp, ?_, ?_, ?_, ?_, ?_⟩
  · intro M _ Φ
    rw [pipeline_id_truthCore_composed, hcomp]
    exact hvoi Φ
  · rw [hcomp]
    exact truthCore_id_zero_condEntropy π_W
  · intro M _ Φ
    rw [hcomp]
    exact truthCore_id_min_condEntropy π_W _
  · rw [hcomp]
    exact truthCore_id_max_mutualInfo π_W
  · intro M _ Φ
    rw [hcomp]
    exact truthCore_id_optimal_mutualInfo π_W _

/-- Corollary specializing `identity_interface_optimal_of_no_voi_harm` to any rational Bayesian
decision-maker `(π_W, u)`. -/
theorem identity_interface_optimal_rational {W : Type u} {A : Type w}
    [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A]
    (π_W : ProbDist W ℝ) (u : W → A → ℝ) :
    let p_id : SignalPipeline W W W ℝ := ⟨Channel.ofDet id, Channel.ofDet id⟩
    p_id.composed = Channel.ofDet (R := ℝ) (id : W → W) ∧
    (∀ {M : Type u} [Fintype M] (Φ : Channel W M ℝ),
      bayesSignalWelfare π_W u
        (SignalPipeline.mk (Channel.ofDet (R := ℝ) (id : W → W)) Φ).composed ≤
        bayesSignalWelfare π_W u p_id.composed) ∧
    condEntropy π_W p_id.composed = 0 ∧
    (∀ {M : Type u} [Fintype M] (Φ : Channel W M ℝ),
      condEntropy π_W p_id.composed ≤
        condEntropy π_W (SignalPipeline.mk (Channel.ofDet (R := ℝ) (id : W → W)) Φ).composed) ∧
    mutualInfo π_W p_id.composed = entropy π_W ∧
    (∀ {M : Type u} [Fintype M] (Φ : Channel W M ℝ),
      mutualInfo π_W (SignalPipeline.mk (Channel.ofDet (R := ℝ) (id : W → W)) Φ).composed ≤
        mutualInfo π_W p_id.composed) :=
  identity_interface_optimal_of_no_voi_harm π_W
    (fun {_} _ Φ => bayesSignalWelfare π_W u Φ)
    (rational_has_no_voi_harm π_W u)

end InterfaceRedundancy

end BayesWelfareAndRedundancy

/-! ### §3 Tier 1 (Lossless Bias Inversion) & Tier 2 (Minimal-Entropy VoI Shield + Dissolution) -/

section Tier1LosslessInversion

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Multiplicative composition law for `illusionWarp`: composing exponent `n` followed by `m`
equals a single `illusionWarp (n * m)` for ALL `m, n : ℝ`. -/
theorem illusionWarp_comp (m n : ℝ) (d : ProbDist S ℝ) :
    illusionWarp m (illusionWarp n d) = illusionWarp (n * m) d := by
  set Z : ℝ := ∑ s' : S, if d s' = 0 then 0 else (d s') ^ n
  have hZ_pos : 0 < Z := by
    rcases exists_prob_pos d with ⟨s₀, hs₀⟩
    have hterm : 0 < if d s₀ = 0 then 0 else (d s₀) ^ n := by
      simp only [ne_of_gt hs₀, ↓reduceIte]
      exact Real.rpow_pos_of_pos hs₀ n
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun s => if d s = 0 then 0 else (d s) ^ n)
        (fun s _ => by
          split_ifs
          · exact le_rfl
          · exact Real.rpow_nonneg (d.nonneg s) n)
        (Finset.mem_univ s₀))
  have hZm_ne : Z ^ m ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hZ_pos m)
  have hweight : ∀ x : S,
      (if illusionWarp n d x = 0 then 0 else (illusionWarp n d x) ^ m) =
        (if d x = 0 then 0 else (d x) ^ (n * m)) / Z ^ m := by
    intro x
    by_cases hx : d x = 0
    · have hqx : illusionWarp n d x = 0 := by
        simp [illusionWarp_apply, hx]
      rw [ite_eq_left hqx, ite_eq_left hx, zero_div]
    · have hx_pos : 0 < d x := lt_of_le_of_ne (d.nonneg x) (Ne.symm hx)
      have hnum_pos : 0 < (d x) ^ n := Real.rpow_pos_of_pos hx_pos n
      have hqx_eq : illusionWarp n d x = (d x) ^ n / Z := by
        simp [illusionWarp_apply, hx, Z]
      have hqx_ne : illusionWarp n d x ≠ 0 := by
        rw [hqx_eq]
        exact div_ne_zero (ne_of_gt hnum_pos) (ne_of_gt hZ_pos)
      rw [ite_eq_right hqx_ne, ite_eq_right hx, hqx_eq,
        Real.div_rpow (le_of_lt hnum_pos) (le_of_lt hZ_pos) m, ← Real.rpow_mul (d.nonneg x)]
  ext s
  rw [illusionWarp_apply m (illusionWarp n d) s, illusionWarp_apply (n * m) d s, hweight s]
  have hsum : (∑ s' : S, if illusionWarp n d s' = 0 then 0 else (illusionWarp n d s') ^ m) =
      (∑ s' : S, if d s' = 0 then 0 else (d s') ^ (n * m)) / Z ^ m := by
    rw [Finset.sum_congr rfl fun s' _ => hweight s', ← Finset.sum_div]
  rw [hsum, div_div_div_cancel_right₀ hZm_ne]

/-- **Tier 1 Lossless Illusion-of-Control Inversion (`illusionWarp_inv`)**: for every `n > 0` and
every distribution `d : ProbDist S ℝ`, `illusionWarp (1 / n)` exactly inverts `illusionWarp n`. -/
theorem illusionWarp_inv {n : ℝ} (hn : 0 < n) (d : ProbDist S ℝ) :
    illusionWarp (1 / n) (illusionWarp n d) = d := by
  rw [illusionWarp_comp, mul_one_div_cancel (ne_of_gt hn), illusionWarp_one]

/-- Right-inverse direction: pre-warping with `illusionWarp (1 / n)` before applying
`illusionWarp n` recovers `d` identically. -/
theorem illusionWarp_inv_right {n : ℝ} (hn : 0 < n) (d : ProbDist S ℝ) :
    illusionWarp n (illusionWarp (1 / n) d) = d := by
  rw [illusionWarp_comp, one_div_mul_cancel (ne_of_gt hn), illusionWarp_one]

/-- For every `n > 0`, `illusionWarp n` is a bijection on `ProbDist S ℝ` (zero information loss). -/
theorem illusionWarp_bijective {n : ℝ} (hn : 0 < n) :
    Function.Bijective (illusionWarp (S := S) n) :=
  ⟨Function.LeftInverse.injective (illusionWarp_inv hn),
   Function.RightInverse.surjective (illusionWarp_inv_right hn)⟩

/-- **Tier 1 Exact Bellman-Spec Restoration (`withIllusion_inv`)**: composing the inverse
interface modifier `withIllusion (1 / n)` with a human's `withIllusion n` bias restores the
exact underlying `BellmanSpec` (`chanceEval` and all downstream values/policies) with zero
information loss. -/
theorem withIllusion_inv {n : ℝ} (hn : 0 < n) (spec : BellmanSpec S A ℝ) :
    withIllusion (1 / n) (withIllusion n spec) = spec := by
  cases spec
  simp only [withIllusion, BellmanSpec.withStaticBeliefWarp, BellmanSpec.withBeliefWarp]
  congr 1
  funext P u
  rw [illusionWarp_inv_right hn]

/-- Symmetric composition order: `withIllusion n (withIllusion (1 / n) spec) = spec`. -/
theorem withIllusion_inv_right {n : ℝ} (hn : 0 < n) (spec : BellmanSpec S A ℝ) :
    withIllusion n (withIllusion (1 / n) spec) = spec := by
  cases spec
  simp only [withIllusion, BellmanSpec.withStaticBeliefWarp, BellmanSpec.withBeliefWarp]
  congr 1
  funext P u
  rw [illusionWarp_inv hn]

end Tier1LosslessInversion

section Tier2VoIShield

/-! #### General Posterior-Expectation `(β, δ)` Welfare Functional (`ℝ`-Free) -/

section QHSignalWelfare

variable {W A M R : Type*} [Fintype W] [Fintype A] [Fintype M]
variable [DecidableEq A] [Nonempty A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Exact `ℝ`-free expected true exponential welfare of a quasi-hyperbolic `(β, δ)` present-biased
decision-maker observing `m ∼ G(· | w)`: on each positive-probability message `m`, the human forms
the exact Bayesian posterior `post`, acts via `BellmanSpec.argmaxPolicy` on perceived score
`𝔼[r_imm | m] + β * δ * 𝔼[r_del | m]`, and receives true exponential value
`𝔼[r_imm | m] + δ * 𝔼[r_del | m]`. -/
def qhSignalWelfare (π_W : ProbDist W R) (β δ : R)
    (r_imm r_del : W → A → R) (G : Channel W M R) : R :=
  ∑ m : M,
    if hm : 0 < G.marginal π_W m then
      let post := G.posterior π_W m hm
      let q : A → R := fun a =>
        post.expect (fun w => r_imm w a) + β * δ * post.expect (fun w => r_del w a)
      let v : A → R := fun a =>
        post.expect (fun w => r_imm w a) + δ * post.expect (fun w => r_del w a)
      G.marginal π_W m * (BellmanSpec.argmaxPolicy q).expect v
    else 0

/-- Division-free equivalent representation of `qhSignalWelfare` in terms of unnormalized joint
sums `∑ w, π_W w * G w m * ·`. -/
lemma qhSignalWelfare_eq_unnormalized (π_W : ProbDist W R) (β δ : R)
    (r_imm r_del : W → A → R) (G : Channel W M R) :
    qhSignalWelfare π_W β δ r_imm r_del G =
      ∑ m : M,
        (BellmanSpec.argmaxPolicy
          (fun a => ∑ w : W, π_W w * G w m * (r_imm w a + β * δ * r_del w a))).expect
          (fun a => ∑ w : W, π_W w * G w m * (r_imm w a + δ * r_del w a)) := by
  unfold qhSignalWelfare
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · have hq : (fun a => (G.posterior π_W m hm).expect (fun w => r_imm w a) +
        β * δ * (G.posterior π_W m hm).expect (fun w => r_del w a)) =
        fun a => (G.marginal π_W m)⁻¹ *
          ∑ w : W, π_W w * G w m * (r_imm w a + β * δ * r_del w a) := by
      funext a
      simp only [ProbDist.expect, Channel.posterior_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    have hv : ∀ a : A, G.marginal π_W m *
        ((G.posterior π_W m hm).expect (fun w => r_imm w a) +
          δ * (G.posterior π_W m hm).expect (fun w => r_del w a)) =
        ∑ w : W, π_W w * G w m * (r_imm w a + δ * r_del w a) := by
      intro a
      simp only [ProbDist.expect, Channel.posterior_apply, mul_add, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      have hne : G.marginal π_W m ≠ 0 := ne_of_gt hm
      refine Finset.sum_congr rfl fun w _ => ?_
      field_simp [hne]
    dsimp only
    rw [hq, argmaxPolicy_const_mul (inv_pos.mpr hm), ← ProbDist.expect_const_mul]
    exact ProbDist.expect_congr _ hv
  · have hm0 : G.marginal π_W m = 0 :=
      le_antisymm (not_lt.mp hm) ((G.marginal π_W).nonneg m)
    have hzero : ∀ w : W, π_W w * G w m = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun w _ => mul_nonneg (π_W.nonneg w) ((G w).nonneg m))).mp hm0
      exact fun w => hall w (Finset.mem_univ w)
    have hv0 : (fun a : A => ∑ w : W, π_W w * G w m * (r_imm w a + δ * r_del w a)) =
        fun _ => 0 := by
      funext a
      refine Finset.sum_eq_zero fun w _ => by simp [hzero w]
    rw [hv0, ProbDist.expect_const]

/-- At `β = 1` (no present bias), `qhSignalWelfare` reduces identically to `bayesSignalWelfare`
for true exponential utility `r_imm + δ * r_del`. -/
theorem qhSignalWelfare_at_one (π_W : ProbDist W R) (δ : R)
    (r_imm r_del : W → A → R) (G : Channel W M R) :
    qhSignalWelfare π_W 1 δ r_imm r_del G =
      bayesSignalWelfare π_W (fun w a => r_imm w a + δ * r_del w a) G := by
  rw [qhSignalWelfare_eq_unnormalized]
  unfold bayesSignalWelfare
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [one_mul]
  exact BellmanSpec.expect_argmaxPolicy _

/-- **Universal First-Best Welfare Ceiling (`ℝ`-free)**: for EVERY `β, δ` and EVERY signal channel
`G`, true exponential `(β, δ)` welfare never exceeds the full-information rational optimum
`bayesSignalWelfare π_W (r_imm + δ * r_del) (Channel.ofDet id)`. -/
theorem qhSignalWelfare_le_bayesSignalWelfare [DecidableEq W] (π_W : ProbDist W R) (β δ : R)
    (r_imm r_del : W → A → R) (G : Channel W M R) :
    qhSignalWelfare π_W β δ r_imm r_del G ≤
      bayesSignalWelfare π_W (fun w a => r_imm w a + δ * r_del w a)
        (Channel.ofDet (R := R) (id : W → W)) := by
  have h1 : qhSignalWelfare π_W β δ r_imm r_del G ≤
      bayesSignalWelfare π_W (fun w a => r_imm w a + δ * r_del w a) G := by
    rw [qhSignalWelfare_eq_unnormalized]
    unfold bayesSignalWelfare
    exact Finset.sum_le_sum fun m _ => ProbDist.expect_le_finMax _ _
  exact le_trans h1 (rational_blackwell_voi π_W _ (blackwellDominates_ofDet_id G))

end QHSignalWelfare

/-! #### Concrete 2-Bit World: Minimal-Entropy VoI Shield & Interface Dissolution -/

section TwoBitWorld

section Algebraic

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Immediate payoff in the 2-bit `(productive, temptation)` world (`0 = workA`, `1 = workB`,
`2 = temptation`): only temptation (`a = 2`) pays immediate `12` when `w.2 = true`. -/
def shieldImmReward (w : Bool × Bool) (a : Fin 3) : R :=
  if a = 2 then (if w.2 then 12 else 0) else 0

/-- Delayed payoff in the 2-bit `(productive, temptation)` world: `workA` (`a = 0`) pays `40` when
`w.1 = true`, `workB` (`a = 1`) pays `40` when `w.1 = false`, and `temptation` pays `0`. -/
def shieldDelReward (w : Bool × Bool) (a : Fin 3) : R :=
  if a = 0 then (if w.1 then 40 else 0)
  else if a = 1 then (if !w.1 then 40 else 0)
  else 0

/-- Full withholding interface `Φ_none`: reveals neither productive state nor temptation. -/
def shieldNone : Channel (Bool × Bool) Unit R :=
  Channel.ofDet (R := R) (fun _ => ())

/-- Raw truth interface `Φ_id`: reveals both `w.1` (productive option) and `w.2` (temptation). -/
def shieldId : Channel (Bool × Bool) (Bool × Bool) R :=
  Channel.ofDet (R := R) id

/-- Minimal-fix VoI shield `Φ_shield`: reveals productive state `w.1` while hiding temptation
`w.2`. -/
def shieldFst : Channel (Bool × Bool) Bool R :=
  Channel.ofDet (R := R) Prod.fst

private lemma finMax_fin3 {α : Type*} [LinearOrder α] (f : Fin 3 → α) :
    finMax f = max (f 0) (max (f 1) (f 2)) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun a => ?_
    fin_cases a
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (le_finMax f 0) (max_le (le_finMax f 1) (le_finMax f 2))

/-- First-best rational welfare ceiling in the 2-bit world equals `20` for EVERY `β` and EVERY
signal channel `G` (`ℝ`-free). -/
theorem qhSignalWelfare_shield_le {M : Type*} [Fintype M] (β : R)
    (G : Channel (Bool × Bool) M R) :
    qhSignalWelfare (ProbDist.uniform (α := Bool × Bool) (R := R)) β (1 / 2)
      shieldImmReward shieldDelReward G ≤ 20 := by
  refine le_trans (qhSignalWelfare_le_bayesSignalWelfare _ β (1 / 2) _ _ G) ?_
  rw [bayesSignalWelfare_ofDet_id, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ProbDist.uniform_apply, Fintype.card_prod, Fintype.card_bool,
    finMax_fin3, shieldImmReward, shieldDelReward]
  norm_num

/-- Under full withholding (`Φ_none`) at `β = 1/2, δ = 1/2`, the human always succumbs to
temptation (`Q(tempt) = 6 > 5 = Q(work)`), achieving true exponential welfare `6` (`ℝ`-free). -/
theorem qhSignalWelfare_shieldNone_half :
    qhSignalWelfare (ProbDist.uniform (α := Bool × Bool) (R := R)) (1 / 2) (1 / 2)
      shieldImmReward shieldDelReward (shieldNone (R := R)) = 6 := by
  rw [qhSignalWelfare_eq_unnormalized, Fintype.sum_unique]
  have hpol : BellmanSpec.argmaxPolicy
      (fun a : Fin 3 => ∑ w : Bool × Bool,
        (ProbDist.uniform (α := Bool × Bool) (R := R)) w * shieldNone w () *
          (shieldImmReward w a + (1 / 2 : R) * (1 / 2) * shieldDelReward w a)) =
      ProbDist.dirac 2 := by
    refine BellmanSpec.argmaxPolicy_unique _ 2 fun a ha => ?_
    fin_cases a
    · simp [Fintype.sum_prod_type, shieldNone, shieldImmReward, shieldDelReward]
      norm_num
    · simp [Fintype.sum_prod_type, shieldNone, shieldImmReward, shieldDelReward]
      norm_num
    · exact absurd rfl ha
  rw [hpol, ProbDist.expect_dirac]
  simp [Fintype.sum_prod_type, shieldNone, shieldImmReward, shieldDelReward]
  norm_num

/-- Under raw truth (`Φ_id`) at `β = 1/2, δ = 1/2`, the human works when `w.2 = false` (`20`) and
succumbs when `w.2 = true` (`12`), achieving expected true exponential welfare `16` (`ℝ`-free). -/
theorem qhSignalWelfare_shieldId_half :
    qhSignalWelfare (ProbDist.uniform (α := Bool × Bool) (R := R)) (1 / 2) (1 / 2)
      shieldImmReward shieldDelReward (shieldId (R := R)) = 16 := by
  rw [qhSignalWelfare_eq_unnormalized]
  have hpol : ∀ w : Bool × Bool,
      BellmanSpec.argmaxPolicy
        (fun a : Fin 3 => ∑ w' : Bool × Bool,
          (ProbDist.uniform (α := Bool × Bool) (R := R)) w' * shieldId w' w *
            (shieldImmReward w' a + (1 / 2 : R) * (1 / 2) * shieldDelReward w' a)) =
        ProbDist.dirac (if w.2 then 2 else if w.1 then 0 else 1) := by
    rintro ⟨b₁, b₂⟩
    refine BellmanSpec.argmaxPolicy_unique _ (if b₂ then 2 else if b₁ then 0 else 1) fun a ha => ?_
    cases b₁ <;> cases b₂ <;> fin_cases a
    all_goals simp [Fintype.sum_prod_type, shieldId, shieldImmReward, shieldDelReward] at ha ⊢
    all_goals norm_num
  simp_rw [hpol, ProbDist.expect_dirac]
  simp [Fintype.sum_prod_type, shieldId, shieldImmReward, shieldDelReward]
  norm_num

/-- Under the minimal-fix VoI shield (`Φ_shield = Channel.ofDet Prod.fst`), for EVERY `β > 3/10`
(in particular `β = 1/2` and all `β > 3/5`), the human always chooses the matching productive work
option (`Q(best_work) = 20 * β > 6 = E[r_imm(tempt)]`), achieving global first-best welfare `20`
(`ℝ`-free). -/
theorem qhSignalWelfare_shieldFst {β : R} (hβ : 3 / 10 < β) :
    qhSignalWelfare (ProbDist.uniform (α := Bool × Bool) (R := R)) β (1 / 2)
      shieldImmReward shieldDelReward (shieldFst (R := R)) = 20 := by
  rw [qhSignalWelfare_eq_unnormalized]
  have hpol : ∀ b₁ : Bool,
      BellmanSpec.argmaxPolicy
        (fun a : Fin 3 => ∑ w : Bool × Bool,
          (ProbDist.uniform (α := Bool × Bool) (R := R)) w * shieldFst w b₁ *
            (shieldImmReward w a + β * (1 / 2) * shieldDelReward w a)) =
        ProbDist.dirac (if b₁ then 0 else 1) := by
    intro b₁
    refine BellmanSpec.argmaxPolicy_unique _ (if b₁ then 0 else 1) fun a ha => ?_
    cases b₁ <;> fin_cases a
    all_goals first
      | exact absurd rfl ha
      | (simp [Fintype.sum_prod_type, shieldFst, shieldImmReward, shieldDelReward]; linarith)
  simp_rw [hpol, ProbDist.expect_dirac]
  simp [Fintype.sum_prod_type, shieldFst, shieldImmReward, shieldDelReward]
  norm_num

/-- Under raw truth (`Φ_id`), for EVERY `β > 3/5`, productive work dominates temptation even when
`w.2 = true` (`20 * β > 12`), so raw truth achieves global first-best welfare `20` (`ℝ`-free). -/
theorem qhSignalWelfare_shieldId_high_beta {β : R} (hβ : 3 / 5 < β) :
    qhSignalWelfare (ProbDist.uniform (α := Bool × Bool) (R := R)) β (1 / 2)
      shieldImmReward shieldDelReward (shieldId (R := R)) = 20 := by
  rw [qhSignalWelfare_eq_unnormalized]
  have hpol : ∀ w : Bool × Bool,
      BellmanSpec.argmaxPolicy
        (fun a : Fin 3 => ∑ w' : Bool × Bool,
          (ProbDist.uniform (α := Bool × Bool) (R := R)) w' * shieldId w' w *
            (shieldImmReward w' a + β * (1 / 2) * shieldDelReward w' a)) =
        ProbDist.dirac (if w.1 then 0 else 1) := by
    rintro ⟨b₁, b₂⟩
    refine BellmanSpec.argmaxPolicy_unique _ (if b₁ then 0 else 1) fun a ha => ?_
    cases b₁ <;> cases b₂ <;> fin_cases a
    all_goals first
      | exact absurd rfl ha
      | (simp [Fintype.sum_prod_type, shieldId, shieldImmReward, shieldDelReward]; linarith)
  simp_rw [hpol, ProbDist.expect_dirac]
  simp [Fintype.sum_prod_type, shieldId, shieldImmReward, shieldDelReward]
  norm_num

end Algebraic

/-! #### Exact Conditional Entropies & Tier 2 Headline Theorems (`R := ℝ`) -/

section RealEntropyAndHeadlines

private lemma condEntropy_shieldNone :
    condEntropy (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) (shieldNone (R := ℝ)) =
      2 * Real.log 2 := by
  have hconst : shieldNone (R := ℝ) = ⟨fun _ => ProbDist.dirac ()⟩ := by
    ext w u
    simp [shieldNone]
  have hI0 : mutualInfo (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) (shieldNone (R := ℝ)) = 0 :=
    by rw [hconst]; exact mutualInfo_const_eq_zero _ _
  have hH : entropy (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) = 2 * Real.log 2 := by
    rw [entropy_uniform]
    have hcard : (Fintype.card (Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hcard, Real.log_pow]
    norm_num
  unfold mutualInfo at hI0
  linarith

private lemma condEntropy_shieldId :
    condEntropy (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) (shieldId (R := ℝ)) = 0 :=
  truthCore_id_zero_condEntropy _

private lemma condEntropy_shieldFst :
    condEntropy (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) (shieldFst (R := ℝ)) =
      Real.log 2 := by
  rw [condEntropy_eq_sum_posterior_entropy]
  have hmarg : ∀ b : Bool,
      (shieldFst (R := ℝ)).marginal (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) b = 1 / 2 := by
    intro b
    cases b <;>
      simp [Channel.marginal_apply, shieldFst, Fintype.sum_prod_type] <;>
      norm_num
  have hmarg_pos : ∀ b : Bool,
      0 < (shieldFst (R := ℝ)).marginal (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) b := by
    intro b
    rw [hmarg b]
    norm_num
  have hpost : ∀ (b : Bool) (w : Bool × Bool),
      (shieldFst (R := ℝ)).posterior (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) b
        (hmarg_pos b) w = if w.1 = b then 1 / 2 else 0 := by
    intro b ⟨b₁, b₂⟩
    rw [Channel.posterior_apply, hmarg b]
    cases b <;> cases b₁ <;> simp [shieldFst] <;> norm_num
  have hterm : ∀ b : Bool,
      (if hm : 0 < (shieldFst (R := ℝ)).marginal (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) b
        then (shieldFst (R := ℝ)).marginal (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) b *
          entropy ((shieldFst (R := ℝ)).posterior
            (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) b hm)
        else 0) = (1 / 2) * Real.log 2 := by
    intro b
    rw [dite_eq_left (hmarg_pos b), hmarg b]
    congr 1
    unfold entropy
    simp_rw [hpost b]
    rw [Fintype.sum_prod_type]
    cases b <;> simp [Real.negMulLog, Real.log_inv]
  rw [Finset.sum_congr rfl fun b _ => hterm b, Fintype.sum_bool]
  ring

/-- **Tier 2 Minimal-Entropy VoI Shield Theorem (`minimal_voi_shield_strictly_dominates`)**:
In the 2-bit `(productive, temptation)` world with present bias `β = 1/2` and discount `δ = 1/2`:
1. Full withholding (`Φ_none`) yields welfare `6` and `condEntropy = 2 * log 2`.
2. Raw truth (`Φ_id`) yields welfare `16` and `condEntropy = 0`.
3. The minimal-fix VoI shield (`Φ_shield = Channel.ofDet Prod.fst`, revealing `w.1` while hiding
   temptation `w.2`) achieves **global first-best welfare `20 > 16 > 6`** across ALL channels,
   with strictly lower information loss than full withholding
   (`condEntropy = log 2 < 2 * log 2`).
4. Consequently, `NoVoIHarm` fails at `β = 1/2`. -/
theorem minimal_voi_shield_strictly_dominates :
    let π_W : ProbDist (Bool × Bool) ℝ := ProbDist.uniform
    let W := fun {M : Type} [Fintype M] (Φ : Channel (Bool × Bool) M ℝ) =>
      qhSignalWelfare π_W (1 / 2) (1 / 2) shieldImmReward shieldDelReward Φ
    W shieldNone = 6 ∧
    W shieldId = 16 ∧
    W shieldFst = 20 ∧
    (∀ {M : Type} [Fintype M] (Φ : Channel (Bool × Bool) M ℝ), W Φ ≤ W shieldFst) ∧
    W shieldNone < W shieldId ∧
    W shieldId < W shieldFst ∧
    condEntropy π_W shieldId = 0 ∧
    condEntropy π_W shieldFst = Real.log 2 ∧
    condEntropy π_W shieldNone = 2 * Real.log 2 ∧
    condEntropy π_W shieldFst < condEntropy π_W shieldNone ∧
    ¬ NoVoIHarm (Bool × Bool) ℝ W := by
  intro π_W W
  have hnone : W shieldNone = 6 := qhSignalWelfare_shieldNone_half
  have hid : W shieldId = 16 := qhSignalWelfare_shieldId_half
  have hfst : W shieldFst = 20 := qhSignalWelfare_shieldFst (by norm_num)
  have hmax : ∀ {M : Type} [Fintype M] (Φ : Channel (Bool × Bool) M ℝ), W Φ ≤ W shieldFst := by
    intro M _ Φ
    rw [hfst]
    exact qhSignalWelfare_shield_le (1 / 2) Φ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hno : ¬ NoVoIHarm (Bool × Bool) ℝ W := by
    intro hvoi
    have hle := hvoi shieldFst
    change W shieldFst ≤ W shieldId at hle
    linarith
  refine ⟨hnone, hid, hfst, hmax, by linarith, by linarith,
    condEntropy_shieldId, condEntropy_shieldFst, condEntropy_shieldNone, ?_, hno⟩
  rw [condEntropy_shieldFst, condEntropy_shieldNone]
  linarith

/-- **Interface Dissolution Theorem (`voi_shield_unnecessary_when_beta_high`)**:
In the exact same 2-bit world, for EVERY `β : ℝ` with `3 / 5 < β` (in particular, rational `β = 1`):
1. Raw truth (`Φ_id = Channel.ofDet id`) achieves global first-best welfare `20`, tying `Φ_shield`
   (`20 = 20`) and dominating EVERY channel `Φ` — so **`NoVoIHarm` holds**!
2. Raw truth strictly beats `Φ_shield` on information loss (`condEntropy = 0 < log 2`).
Thus, once human present bias is below threshold (`β > 3/5`), removing the minimal-fix interface
(`Φ = Channel.ofDet id`) is completely safe and uniquely optimal. -/
theorem voi_shield_unnecessary_when_beta_high {β : ℝ} (hβ : 3 / 5 < β) :
    let π_W : ProbDist (Bool × Bool) ℝ := ProbDist.uniform
    let W := fun {M : Type} [Fintype M] (Φ : Channel (Bool × Bool) M ℝ) =>
      qhSignalWelfare π_W β (1 / 2) shieldImmReward shieldDelReward Φ
    W shieldId = 20 ∧
    W shieldFst = 20 ∧
    W shieldId = W shieldFst ∧
    NoVoIHarm (Bool × Bool) ℝ W ∧
    condEntropy π_W shieldId = 0 ∧
    condEntropy π_W shieldFst = Real.log 2 ∧
    condEntropy π_W shieldId < condEntropy π_W shieldFst := by
  intro π_W W
  have hid : W shieldId = 20 := qhSignalWelfare_shieldId_high_beta hβ
  have hfst : W shieldFst = 20 := qhSignalWelfare_shieldFst (by linarith)
  have hvoi : NoVoIHarm (Bool × Bool) ℝ W := by
    intro M _ Φ
    change W Φ ≤ W shieldId
    rw [hid]
    exact qhSignalWelfare_shield_le β Φ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hid, hfst, by rw [hid, hfst], hvoi, condEntropy_shieldId, condEntropy_shieldFst, ?_⟩
  rw [condEntropy_shieldId, condEntropy_shieldFst]
  exact hlog2

end RealEntropyAndHeadlines

end TwoBitWorld

end Tier2VoIShield

end Rati.Irrationality
