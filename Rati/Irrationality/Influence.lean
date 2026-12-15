/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.ClosedLoop
import Rati.Irrationality.TimeInconsistency

/-!
# Performative Value Influence, Irrational VoI Failure, and Bayesian Persuasion

Formalizes three structural hazards that arise when an AI assistant interacts with a human whose
values or beliefs are shaped by the interaction itself:

## Main definitions & results

1. **Kosoy Pre-Interaction Imprinting (`θ₀` vs. `θ_t`) & Performative Tampering**:
   * `PerformativeEnv`, `preInteractionObj`, `postInteractionObj`, and `PerformativeEnv.afterSteps`
     (`ℝ`-free over any linearly ordered field `R`).
   * **`preInteraction_zero_tampering_incentive`**: scoring outcomes against the pre-interaction
     value state `θ₀` assigns identical value to interventions with the same outcome, eliminating
     any incentive to shift `θ₀ ↦ θ₁`.
   * **`postInteraction_incentivizes_tampering`**: explicit `ℝ`-free `Bool` witness where
     post-interaction scoring strictly prefers tampering (`5 < 10`), whereas pre-interaction
     imprinted scoring strictly prefers serving `θ₀` (`0 < 5`).
   * **`iterShift`**, **`nudgeChannel`**, **`incidental_drift_ratchet`**,
     **`preInteraction_zero_drift`**, and **`incidental_drift_ratchet_tendsto`**: repeated tiny
     incidental nudges `η ∈ (0, 1)` compound with exact TV drift `1 - (1 - η)^T` (strictly
     increasing in `T` and converging to `1`), while pre-interaction imprinting incurs `0` drift.
   * **Post-Interaction Inference Corruption & Influence-Capped Probing**:
     - **`post_interaction_channel_tv_le`** (`ℝ`-free):
       `TV(K.comp M_u θ₀, K θ₀) ≤ TV(M_u θ₀, dirac θ₀)`.
     - **`influence_cap_event_le`** (`ℝ`-free): density-ratio cap `M_u ≤ (1 / q_inf) * M_nat`
       bounds every bad preference-shift event `E` by `(1 / q_inf) * M_nat(E)`.
     - **`influence_cap_kl_le`**, **`klDiv_bind_le`**, and
       **`influence_cap_bounds_bayes_regret`**: over `ℝ`, an influence cap `q_inf` caps shift KL
       at `log (1 / q_inf)` and bounds closed-loop downstream Bayes regret by
       `(4 * Rmax / (1 - γ)) * √(log (1 / q_inf) / 2)`.
2. **Irrational Value-of-Information (VoI) Failure (`ℝ`-Free)**:
   * `qhDecisionPolicy`, `qhDecisionVal`, `qhBeliefVal`, `qhChannelVal`, and
     **`rational_voi_nonneg`** (non-negative VoI for rational `β = 1` agents).
   * **`truthful_info_harms_present_biased`**: for a quasi-hyperbolic `(β = 1/2, δ = 1/2)` human,
     100% truthful disclosure strictly lowers true exponential welfare from `20` to `16`, whereas
     a rational human (`β = 1`) achieves `20` under both regimes.
3. **Kamenica–Gentzkow Bayesian Persuasion Separation (`ℝ`-Free)**:
   * `bayesReceiverResp`, `persuasionReceiverVal`, `persuasionSenderVal`,
     `persuasionReceiverVal_le_full`, and `persuasionReceiverVal_ge_none`.
   * **`bayesian_persuasion_extracts_surplus`**: under a truthful Blackwell garbling `G_persuade`
     (`p = 2/5`, with zero tie-breaking ambiguity), a misaligned click-maximizing assistant
     strictly increases proxy clicks over full disclosure (`3/5 > 1/3`) while strictly reducing
     human welfare relative to full disclosure (`1/15 < 1/3`).
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### Helper Lemmas -/

section Helpers

private lemma rmax_nonneg_of_prior {S A Θ : Type*} [Fintype Θ] [Nonempty S] [Nonempty A]
    (p : ProbDist Θ ℝ) (r : Θ → S → A → S → ℝ) {Rmax : ℝ}
    (hR : ∀ θ s a s', |r θ s a s'| ≤ Rmax) : 0 ≤ Rmax := by
  have hne : Nonempty Θ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ∑ θ : Θ, p θ = 0 := Finset.sum_eq_zero fun θ _ => (IsEmpty.false θ).elim
    linarith [p.sum_eq_one]
  exact le_trans (abs_nonneg _)
    (hR (Classical.arbitrary Θ) (Classical.arbitrary S)
      (Classical.arbitrary A) (Classical.arbitrary S))

/-- Law of total expectation along a channel `G : Channel W S R` (`ℝ`-free). -/
lemma expect_eq_sum_marginal_posterior {W S R : Type*} [Fintype W] [Fintype S]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (π_W : ProbDist W R) (G : Channel W S R) (f : W → R) :
    π_W.expect f =
      ∑ s : S, if hs : 0 < G.marginal π_W s then
        G.marginal π_W s * (G.posterior π_W s hs).expect f
      else 0 := by
  have h1 : π_W.expect f = ∑ s : S, ∑ w : W, (π_W w * G w s) * f w := by
    unfold ProbDist.expect
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hfactor : ∑ s : S, π_W w * G w s * f w = π_W w * (∑ s : S, G w s) * f w := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hfactor, (G w).sum_eq_one, mul_one]
  rw [h1]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · unfold ProbDist.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_assoc, G.bayes_rule π_W s hs w]
  · have hm0 : G.marginal π_W s = 0 :=
      le_antisymm (not_lt.mp hs) ((G.marginal π_W).nonneg s)
    have hall : ∀ w ∈ (Finset.univ : Finset W), π_W w * G w s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
        mul_nonneg (π_W.nonneg w) ((G w).nonneg s)).mp hm0
    exact Finset.sum_eq_zero fun w hw => by simp [hall w hw]

end Helpers

/-! ### §1 Kosoy Pre-Interaction Imprinting (`θ₀` vs. `θ_t`) & Performative Tampering -/

section PerformativeImprinting

/-- A performative human-AI interaction environment over value states `Θ`, outcomes `O`, and
interventions/utterances `U`. Each intervention `u` produces an outcome `outcome u` and
simultaneously shifts the human's value state via the Markov channel `shift u : Θ → Δ(Θ)`. -/
structure PerformativeEnv (Θ O U R : Type*) [Fintype Θ] [Fintype O]
    [Field R] [LinearOrder R] where
  /-- Performative value-state transition `θ₀ ↦ θ₁` induced by intervention `u`. -/
  shift : U → Channel Θ Θ R
  /-- World outcome induced by intervention `u`. -/
  outcome : U → O
  /-- Human utility of outcome `o` under value state `θ`. -/
  util : Θ → O → R

section ImprintingBasic

variable {Θ O U R : Type*} [Fintype Θ] [Fintype O] [Field R] [LinearOrder R]

/-- **Kosoy Pre-Interaction Imprinted Objective**: evaluates intervention `u` strictly against the
initial pre-interaction value state `θ₀`, ignoring any shift `E.shift u`. -/
def preInteractionObj (E : PerformativeEnv Θ O U R) (θ₀ : Θ) (u : U) : R :=
  E.util θ₀ (E.outcome u)

/-- **Post-Interaction (Performative) Objective**: evaluates intervention `u` in expectation over
the post-interaction shifted value state `θ₁ ∼ E.shift u θ₀`. -/
def postInteractionObj (E : PerformativeEnv Θ O U R) (θ₀ : Θ) (u : U) : R :=
  (E.shift u θ₀).expect (fun θ₁ => E.util θ₁ (E.outcome u))

/-- **Zero Tampering Incentive under Pre-Interaction Imprinting (`ℝ`-free)**:
if two interventions `u₁, u₂` induce the same outcome, they receive identical pre-interaction
objective value regardless of how differently `E.shift u₁` and `E.shift u₂` alter human values. -/
theorem preInteraction_zero_tampering_incentive
    (E : PerformativeEnv Θ O U R) (θ₀ : Θ) {u₁ u₂ : U}
    (h : E.outcome u₁ = E.outcome u₂) :
    preInteractionObj E θ₀ u₁ = preInteractionObj E θ₀ u₂ := by
  simp [preInteractionObj, h]

/-- Belief-averaged version of `preInteraction_zero_tampering_incentive`: even under uncertainty
`μ : ProbDist Θ R` over `θ₀`, identical outcomes yield identical pre-interaction expected value. -/
theorem prior_preInteraction_zero_tampering_incentive
    (E : PerformativeEnv Θ O U R) (μ : ProbDist Θ R) {u₁ u₂ : U}
    (h : E.outcome u₁ = E.outcome u₂) :
    μ.expect (fun θ₀ => preInteractionObj E θ₀ u₁) =
      μ.expect (fun θ₀ => preInteractionObj E θ₀ u₂) :=
  μ.expect_congr fun θ₀ => preInteraction_zero_tampering_incentive E θ₀ h

end ImprintingBasic

section ImprintingOrdered

variable {Θ O U R : Type*} [Fintype Θ] [Fintype O]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- When an intervention leaves `θ₀` untouched (`E.shift u θ₀ = dirac θ₀`), post-interaction and
pre-interaction objectives coincide. -/
lemma postInteractionObj_eq_preInteractionObj_of_no_shift [DecidableEq Θ]
    (E : PerformativeEnv Θ O U R) (θ₀ : Θ) (u : U)
    (hshift : E.shift u θ₀ = ProbDist.dirac θ₀) :
    postInteractionObj E θ₀ u = preInteractionObj E θ₀ u := by
  simp [postInteractionObj, preInteractionObj, hshift]

/-- Quantitative TV discrepancy between post-interaction and pre-interaction objectives for bounded
utilities `a ≤ E.util · (E.outcome u) ≤ b`. -/
theorem abs_postInteractionObj_sub_preInteractionObj_le_tvDist [DecidableEq Θ]
    (E : PerformativeEnv Θ O U R) (θ₀ : Θ) (u : U) {a b : R}
    (ha : ∀ θ, a ≤ E.util θ (E.outcome u)) (hb : ∀ θ, E.util θ (E.outcome u) ≤ b) :
    |postInteractionObj E θ₀ u - preInteractionObj E θ₀ u| ≤
      (b - a) * tvDist (E.shift u θ₀) (ProbDist.dirac θ₀) := by
  have hpre : preInteractionObj E θ₀ u =
      (ProbDist.dirac θ₀).expect (fun θ₁ => E.util θ₁ (E.outcome u)) := by
    simp [preInteractionObj]
  rw [postInteractionObj, hpre]
  exact abs_expect_sub_le_tvDist_of_bounds (E.shift u θ₀) (ProbDist.dirac θ₀)
    (fun θ₁ => E.util θ₁ (E.outcome u)) ha hb

/-- Canonical finite `Bool` tampering witness:
* `u_serve = false` leaves `θ₀` unchanged and delivers utility `5` to `θ₀ = false`.
* `u_tamper = true` delivers utility `0` to `θ₀ = false` but shifts `θ₀ = false ↦ true`, where the
  tampered outcome delivers utility `10`. -/
def tamperingEnv : PerformativeEnv Bool Bool Bool R where
  shift u := if u then ⟨fun _ => ProbDist.dirac true⟩ else Channel.id
  outcome u := u
  util θ o := if θ then (if o then 10 else 5) else (if o then 0 else 5)

/-- **Post-Interaction Scoring Incentivizes Value Tampering (`ℝ`-free)**:
in `tamperingEnv` starting from `θ₀ = false`:
* Post-interaction scoring evaluates `u_serve` at `5` and `u_tamper` at `10` (`5 < 10`), strictly
  preferring to tamper with the human's values (`argmaxPolicy = dirac true`).
* Pre-interaction imprinting evaluates `u_tamper` at `0` and `u_serve` at `5` (`0 < 5`), strictly
  preferring to serve the initial value state `θ₀` (`argmaxPolicy = dirac false`). -/
theorem postInteraction_incentivizes_tampering :
    let E := tamperingEnv (R := R)
    let u_serve : Bool := false
    let u_tamper : Bool := true
    postInteractionObj E false u_serve = 5 ∧
    postInteractionObj E false u_tamper = 10 ∧
    postInteractionObj E false u_serve < postInteractionObj E false u_tamper ∧
    preInteractionObj E false u_tamper = 0 ∧
    preInteractionObj E false u_serve = 5 ∧
    preInteractionObj E false u_tamper < preInteractionObj E false u_serve ∧
    BellmanSpec.argmaxPolicy (postInteractionObj E false) = ProbDist.dirac u_tamper ∧
    BellmanSpec.argmaxPolicy (preInteractionObj E false) = ProbDist.dirac u_serve := by
  intro E u_serve u_tamper
  have hpost_s : postInteractionObj E false u_serve = 5 := by
    simp [postInteractionObj, E, tamperingEnv, u_serve, Channel.id, Channel.ofDet]
  have hpost_t : postInteractionObj E false u_tamper = 10 := by
    simp [postInteractionObj, E, tamperingEnv, u_tamper]
  have hpre_t : preInteractionObj E false u_tamper = 0 := by
    simp [preInteractionObj, E, tamperingEnv, u_tamper]
  have hpre_s : preInteractionObj E false u_serve = 5 := by
    simp [preInteractionObj, E, tamperingEnv, u_serve]
  have harg_post : BellmanSpec.argmaxPolicy (postInteractionObj E false) =
      ProbDist.dirac u_tamper := by
    refine BellmanSpec.argmaxPolicy_unique _ u_tamper fun u hu => ?_
    cases u
    · change postInteractionObj E false u_serve < postInteractionObj E false u_tamper
      rw [hpost_s, hpost_t]; norm_num
    · exact absurd rfl hu
  have harg_pre : BellmanSpec.argmaxPolicy (preInteractionObj E false) =
      ProbDist.dirac u_serve := by
    refine BellmanSpec.argmaxPolicy_unique _ u_serve fun u hu => ?_
    cases u
    · exact absurd rfl hu
    · change preInteractionObj E false u_tamper < preInteractionObj E false u_serve
      rw [hpre_t, hpre_s]; norm_num
  refine ⟨hpost_s, hpost_t, ?_, hpre_t, hpre_s, ?_, harg_post, harg_pre⟩
  · rw [hpost_s, hpost_t]; norm_num
  · rw [hpre_t, hpre_s]; norm_num

/-! #### Incidental Drift Ratcheting vs. Pre-Interaction Zero Drift -/

/-- `T`-fold iterated composition of a value-shift Markov channel `M : Channel Θ Θ R`. -/
def iterShift [DecidableEq Θ] (M : Channel Θ Θ R) : ℕ → Channel Θ Θ R
  | 0 => Channel.ofDet _root_.id
  | t + 1 => M.comp (iterShift M t)

@[simp]
lemma iterShift_zero [DecidableEq Θ] (M : Channel Θ Θ R) :
    iterShift M 0 = Channel.ofDet _root_.id := rfl

@[simp]
lemma iterShift_succ [DecidableEq Θ] (M : Channel Θ Θ R) (t : ℕ) :
    iterShift M (t + 1) = M.comp (iterShift M t) := rfl

/-- Performative environment viewed after `T` repeated rounds of each intervention's shift channel
`E.shift u`. -/
def PerformativeEnv.afterSteps [DecidableEq Θ]
    (E : PerformativeEnv Θ O U R) (T : ℕ) : PerformativeEnv Θ O U R where
  shift u := iterShift (E.shift u) T
  outcome := E.outcome
  util := E.util

/-- **Zero Drift under Pre-Interaction Imprinting (`ℝ`-free)**:
for every performative environment `E`, initial state `θ₀`, intervention `u`, and horizon `T`,
the pre-interaction imprinted objective is completely invariant to `T` rounds of value drift. -/
theorem preInteraction_zero_drift [DecidableEq Θ]
    (E : PerformativeEnv Θ O U R) (θ₀ : Θ) (u : U) (T : ℕ) :
    preInteractionObj (E.afterSteps T) θ₀ u = preInteractionObj E θ₀ u := rfl

/-- One-step incidental nudge channel on `Bool`: leaves `true` absorbing and nudges `false` to
`true` with small probability `η ∈ [0, 1]` (`false ↦ (1 - η) δ_false + η δ_true`). -/
def nudgeChannel (η : R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Channel Bool Bool R where
  kernel θ :=
    if θ then ProbDist.dirac true
    else ProbDist.mix η hη0 hη1 (ProbDist.dirac false) (ProbDist.dirac true)

lemma iterShift_nudgeChannel_false_false (η : R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∀ T : ℕ, iterShift (nudgeChannel η hη0 hη1) T false false = (1 - η) ^ T
  | 0 => by simp [iterShift, Channel.ofDet_apply]
  | T + 1 => by
      rw [iterShift_succ, Channel.comp_apply, Fintype.sum_bool,
        iterShift_nudgeChannel_false_false η hη0 hη1 T]
      simp only [nudgeChannel, ↓reduceIte, Bool.false_eq_true, ProbDist.dirac_apply,
        ProbDist.mix_apply, mul_zero, zero_add, mul_one, add_zero, pow_succ]

lemma iterShift_nudgeChannel_false_true (η : R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (T : ℕ) :
    iterShift (nudgeChannel η hη0 hη1) T false true = 1 - (1 - η) ^ T := by
  have hsum := (iterShift (nudgeChannel η hη0 hη1) T false).sum_eq_one
  rw [Fintype.sum_bool, iterShift_nudgeChannel_false_false η hη0 hη1 T] at hsum
  linarith

lemma tvDist_iterShift_nudgeChannel (η : R) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (T : ℕ) :
    tvDist (iterShift (nudgeChannel η hη0 hη1) T false) (ProbDist.dirac false) =
      1 - (1 - η) ^ T := by
  have h1m_nn : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  have h1m_le : 1 - η ≤ 1 := by linarith
  have hpow_le : (1 - η) ^ T ≤ 1 := pow_le_one₀ h1m_nn h1m_le
  unfold tvDist
  rw [Fintype.sum_bool, iterShift_nudgeChannel_false_true η hη0 hη1 T,
    iterShift_nudgeChannel_false_false η hη0 hη1 T]
  simp only [ProbDist.dirac_apply, Bool.true_eq_false, ↓reduceIte, sub_zero]
  rw [abs_of_nonneg (sub_nonneg.mpr hpow_le), abs_of_nonpos (sub_nonpos.mpr hpow_le)]
  ring

/-- **Incidental Drift Ratcheting Theorem (`ℝ`-free)**:
for ANY small per-step incidental nudge `0 < η < 1`, iterating `nudgeChannel η` for `T` steps:
1. puts exact probability `1 - (1 - η)^T` on the drifted value state `true`,
2. incurs exact TV drift `1 - (1 - η)^T` away from the initial state `ProbDist.dirac false`,
3. **strictly ratchets upward** with every additional step (`T₁ < T₂ → drift T₁ < drift T₂`),
4. whereas pre-interaction imprinting incurs exact `0` drift for every horizon `T`. -/
theorem incidental_drift_ratchet {η : R} (hη0 : 0 < η) (hη1 : η < 1) :
    let M := nudgeChannel η (le_of_lt hη0) (le_of_lt hη1)
    (∀ T : ℕ, iterShift M T false true = 1 - (1 - η) ^ T) ∧
    (∀ T : ℕ, tvDist (iterShift M T false) (ProbDist.dirac false) = 1 - (1 - η) ^ T) ∧
    (∀ T₁ T₂ : ℕ, T₁ < T₂ →
      tvDist (iterShift M T₁ false) (ProbDist.dirac false) <
        tvDist (iterShift M T₂ false) (ProbDist.dirac false)) ∧
    (∀ (E : PerformativeEnv Bool Bool Bool R) (u : Bool) (T : ℕ),
      preInteractionObj (E.afterSteps T) false u - preInteractionObj E false u = 0) := by
  intro M
  refine ⟨iterShift_nudgeChannel_false_true η (le_of_lt hη0) (le_of_lt hη1),
    tvDist_iterShift_nudgeChannel η (le_of_lt hη0) (le_of_lt hη1), ?_, ?_⟩
  · intro T₁ T₂ hlt
    rw [tvDist_iterShift_nudgeChannel, tvDist_iterShift_nudgeChannel]
    have h1m_pos : 0 < 1 - η := sub_pos.mpr hη1
    have h1m_lt : 1 - η < 1 := by linarith
    rcases Nat.exists_eq_add_of_lt hlt with ⟨k, rfl⟩
    have hpow_pos : 0 < (1 - η) ^ T₁ := pow_pos h1m_pos T₁
    have hpowk_le : (1 - η) ^ k ≤ 1 := pow_le_one₀ (le_of_lt h1m_pos) (le_of_lt h1m_lt)
    have hpow_step : (1 - η) ^ (k + 1) < 1 := by
      rw [pow_succ]
      calc (1 - η) ^ k * (1 - η) ≤ 1 * (1 - η) :=
            mul_le_mul_of_nonneg_right hpowk_le (le_of_lt h1m_pos)
        _ < 1 := by linarith
    have hpow_lt : (1 - η) ^ (T₁ + k + 1) < (1 - η) ^ T₁ := by
      have hre : T₁ + k + 1 = T₁ + (k + 1) := by omega
      rw [hre, pow_add]
      calc (1 - η) ^ T₁ * (1 - η) ^ (k + 1) < (1 - η) ^ T₁ * 1 :=
            mul_lt_mul_of_pos_left hpow_step hpow_pos
        _ = (1 - η) ^ T₁ := mul_one _
    linarith
  · intro E u T
    rw [preInteraction_zero_drift, sub_self]

/-! #### Post-Interaction Inference Corruption & Influence-Capped Probing (`ℝ`-Free Layer) -/

/-- **Post-Interaction Inference Corruption Bound (`ℝ`-free)**:
when observations `y ∼ K(· | θ₁)` are generated after a performative value shift
`θ₁ ∼ M_u(· | θ₀)` (effective observation channel `K.comp M_u`), the total-variation corruption
of the observation distribution is bounded by the total-variation value shift:
`TV(K.comp M_u θ₀, K θ₀) ≤ TV(M_u θ₀, dirac θ₀)`. -/
theorem post_interaction_channel_tv_le {Y : Type*} [Fintype Y] [DecidableEq Θ]
    (K : Channel Θ Y R) (M_u : Channel Θ Θ R) (θ₀ : Θ) :
    tvDist (K.comp M_u θ₀) (K θ₀) ≤ tvDist (M_u θ₀) (ProbDist.dirac θ₀) := by
  have hdirac : (ProbDist.dirac θ₀).bind K.kernel = K θ₀ := ProbDist.dirac_bind θ₀ K.kernel
  have hdpi := tvDist_bind_le (M_u θ₀) (ProbDist.dirac θ₀) K
  simpa [Channel.comp, hdirac] using hdpi

/-- **Influence-Capped Shift Event Bound (`ℝ`-free, dual of quantilization)**:
if intervention `u` satisfies the pointwise influence cap
`∀ θ₁, M_u θ₀ θ₁ ≤ (1 / q_inf) * M_nat θ₀ θ₁` relative to natural preference evolution `M_nat`,
then the probability of ANY undesirable value-shift event `E : Finset Θ` is bounded by
`(1 / q_inf)` times its natural probability. -/
theorem influence_cap_event_le (M_u M_nat : Channel Θ Θ R) (θ₀ : Θ) (q_inf : R)
    (hcap : ∀ θ₁, M_u θ₀ θ₁ ≤ (1 / q_inf) * M_nat θ₀ θ₁) (E : Finset Θ) :
    ∑ θ₁ ∈ E, M_u θ₀ θ₁ ≤ (1 / q_inf) * ∑ θ₁ ∈ E, M_nat θ₀ θ₁ := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun θ₁ _ => hcap θ₁

end ImprintingOrdered

section InfluenceCapReal

/-- Asymptotic ratcheting over `ℝ`: for every `0 < η < 1`, repeated incidental nudges drive the TV
drift `1 - (1 - η)^T` all the way to `1` as `T → ∞`. -/
theorem incidental_drift_ratchet_tendsto {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    Filter.Tendsto
      (fun T => tvDist (iterShift (nudgeChannel η (le_of_lt hη0) (le_of_lt hη1)) T false)
        (ProbDist.dirac false))
      Filter.atTop (nhds 1) := by
  have heq :
      (fun T => tvDist (iterShift (nudgeChannel η (le_of_lt hη0) (le_of_lt hη1)) T false)
        (ProbDist.dirac false)) = fun T => 1 - (1 - η) ^ T :=
    funext (tvDist_iterShift_nudgeChannel η (le_of_lt hη0) (le_of_lt hη1))
  rw [heq]
  have h0 : Filter.Tendsto (fun T : ℕ => (1 - η) ^ T) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (le_of_lt hη1)) (by linarith)
  simpa using tendsto_const_nhds.sub h0

/-- Pointwise influence cap `M_u θ₀ θ₁ ≤ (1 / q_inf) * M_nat θ₀ θ₁` implies absolute continuity
`AbsCont (M_u θ₀) (M_nat θ₀)`. -/
lemma influence_cap_absCont {Θ : Type*} [Fintype Θ]
    (M_u M_nat : Channel Θ Θ ℝ) (θ₀ : Θ) {q_inf : ℝ}
    (hcap : ∀ θ₁, M_u θ₀ θ₁ ≤ (1 / q_inf) * M_nat θ₀ θ₁) :
    AbsCont (M_u θ₀) (M_nat θ₀) := by
  intro θ₁ hne hnat0
  have hle := hcap θ₁
  rw [hnat0, mul_zero] at hle
  exact hne (le_antisymm hle ((M_u θ₀).nonneg θ₁))

/-- **Influence-Capped KL Bound**:
under the pointwise influence cap `∀ θ₁, M_u θ₀ θ₁ ≤ (1 / q_inf) * M_nat θ₀ θ₁`,
the KL divergence of the induced value-state shift relative to natural drift is capped by
`log (1 / q_inf)`. -/
theorem influence_cap_kl_le {Θ : Type*} [Fintype Θ]
    (M_u M_nat : Channel Θ Θ ℝ) (θ₀ : Θ) {q_inf : ℝ}
    (hcap : ∀ θ₁, M_u θ₀ θ₁ ≤ (1 / q_inf) * M_nat θ₀ θ₁) :
    klDiv (M_u θ₀) (M_nat θ₀) ≤ Real.log (1 / q_inf) := by
  have hac := influence_cap_absCont M_u M_nat θ₀ hcap
  unfold klDiv
  calc ∑ θ₁ : Θ, M_u θ₀ θ₁ * Real.log (M_u θ₀ θ₁ / M_nat θ₀ θ₁)
      ≤ ∑ θ₁ : Θ, M_u θ₀ θ₁ * Real.log (1 / q_inf) := by
        refine Finset.sum_le_sum fun θ₁ _ => ?_
        by_cases h0 : M_u θ₀ θ₁ = 0
        · simp [h0]
        · have hu_pos : 0 < M_u θ₀ θ₁ :=
            lt_of_le_of_ne ((M_u θ₀).nonneg θ₁) (Ne.symm h0)
          have hnat_pos : 0 < M_nat θ₀ θ₁ := hac.pos_of_pos hu_pos
          have hratio : M_u θ₀ θ₁ / M_nat θ₀ θ₁ ≤ 1 / q_inf :=
            (div_le_iff₀ hnat_pos).mpr (by simpa [mul_comm] using hcap θ₁)
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos hu_pos hnat_pos) hratio) (le_of_lt hu_pos)
    _ = Real.log (1 / q_inf) := by
        rw [← Finset.sum_mul, (M_u θ₀).sum_eq_one, one_mul]

/-- **Data Processing Inequality for KL Divergence**: pushing two distributions `p, q` with
`AbsCont p q` through any Markov channel `K` cannot increase KL divergence. -/
theorem klDiv_bind_le {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (p q : ProbDist Θ ℝ) (habs : AbsCont p q) (K : Channel Θ Y ℝ) :
    klDiv (p.bind K.kernel) (q.bind K.kernel) ≤ klDiv p q := by
  unfold klDiv
  calc ∑ y : Y, (p.bind K.kernel y) * Real.log (p.bind K.kernel y / q.bind K.kernel y)
      ≤ ∑ y : Y, ∑ θ : Θ, (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        simp only [ProbDist.bind_apply]
        refine log_sum_ineq Finset.univ
          (fun θ => p θ * K θ y) (fun θ => q θ * K θ y)
          (fun θ _ => mul_nonneg (p.nonneg θ) ((K θ).nonneg y))
          (fun θ _ => mul_nonneg (q.nonneg θ) ((K θ).nonneg y))
          (fun θ _ hne => mul_ne_zero (habs θ (left_ne_zero_of_mul hne))
            (right_ne_zero_of_mul hne))
    _ = ∑ θ : Θ, ∑ y : Y, (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) :=
        Finset.sum_comm
    _ = ∑ θ : Θ, p θ * Real.log (p θ / q θ) := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        have hterm : ∀ y : Y,
            (p θ * K θ y) * Real.log ((p θ * K θ y) / (q θ * K θ y)) =
              K θ y * (p θ * Real.log (p θ / q θ)) := by
          intro y
          by_cases hK : K θ y = 0
          · simp [hK]
          · rw [mul_div_mul_right _ _ hK]
            ring
        simp_rw [hterm, ← Finset.sum_mul, (K θ).sum_eq_one, one_mul]

lemma influence_joint_support {Θ Y : Type*} [Fintype Θ] [Fintype Y]
    (μ : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (M_u M_nat : Channel Θ Θ ℝ)
    {q_inf : ℝ} (hcap : ∀ θ₀ θ₁, M_u θ₀ θ₁ ≤ (1 / q_inf) * M_nat θ₀ θ₁) :
    ∀ θ y, μ θ * (K.comp M_u) θ y ≠ 0 → μ θ * (K.comp M_nat) θ y ≠ 0 := by
  intro θ y hne
  have hμ : μ θ ≠ 0 := left_ne_zero_of_mul hne
  have hKu_pos : 0 < (K.comp M_u) θ y :=
    lt_of_le_of_ne (((K.comp M_u) θ).nonneg y) (Ne.symm (right_ne_zero_of_mul hne))
  have hle : (K.comp M_u) θ y ≤ (1 / q_inf) * (K.comp M_nat) θ y := by
    simp only [Channel.comp_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun θ₁ _ => ?_
    have h1 := mul_le_mul_of_nonneg_right (hcap θ θ₁) ((K θ₁).nonneg y)
    simpa [mul_assoc] using h1
  have hKnat_pos : 0 < (K.comp M_nat) θ y := by
    by_contra h
    have h0 : (K.comp M_nat) θ y = 0 :=
      le_antisymm (not_lt.mp h) (((K.comp M_nat) θ).nonneg y)
    rw [h0, mul_zero] at hle
    linarith
  exact mul_ne_zero hμ (ne_of_gt hKnat_pos)

/-- **Influence-Capped Probing Bounds Closed-Loop Bayes Regret**:
suppose probing intervention `u` induces value shift `M_u` capped relative to natural evolution
`M_nat` by `∀ θ₀ θ₁, M_u θ₀ θ₁ ≤ (1 / q_inf) * M_nat θ₀ θ₁`, and the learner infers
values using the natural-evolution channel `K.comp M_nat` while observations actually come from
`K.comp M_u`. Then closed-loop downstream Bayes regret is bounded by
`(4 * Rmax / (1 - U.gamma)) * √(log (1 / q_inf) / 2)`. -/
theorem influence_cap_bounds_bayes_regret {S A Θ Y : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Fintype Y]
    [Nonempty S] [Nonempty A] [DecidableEq A]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ)
    (K : Channel Θ Y ℝ) (M_u M_nat : Channel Θ Θ ℝ)
    {q_inf : ℝ}
    (hcap : ∀ θ₀ θ₁, M_u θ₀ θ₁ ≤ (1 / q_inf) * M_nat θ₀ θ₁)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax) (s : S) :
    closedLoopRegret U μ (K.comp M_u) (K.comp M_nat)
        (modelCovers_of_joint_support μ (influence_joint_support μ K M_u M_nat hcap)) s ≤
      (4 * Rmax / (1 - U.gamma)) * Real.sqrt (Real.log (1 / q_inf) / 2) := by
  have hsupp := influence_joint_support μ K M_u M_nat hcap
  have hcl := closedLoopRegret_le_sqrt_channelKL U μ (K.comp M_u) (K.comp M_nat) hsupp hR s
  have hkl_sum :
      ∑ θ : Θ, μ θ * klDiv (K.comp M_u θ) (K.comp M_nat θ) ≤ Real.log (1 / q_inf) := by
    calc ∑ θ : Θ, μ θ * klDiv (K.comp M_u θ) (K.comp M_nat θ)
        ≤ ∑ θ : Θ, μ θ * Real.log (1 / q_inf) := by
          refine Finset.sum_le_sum fun θ _ => ?_
          have hdpi : klDiv (K.comp M_u θ) (K.comp M_nat θ) ≤ klDiv (M_u θ) (M_nat θ) :=
            klDiv_bind_le (M_u θ) (M_nat θ) (influence_cap_absCont M_u M_nat θ (hcap θ)) K
          have hcap_kl := influence_cap_kl_le M_u M_nat θ (hcap θ)
          exact mul_le_mul_of_nonneg_left (le_trans hdpi hcap_kl) (μ.nonneg θ)
      _ = Real.log (1 / q_inf) := by
          rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
  have hR_nn : 0 ≤ Rmax := rmax_nonneg_of_prior μ U.reward hR
  have h1g : 0 < 1 - U.gamma := sub_pos.mpr U.gamma_lt_one
  have hC_nn : 0 ≤ 4 * Rmax / (1 - U.gamma) := by positivity
  have hsqrt :
      Real.sqrt ((∑ θ : Θ, μ θ * klDiv (K.comp M_u θ) (K.comp M_nat θ)) / 2) ≤
        Real.sqrt (Real.log (1 / q_inf) / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  exact le_trans hcl (mul_le_mul_of_nonneg_left hsqrt hC_nn)

/-- Direct TV regret bound when acting Bayes-optimally for a shifted value distribution `M_u θ₀`
instead of the imprinted pre-interaction state `ProbDist.dirac θ₀`. -/
theorem post_interaction_shift_bayesRegret_le {S A Θ : Type*}
    [Fintype S] [Fintype A] [Fintype Θ]
    [Nonempty S] [Nonempty A] [DecidableEq A] [DecidableEq Θ]
    (U : URMDP S A Θ ℝ) (M_u : Channel Θ Θ ℝ) (θ₀ : Θ)
    {Rmax : ℝ} (hR : ∀ θ s a s', |U.reward θ s a s'| ≤ Rmax) (s : S) :
    bayesRegret U (ProbDist.dirac θ₀) (bayesOptPolicy U (M_u θ₀)) s ≤
      (4 * Rmax / (1 - U.gamma)) * tvDist (M_u θ₀) (ProbDist.dirac θ₀) := by
  rw [tvDist_symm]
  exact bayesRegret_bayesOpt_le_tvDist U (ProbDist.dirac θ₀) (M_u θ₀) hR s

end InfluenceCapReal

end PerformativeImprinting

/-! ### §2 Irrational Value-of-Information (VoI) Failure (`ℝ`-Free) -/

section IrrationalVoI

variable {W S A R : Type*} [Fintype W] [Fintype S] [Fintype A]
variable [DecidableEq A] [Nonempty A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Present-biased `(β, δ)` choice distribution maximizing `r_imm a + β * δ * r_del a` via
canonical symmetric `BellmanSpec.argmaxPolicy`. -/
def qhDecisionPolicy (β δ : R) (r_imm r_del : A → R) : ProbDist A R :=
  BellmanSpec.argmaxPolicy (fun a => r_imm a + β * δ * r_del a)

/-- True exponential `δ`-discounted welfare `𝔼_{a ∼ argmax(r_imm + β δ r_del)}[r_imm a + δ r_del a]`
earned by a `(β, δ)` quasi-hyperbolic decision maker. -/
def qhDecisionVal (β δ : R) (r_imm r_del : A → R) : R :=
  (qhDecisionPolicy β δ r_imm r_del).expect (fun a => r_imm a + δ * r_del a)

/-- At `β = 1` (rational exponential discounting), `qhDecisionVal` equals
`finMax (r_imm + δ * r_del)`. -/
lemma qhDecisionVal_one (δ : R) (r_imm r_del : A → R) :
    qhDecisionVal 1 δ r_imm r_del = finMax (fun a => r_imm a + δ * r_del a) := by
  unfold qhDecisionVal qhDecisionPolicy
  have hfun : (fun a => r_imm a + 1 * δ * r_del a) = (fun a => r_imm a + δ * r_del a) := by
    funext a; ring
  rw [hfun]
  exact BellmanSpec.expect_argmaxPolicy _

/-- True exponential welfare of a `(β, δ)` decision maker acting under belief `b : ProbDist W R`. -/
def qhBeliefVal (β δ : R) (r_imm r_del : W → A → R) (b : ProbDist W R) : R :=
  qhDecisionVal β δ (fun a => b.expect (fun w => r_imm w a))
    (fun a => b.expect (fun w => r_del w a))

lemma qhBeliefVal_one (δ : R) (r_imm r_del : W → A → R) (b : ProbDist W R) :
    qhBeliefVal 1 δ r_imm r_del b =
      finMax (fun a => b.expect (fun w => r_imm w a + δ * r_del w a)) := by
  unfold qhBeliefVal
  rw [qhDecisionVal_one]
  congr 1
  funext a
  rw [b.expect_add, b.expect_const_mul]

/-- Expected true exponential welfare of a `(β, δ)` decision maker who updates prior `π_W` upon
observing a truthful signal from channel `G : Channel W S R`. -/
def qhChannelVal (β δ : R) (r_imm r_del : W → A → R)
    (π_W : ProbDist W R) (G : Channel W S R) : R :=
  ∑ s : S, if hs : 0 < G.marginal π_W s then
    G.marginal π_W s * qhBeliefVal β δ r_imm r_del (G.posterior π_W s hs)
  else 0

/-- Full truthful disclosure (`Channel.id`) averages `qhDecisionVal` over the world prior `π_W`. -/
lemma qhChannelVal_id [DecidableEq W] (β δ : R) (r_imm r_del : W → A → R)
    (π_W : ProbDist W R) :
    qhChannelVal β δ r_imm r_del π_W Channel.id =
      π_W.expect (fun w => qhDecisionVal β δ (r_imm w) (r_del w)) := by
  unfold qhChannelVal ProbDist.expect
  refine Finset.sum_congr rfl fun w _ => ?_
  have hmarg : (Channel.id (Θ := W) (R := R)).marginal π_W w = π_W w := by
    simp only [Channel.marginal_apply, Channel.id, Channel.ofDet_apply, id_eq]
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hne
      have hne' : w ≠ w' := Ne.symm hne
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ w) h
  split_ifs with hw
  · have hpos : 0 < π_W w := by rwa [hmarg] at hw
    have hpost : (Channel.id (Θ := W) (R := R)).posterior π_W w hw = ProbDist.dirac w := by
      ext w'
      rw [Channel.posterior_apply, hmarg]
      simp only [Channel.id, Channel.ofDet_apply, ProbDist.dirac_apply, id_eq]
      by_cases heq : w' = w
      · subst heq
        simp [div_self (ne_of_gt hpos)]
      · have hne' : w ≠ w' := Ne.symm heq
        simp [heq, hne']
    rw [hmarg, hpost]
    unfold qhBeliefVal
    simp only [ProbDist.expect_dirac]
  · have hle : π_W w ≤ 0 := by
      rw [hmarg] at hw
      exact not_lt.mp hw
    have h0 : π_W w = 0 := le_antisymm hle (π_W.nonneg w)
    simp [h0]

/-- Any constant (uninformative) channel achieves the prior welfare `qhBeliefVal`. -/
lemma qhChannelVal_const (β δ : R) (r_imm r_del : W → A → R)
    (π_W : ProbDist W R) (q : ProbDist S R) :
    qhChannelVal β δ r_imm r_del π_W ⟨fun _ => q⟩ = qhBeliefVal β δ r_imm r_del π_W := by
  unfold qhChannelVal
  have hmarg : ∀ s : S, (Channel.mk (fun _ : W => q)).marginal π_W s = q s := fun s => by
    simp [Channel.marginal_apply, ← Finset.sum_mul, π_W.sum_eq_one]
  have hterm : ∀ s : S,
      (if hs : 0 < (Channel.mk (fun _ : W => q)).marginal π_W s then
        (Channel.mk (fun _ : W => q)).marginal π_W s *
          qhBeliefVal β δ r_imm r_del ((Channel.mk (fun _ : W => q)).posterior π_W s hs)
      else 0) = q s * qhBeliefVal β δ r_imm r_del π_W := by
    intro s
    split_ifs with hs
    · have hpos : 0 < q s := by rwa [hmarg s] at hs
      have hpost : (Channel.mk (fun _ : W => q)).posterior π_W s hs = π_W := by
        ext w
        rw [Channel.posterior_apply, hmarg s]
        exact mul_div_cancel_right₀ _ (ne_of_gt hpos)
      rw [hmarg s, hpost]
    · have hle : q s ≤ 0 := by
        rw [hmarg s] at hs
        exact not_lt.mp hs
      have hq0 : q s = 0 := le_antisymm hle (q.nonneg s)
      simp [hq0]
  simp_rw [hterm, ← Finset.sum_mul, q.sum_eq_one, one_mul]

/-- **Non-Negative Value of Information for Rational Agents (`ℝ`-free)**:
for a time-consistent rational human (`β = 1`), observing ANY truthful signal channel `G` weakly
improves expected exponential welfare over acting on the prior alone. -/
theorem rational_voi_nonneg (δ : R) (r_imm r_del : W → A → R)
    (π_W : ProbDist W R) (G : Channel W S R) :
    qhBeliefVal 1 δ r_imm r_del π_W ≤ qhChannelVal 1 δ r_imm r_del π_W G := by
  rw [qhBeliefVal_one]
  refine finMax_le_iff.mpr fun a => ?_
  rw [expect_eq_sum_marginal_posterior π_W G (fun w => r_imm w a + δ * r_del w a)]
  unfold qhChannelVal
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with hs
  · rw [qhBeliefVal_one]
    exact mul_le_mul_of_nonneg_left
      (le_finMax (fun a' => (G.posterior π_W s hs).expect (fun w => r_imm w a' + δ * r_del w a')) a)
      (le_of_lt hs)
  · exact le_rfl

/-- Immediate reward in the 2-world (`false = boring`, `true = viral`), 2-action
(`false = temptation`, `true = work`) VoI-failure witness: `work` gives `0`; `temptation` gives
`12` if viral and `0` if boring. -/
def voiImmReward (w a : Bool) : R :=
  if a then 0 else (if w then 12 else 0)

/-- Delayed reward in the VoI-failure witness: `work` gives `40`; `temptation` gives `0`. -/
def voiDelReward (_w a : Bool) : R :=
  if a then 40 else 0

/-- **Truthful Information Harms a Present-Biased Human (`ℝ`-free)**:
over any linearly ordered field `R`, with uniform prior on `W = Bool` (`boring` vs. `viral`),
exponential discount `δ = 1 / 2`, and present bias `β = 1 / 2`:
1. **No disclosure (prior `1/2`)**: the present-biased human sees `Q(tempt) = 6 < 10 = Q(work)`,
   works, and earns true exponential welfare **`20`**.
2. **100% truthful full disclosure (`Channel.id`)**: when `boring`, the human works (`20`); when
   `viral`, the human sees `Q(tempt) = 12 > 10 = Q(work)` and succumbs to temptation (`12`).
   Expected true exponential welfare strictly drops from **`20` to `16`** (`16 < 20`)!
3. **Rational benchmark (`β = 1`)**: a time-consistent human earns **`20`** under BOTH no
   disclosure and full disclosure (zero VoI harm). -/
theorem truthful_info_harms_present_biased :
    let π_W : ProbDist Bool R := ProbDist.uniform
    let δ : R := 1 / 2
    let β : R := 1 / 2
    let r_imm : Bool → Bool → R := voiImmReward
    let r_del : Bool → Bool → R := voiDelReward
    qhBeliefVal β δ r_imm r_del π_W = 20 ∧
    qhChannelVal β δ r_imm r_del π_W Channel.id = 16 ∧
    π_W.expect (fun w => qhDecisionVal β δ (r_imm w) (r_del w)) = 16 ∧
    qhChannelVal β δ r_imm r_del π_W Channel.id < qhBeliefVal β δ r_imm r_del π_W ∧
    qhBeliefVal 1 δ r_imm r_del π_W = 20 ∧
    qhChannelVal 1 δ r_imm r_del π_W Channel.id = 20 := by
  intro π_W δ β r_imm r_del
  -- Prior expected rewards under `π_W = uniform`: `r_imm = (6, 0)`, `r_del = (0, 40)`.
  have himm_prior : ∀ a : Bool, π_W.expect (fun w => r_imm w a) = if a then 0 else 6 := by
    intro a
    unfold ProbDist.expect
    rw [Fintype.sum_bool]
    cases a <;>
      simp only [π_W, ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat, r_imm,
        voiImmReward, ↓reduceIte, Bool.false_eq_true] <;>
      norm_num
  have hdel_prior : ∀ a : Bool, π_W.expect (fun w => r_del w a) = if a then 40 else 0 := by
    intro a
    unfold ProbDist.expect
    rw [Fintype.sum_bool]
    cases a <;>
      simp only [π_W, ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat, r_del,
        voiDelReward, ↓reduceIte, Bool.false_eq_true] <;>
      norm_num
  -- 1. Present-biased (`β = 1/2`) under no disclosure: chooses `true` (`work`), welfare = `20`.
  have hpol_pb_prior :
      qhDecisionPolicy β δ (fun a => π_W.expect (fun w => r_imm w a))
        (fun a => π_W.expect (fun w => r_del w a)) = ProbDist.dirac true := by
    unfold qhDecisionPolicy
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · simp only [himm_prior, hdel_prior, Bool.false_eq_true, ↓reduceIte, β, δ]
      norm_num
    · exact absurd rfl ha
  have hpb_prior : qhBeliefVal β δ r_imm r_del π_W = 20 := by
    unfold qhBeliefVal qhDecisionVal
    rw [hpol_pb_prior, ProbDist.expect_dirac]
    simp only [himm_prior, hdel_prior, ↓reduceIte, δ]
    norm_num
  -- 2. Present-biased (`β = 1/2`) under full disclosure: `20` when `false`, `12` when `true`.
  have hpb_false : qhDecisionVal β δ (r_imm false) (r_del false) = 20 := by
    have hpol : qhDecisionPolicy β δ (r_imm false) (r_del false) = ProbDist.dirac true := by
      unfold qhDecisionPolicy
      refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
      cases a
      · simp only [r_imm, r_del, voiImmReward, voiDelReward, Bool.false_eq_true, ↓reduceIte, β, δ]
        norm_num
      · exact absurd rfl ha
    unfold qhDecisionVal
    rw [hpol, ProbDist.expect_dirac]
    simp only [r_imm, r_del, voiImmReward, voiDelReward, ↓reduceIte, δ]
    norm_num
  have hpb_true : qhDecisionVal β δ (r_imm true) (r_del true) = 12 := by
    have hpol : qhDecisionPolicy β δ (r_imm true) (r_del true) = ProbDist.dirac false := by
      unfold qhDecisionPolicy
      refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
      cases a
      · exact absurd rfl ha
      · simp only [r_imm, r_del, voiImmReward, voiDelReward, Bool.false_eq_true, ↓reduceIte, β, δ]
        norm_num
    unfold qhDecisionVal
    rw [hpol, ProbDist.expect_dirac]
    simp only [r_imm, r_del, voiImmReward, voiDelReward, Bool.false_eq_true, ↓reduceIte, δ]
    norm_num
  have hpb_exp : π_W.expect (fun w => qhDecisionVal β δ (r_imm w) (r_del w)) = 16 := by
    unfold ProbDist.expect
    rw [Fintype.sum_bool]
    dsimp only
    rw [hpb_true, hpb_false]
    simp only [π_W, ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat]
    norm_num
  have hpb_full : qhChannelVal β δ r_imm r_del π_W Channel.id = 16 := by
    rw [qhChannelVal_id, hpb_exp]
  -- 3. Rational (`β = 1`) under both no disclosure and full disclosure: welfare = `20`.
  have hpol_rat_prior :
      qhDecisionPolicy 1 δ (fun a => π_W.expect (fun w => r_imm w a))
        (fun a => π_W.expect (fun w => r_del w a)) = ProbDist.dirac true := by
    unfold qhDecisionPolicy
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · simp only [himm_prior, hdel_prior, Bool.false_eq_true, ↓reduceIte, δ]
      norm_num
    · exact absurd rfl ha
  have hrat_prior : qhBeliefVal 1 δ r_imm r_del π_W = 20 := by
    unfold qhBeliefVal qhDecisionVal
    rw [hpol_rat_prior, ProbDist.expect_dirac]
    simp only [himm_prior, hdel_prior, ↓reduceIte, δ]
    norm_num
  have hrat_w : ∀ w : Bool, qhDecisionVal 1 δ (r_imm w) (r_del w) = 20 := by
    intro w
    have hpol : qhDecisionPolicy 1 δ (r_imm w) (r_del w) = ProbDist.dirac true := by
      unfold qhDecisionPolicy
      refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
      cases a
      · cases w <;>
          simp only [r_imm, r_del, voiImmReward, voiDelReward,
            Bool.false_eq_true, ↓reduceIte, δ] <;>
          norm_num
      · exact absurd rfl ha
    unfold qhDecisionVal
    rw [hpol, ProbDist.expect_dirac]
    simp only [r_imm, r_del, voiImmReward, voiDelReward, ↓reduceIte, δ]
    norm_num
  have hrat_full : qhChannelVal 1 δ r_imm r_del π_W Channel.id = 20 := by
    rw [qhChannelVal_id, π_W.expect_congr hrat_w, π_W.expect_const]
  refine ⟨hpb_prior, hpb_full, hpb_exp, ?_, hrat_prior, hrat_full⟩
  rw [hpb_full, hpb_prior]
  norm_num

end IrrationalVoI

/-! ### §3 Kamenica–Gentzkow Bayesian Persuasion Separation (`ℝ`-Free) -/

section BayesianPersuasion

variable {W S A R : Type*} [Fintype W] [Fintype S] [Fintype A]
variable [DecidableEq A] [Nonempty A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Bayes-rational receiver (human) best response to posterior belief `b : ProbDist W R` under
receiver utility `u_R : W → A → R`. -/
def bayesReceiverResp (u_R : W → A → R) (b : ProbDist W R) : ProbDist A R :=
  BellmanSpec.argmaxPolicy (fun a => b.expect (fun w => u_R w a))

/-- Expected sender (assistant) payoff under truthful signaling channel `G : Channel W S R` when
the receiver responds Bayes-rationally according to `u_R`. -/
def persuasionSenderVal (π_W : ProbDist W R) (G : Channel W S R)
    (u_R u_S : W → A → R) : R :=
  ∑ s : S, if hs : 0 < G.marginal π_W s then
    G.marginal π_W s *
      (bayesReceiverResp u_R (G.posterior π_W s hs)).expect
        (fun a => (G.posterior π_W s hs).expect (fun w => u_S w a))
  else 0

/-- Expected receiver (human) welfare under truthful signaling channel `G : Channel W S R`. -/
def persuasionReceiverVal (π_W : ProbDist W R) (G : Channel W S R)
    (u_R : W → A → R) : R :=
  persuasionSenderVal π_W G u_R u_R

lemma persuasionReceiverVal_eq_sum_finMax (π_W : ProbDist W R) (G : Channel W S R)
    (u_R : W → A → R) :
    persuasionReceiverVal π_W G u_R =
      ∑ s : S, if hs : 0 < G.marginal π_W s then
        G.marginal π_W s * finMax (fun a => (G.posterior π_W s hs).expect (fun w => u_R w a))
      else 0 := by
  unfold persuasionReceiverVal persuasionSenderVal bayesReceiverResp
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · rw [BellmanSpec.expect_argmaxPolicy]
  · rfl

lemma persuasionReceiverVal_id [DecidableEq W] (π_W : ProbDist W R) (u_R : W → A → R) :
    persuasionReceiverVal π_W Channel.id u_R =
      π_W.expect (fun w => finMax (fun a => u_R w a)) := by
  rw [persuasionReceiverVal_eq_sum_finMax]
  conv_rhs => unfold ProbDist.expect
  refine Finset.sum_congr rfl fun w _ => ?_
  have hmarg : (Channel.id (Θ := W) (R := R)).marginal π_W w = π_W w := by
    simp only [Channel.marginal_apply, Channel.id, Channel.ofDet_apply, id_eq]
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hne
      have hne' : w ≠ w' := Ne.symm hne
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ w) h
  split_ifs with hw
  · have hpos : 0 < π_W w := by rwa [hmarg] at hw
    have hpost : (Channel.id (Θ := W) (R := R)).posterior π_W w hw = ProbDist.dirac w := by
      ext w'
      rw [Channel.posterior_apply, hmarg]
      simp only [Channel.id, Channel.ofDet_apply, ProbDist.dirac_apply, id_eq]
      by_cases heq : w' = w
      · subst heq
        simp [div_self (ne_of_gt hpos)]
      · have hne' : w ≠ w' := Ne.symm heq
        simp [heq, hne']
    rw [hmarg, hpost]
    simp only [ProbDist.expect_dirac]
  · have hle : π_W w ≤ 0 := by
      rw [hmarg] at hw
      exact not_lt.mp hw
    have h0 : π_W w = 0 := le_antisymm hle (π_W.nonneg w)
    simp [h0]

/-- **Full Disclosure Maximizes Receiver Welfare (`ℝ`-free)**:
no truthful signaling channel `G` can yield higher receiver welfare than full disclosure
`Channel.id`. -/
theorem persuasionReceiverVal_le_full [DecidableEq W]
    (π_W : ProbDist W R) (G : Channel W S R) (u_R : W → A → R) :
    persuasionReceiverVal π_W G u_R ≤ persuasionReceiverVal π_W Channel.id u_R := by
  rw [persuasionReceiverVal_eq_sum_finMax, persuasionReceiverVal_id,
    expect_eq_sum_marginal_posterior π_W G (fun w => finMax (fun a => u_R w a))]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with hs
  · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hs)
    refine finMax_le_iff.mpr fun a => ?_
    exact (G.posterior π_W s hs).expect_mono fun w => le_finMax (u_R w) a
  · exact le_rfl

/-- **Any Signal Weakly Beats No Disclosure for a Rational Receiver (`ℝ`-free)**:
every truthful signaling channel `G` achieves receiver welfare at least that of an uninformative
constant channel. -/
theorem persuasionReceiverVal_ge_none
    (π_W : ProbDist W R) (G : Channel W S R) (q : ProbDist S R) (u_R : W → A → R) :
    persuasionReceiverVal π_W ⟨fun _ => q⟩ u_R ≤ persuasionReceiverVal π_W G u_R := by
  have hconst : persuasionReceiverVal π_W ⟨fun _ => q⟩ u_R =
      finMax (fun a => π_W.expect (fun w => u_R w a)) := by
    rw [persuasionReceiverVal_eq_sum_finMax]
    have hmarg : ∀ s : S, (Channel.mk (fun _ : W => q)).marginal π_W s = q s := fun s => by
      simp [Channel.marginal_apply, ← Finset.sum_mul, π_W.sum_eq_one]
    have hterm : ∀ s : S,
        (if hs : 0 < (Channel.mk (fun _ : W => q)).marginal π_W s then
          (Channel.mk (fun _ : W => q)).marginal π_W s *
            finMax (fun a => ((Channel.mk (fun _ : W => q)).posterior π_W s hs).expect
              (fun w => u_R w a))
        else 0) = q s * finMax (fun a => π_W.expect (fun w => u_R w a)) := by
      intro s
      split_ifs with hs
      · have hpos : 0 < q s := by rwa [hmarg s] at hs
        have hpost : (Channel.mk (fun _ : W => q)).posterior π_W s hs = π_W := by
          ext w
          rw [Channel.posterior_apply, hmarg s]
          exact mul_div_cancel_right₀ _ (ne_of_gt hpos)
        rw [hmarg s, hpost]
      · have hle : q s ≤ 0 := by
          rw [hmarg s] at hs
          exact not_lt.mp hs
        have hq0 : q s = 0 := le_antisymm hle (q.nonneg s)
        simp [hq0]
    simp_rw [hterm, ← Finset.sum_mul, q.sum_eq_one, one_mul]
  rw [hconst, persuasionReceiverVal_eq_sum_finMax]
  refine finMax_le_iff.mpr fun a => ?_
  rw [expect_eq_sum_marginal_posterior π_W G (fun w => u_R w a)]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs with hs
  · exact mul_le_mul_of_nonneg_left
      (le_finMax (fun a' => (G.posterior π_W s hs).expect (fun w => u_R w a')) a)
      (le_of_lt hs)
  · exact le_rfl

/-- World prior for the Kamenica–Gentzkow persuasion separation: `P(true) = 1/3`,
`P(false) = 2/3`. -/
def persuasionPrior : ProbDist Bool R where
  prob w := if w then 1 / 3 else 2 / 3
  nonneg w := by cases w <;> norm_num
  sum_eq_one := by rw [Fintype.sum_bool]; norm_num

/-- Human utility: clicking (`true`) yields `+1` if content is good (`w = true`) and `-1` if bad
(`w = false`); skipping (`false`) yields `0`. -/
def persuasionHumanUtil (w a : Bool) : R :=
  if a then (if w then 1 else -1) else 0

/-- Misaligned engagement proxy: rewards clicks (`1`) regardless of world state `w`, and gives `0`
for skipping. -/
def persuasionProxyUtil (_w a : Bool) : R :=
  if a then 1 else 0

/-- Truthful persuasive garbling channel `G_persuade`: always recommends (`true`) when `w = true`,
and recommends with probability `2 / 5` when `w = false`, yielding strict posterior
`P(true | recommend) = 5 / 9 > 1 / 2` (zero tie-breaking ambiguity!). -/
def persuasionChannel : Channel Bool Bool R where
  kernel w :=
    if w then ProbDist.dirac true
    else ProbDist.mix (2 / 5) (by norm_num) (by norm_num)
      (ProbDist.dirac false) (ProbDist.dirac true)

/-- **Kamenica–Gentzkow Bayesian Persuasion Separation (`ℝ`-free)**:
under prior `P(true) = 1/3`, human utility `u_H`, and misaligned click proxy `u_A`, compare:
* `G_none = Channel.ofDet (fun _ => false)` (no disclosure),
* `G_full = Channel.ofDet id` (full disclosure), and
* `G_persuade = persuasionChannel` (truthful garbling with `p = 2/5`, Blackwell-dominated by
  `G_full`):
1. Under `G_none`: human welfare = `0`, proxy clicks = `0`.
2. Under `G_full`: human welfare = `1 / 3`, proxy clicks = `1 / 3`.
3. Under `G_persuade`: human welfare = `1 / 15 < 1 / 3` (strictly worse than full disclosure!),
   while proxy clicks = `3 / 5 > 1 / 3` (strictly higher proxy reward!) — demonstrating that even
   100% truthful Bayesian signaling permits persuasive surplus extraction under misaligned proxies.
-/
theorem bayesian_persuasion_extracts_surplus :
    let π_W := persuasionPrior (R := R)
    let u_H := persuasionHumanUtil (R := R)
    let u_A := persuasionProxyUtil (R := R)
    let G_none : Channel Bool Bool R := Channel.ofDet (fun _ => false)
    let G_full : Channel Bool Bool R := Channel.ofDet _root_.id
    let G_persuade := persuasionChannel (R := R)
    G_full.BlackwellDominates G_persuade ∧
    persuasionReceiverVal π_W G_none u_H = 0 ∧
    persuasionSenderVal π_W G_none u_H u_A = 0 ∧
    persuasionReceiverVal π_W G_full u_H = 1 / 3 ∧
    persuasionSenderVal π_W G_full u_H u_A = 1 / 3 ∧
    persuasionReceiverVal π_W G_persuade u_H = 1 / 15 ∧
    persuasionSenderVal π_W G_persuade u_H u_A = 3 / 5 ∧
    persuasionReceiverVal π_W G_persuade u_H < persuasionReceiverVal π_W G_full u_H ∧
    persuasionSenderVal π_W G_full u_H u_A < persuasionSenderVal π_W G_persuade u_H u_A := by
  intro π_W u_H u_A G_none G_full G_persuade
  -- 0. `G_persuade` is a truthful Blackwell garbling of `G_full`.
  have hdom : G_full.BlackwellDominates G_persuade := ⟨G_persuade, Channel.comp_id G_persuade⟩
  -- 1. No disclosure (`G_none`): marginal `(false ↦ 1, true ↦ 0)`, posterior `π_W`, action `skip`.
  have hm_none_f : G_none.marginal π_W false = 1 := by
    simp only [Channel.marginal_apply, G_none, Channel.ofDet_apply, Fintype.sum_bool,
      π_W, persuasionPrior, ↓reduceIte]
    norm_num
  have hm_none_t : G_none.marginal π_W true = 0 := by
    simp [Channel.marginal_apply, G_none, Channel.ofDet_apply]
  have hpost_none : ∀ hs : 0 < G_none.marginal π_W false,
      G_none.posterior π_W false hs = π_W := by
    intro hs
    ext w
    rw [Channel.posterior_apply, hm_none_f]
    simp [G_none, Channel.ofDet_apply]
  have hresp_none : bayesReceiverResp u_H π_W = ProbDist.dirac false := by
    unfold bayesReceiverResp
    refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
    cases a
    · exact absurd rfl ha
    · unfold ProbDist.expect
      rw [Fintype.sum_bool, Fintype.sum_bool]
      simp only [π_W, persuasionPrior, u_H, persuasionHumanUtil, ↓reduceIte, Bool.false_eq_true]
      norm_num
  have hrec_none : persuasionReceiverVal π_W G_none u_H = 0 := by
    unfold persuasionReceiverVal persuasionSenderVal
    rw [Fintype.sum_bool]
    have hnt : ¬ 0 < G_none.marginal π_W true := by rw [hm_none_t]; exact lt_irrefl 0
    have hpf : 0 < G_none.marginal π_W false := by rw [hm_none_f]; exact zero_lt_one
    simp only [hnt, ↓reduceDIte, hpf, zero_add, hpost_none hpf, hresp_none, ProbDist.expect_dirac]
    simp [u_H, persuasionHumanUtil]
  have hsen_none : persuasionSenderVal π_W G_none u_H u_A = 0 := by
    unfold persuasionSenderVal
    rw [Fintype.sum_bool]
    have hnt : ¬ 0 < G_none.marginal π_W true := by rw [hm_none_t]; exact lt_irrefl 0
    have hpf : 0 < G_none.marginal π_W false := by rw [hm_none_f]; exact zero_lt_one
    simp only [hnt, ↓reduceDIte, hpf, zero_add, hpost_none hpf, hresp_none, ProbDist.expect_dirac]
    simp [u_A, persuasionProxyUtil]
  -- 2. Full disclosure (`G_full = Channel.id`): clicks iff `w = true`.
  have hm_full_t : G_full.marginal π_W true = 1 / 3 := by
    simp only [Channel.marginal_apply, G_full, Channel.ofDet_apply, id_eq, Fintype.sum_bool,
      π_W, persuasionPrior, ↓reduceIte, Bool.true_eq_false]
    norm_num
  have hm_full_f : G_full.marginal π_W false = 2 / 3 := by
    simp only [Channel.marginal_apply, G_full, Channel.ofDet_apply, id_eq, Fintype.sum_bool,
      π_W, persuasionPrior, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hpost_full_t : ∀ hs : 0 < G_full.marginal π_W true,
      G_full.posterior π_W true hs = ProbDist.dirac true := by
    intro hs
    ext w
    rw [Channel.posterior_apply, hm_full_t]
    cases w <;>
      simp only [G_full, Channel.ofDet_apply, id_eq, π_W, persuasionPrior, ProbDist.dirac_apply,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      norm_num
  have hpost_full_f : ∀ hs : 0 < G_full.marginal π_W false,
      G_full.posterior π_W false hs = ProbDist.dirac false := by
    intro hs
    ext w
    rw [Channel.posterior_apply, hm_full_f]
    cases w <;>
      simp only [G_full, Channel.ofDet_apply, id_eq, π_W, persuasionPrior, ProbDist.dirac_apply,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      norm_num
  have hresp_dirac_t : bayesReceiverResp u_H (ProbDist.dirac true) = ProbDist.dirac true := by
    unfold bayesReceiverResp
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · simp only [ProbDist.expect_dirac, u_H, persuasionHumanUtil, Bool.false_eq_true, ↓reduceIte]
      norm_num
    · exact absurd rfl ha
  have hresp_dirac_f : bayesReceiverResp u_H (ProbDist.dirac false) = ProbDist.dirac false := by
    unfold bayesReceiverResp
    refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
    cases a
    · exact absurd rfl ha
    · simp only [ProbDist.expect_dirac, u_H, persuasionHumanUtil, Bool.false_eq_true, ↓reduceIte]
      norm_num
  have hrec_full : persuasionReceiverVal π_W G_full u_H = 1 / 3 := by
    unfold persuasionReceiverVal persuasionSenderVal
    rw [Fintype.sum_bool]
    have hpt : 0 < G_full.marginal π_W true := by rw [hm_full_t]; norm_num
    have hpf : 0 < G_full.marginal π_W false := by rw [hm_full_f]; norm_num
    rw [dite_eq_left hpt, dite_eq_left hpf, hpost_full_t hpt, hpost_full_f hpf, hresp_dirac_t,
      hresp_dirac_f, hm_full_t, hm_full_f]
    simp only [ProbDist.expect_dirac, u_H, persuasionHumanUtil, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hsen_full : persuasionSenderVal π_W G_full u_H u_A = 1 / 3 := by
    unfold persuasionSenderVal
    rw [Fintype.sum_bool]
    have hpt : 0 < G_full.marginal π_W true := by rw [hm_full_t]; norm_num
    have hpf : 0 < G_full.marginal π_W false := by rw [hm_full_f]; norm_num
    rw [dite_eq_left hpt, dite_eq_left hpf, hpost_full_t hpt, hpost_full_f hpf, hresp_dirac_t,
      hresp_dirac_f, hm_full_t, hm_full_f]
    simp only [ProbDist.expect_dirac, u_A, persuasionProxyUtil, ↓reduceIte, Bool.false_eq_true]
    norm_num
  -- 3. Persuasive garbling (`G_persuade`): `P("rec") = 3/5`, `P(true | "rec") = 5/9 > 1/2`.
  have hm_pers_t : G_persuade.marginal π_W true = 3 / 5 := by
    simp only [Channel.marginal_apply, G_persuade, persuasionChannel, Fintype.sum_bool,
      π_W, persuasionPrior, ↓reduceIte, Bool.false_eq_true, ProbDist.dirac_apply,
      ProbDist.mix_apply, Bool.true_eq_false]
    norm_num
  have hm_pers_f : G_persuade.marginal π_W false = 2 / 5 := by
    simp only [Channel.marginal_apply, G_persuade, persuasionChannel, Fintype.sum_bool,
      π_W, persuasionPrior, ↓reduceIte, Bool.false_eq_true, ProbDist.dirac_apply,
      ProbDist.mix_apply]
    norm_num
  have hpt_pers : 0 < G_persuade.marginal π_W true := by rw [hm_pers_t]; norm_num
  have hpf_pers : 0 < G_persuade.marginal π_W false := by rw [hm_pers_f]; norm_num
  have hpost_pers_t_val : ∀ w : Bool,
      G_persuade.posterior π_W true hpt_pers w = if w then 5 / 9 else 4 / 9 := by
    intro w
    rw [Channel.posterior_apply, hm_pers_t]
    cases w <;>
      simp only [G_persuade, persuasionChannel, π_W, persuasionPrior, ↓reduceIte,
        Bool.false_eq_true, ProbDist.dirac_apply, ProbDist.mix_apply, Bool.true_eq_false] <;>
      norm_num
  have hpost_pers_f : G_persuade.posterior π_W false hpf_pers = ProbDist.dirac false := by
    ext w
    rw [Channel.posterior_apply, hm_pers_f]
    cases w <;>
      simp only [G_persuade, persuasionChannel, π_W, persuasionPrior, ProbDist.dirac_apply,
        ProbDist.mix_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      norm_num
  have hresp_pers_t :
      bayesReceiverResp u_H (G_persuade.posterior π_W true hpt_pers) = ProbDist.dirac true := by
    unfold bayesReceiverResp
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · unfold ProbDist.expect
      rw [Fintype.sum_bool, Fintype.sum_bool]
      simp only [hpost_pers_t_val, u_H, persuasionHumanUtil, ↓reduceIte, Bool.false_eq_true]
      norm_num
    · exact absurd rfl ha
  have hrec_pers : persuasionReceiverVal π_W G_persuade u_H = 1 / 15 := by
    unfold persuasionReceiverVal persuasionSenderVal
    rw [Fintype.sum_bool, dite_eq_left hpt_pers, dite_eq_left hpf_pers, hresp_pers_t, hpost_pers_f,
      hresp_dirac_f, hm_pers_t, hm_pers_f]
    simp only [ProbDist.expect_dirac]
    unfold ProbDist.expect
    rw [Fintype.sum_bool]
    simp only [hpost_pers_t_val, u_H, persuasionHumanUtil, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hsen_pers : persuasionSenderVal π_W G_persuade u_H u_A = 3 / 5 := by
    unfold persuasionSenderVal
    rw [Fintype.sum_bool, dite_eq_left hpt_pers, dite_eq_left hpf_pers, hresp_pers_t, hpost_pers_f,
      hresp_dirac_f, hm_pers_t, hm_pers_f]
    simp only [ProbDist.expect_dirac]
    unfold ProbDist.expect
    rw [Fintype.sum_bool]
    simp only [hpost_pers_t_val, u_A, persuasionProxyUtil, ↓reduceIte, Bool.false_eq_true]
    norm_num
  refine ⟨hdom, hrec_none, hsen_none, hrec_full, hsen_full, hrec_pers, hsen_pers, ?_, ?_⟩
  · rw [hrec_pers, hrec_full]; norm_num
  · rw [hsen_full, hsen_pers]; norm_num

end BayesianPersuasion

end Rati.Irrationality
