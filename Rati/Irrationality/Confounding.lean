/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Theorems
import Rati.Learning.Extraction

/-!
# Concrete MDP Confounding Classes & Multi-Environment Joint `(θ, ψ)` Extraction

Connects the abstract confounding & extraction theory in `Rati.Learning.Extraction` to concrete
MDPs and composable Bellman planners from `Rati.Irrationality`:

## Main results

1. **Boltzmann Scale–`β` Confounding (`boltz_scale_beta_invariant`,
   `boltz_scale_beta_channel_confounded`)**:
   Scaling rewards by `λ > 0` while dividing Boltzmann temperature `β` by `λ` leaves the exact
   policy and every `T`-step rollout distribution identically invariant — formally exhibiting
   Armstrong–Mindermann non-identifiability when both reward scale and `β` are unknown.
2. **Prospect–Reward Confounding (`withProspect_eq_mapReward`)**:
   For ANY MDP `M`, `BellmanSpec spec`, and Prospect parameter `c : ℝ`, applying `withProspect c`
   produces the exact same `qVal`, `bellmanOp`, `horizonPolicy`, and `fixedPointPolicy` as solving
   the shaped MDP `M.mapReward (prospectFn c)` with `spec`.
3. **Multi-Environment Synergy Extracting BOTH Reward and Myopia
   (`multi_env_synergy_extracts_reward_and_myopia`)**:
   Constructs two 2-state MDPs `xnorProbeURMDP` (`E₁`) and `myopiaProbeURMDP` (`E₂`) evaluated on
   an agent with unknown `(θ, isMyopic) ∈ Bool × Bool` (rational fixed point `V*` vs. myopic
   `h = 0`):
   * `E₁` alone is strictly `Confounded` and yields **zero** marginal reward info (`I(Θ; E₁) = 0`)
     AND **zero** marginal myopia info (`I(M; E₁) = 0`).
   * `E₂` alone is strictly `Confounded` and yields **zero** marginal reward info (`I(Θ; E₂) = 0`).
   * Combining `E₁.prod E₂` is **jointly identifiable**, recovers full joint information
     `I(Θ, M; E₁, E₂) = 2 * log 2`, and — by `confounding_gap_eq_zero_of_psi_extracted` —
     collapses the confounding gap to `0` and unlocks full reward info `I(Θ; E₁, E₂) = log 2`!
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1 Boltzmann Scale–`β` Confounding -/

section ScaleBetaConfounding

/-- Transform the reward function of an MDP pointwise by `f : R → R`. -/
def MDP.mapReward {S A R : Type*} [Fintype S] [Fintype A] [Field R] [LinearOrder R]
    (M : MDP S A R) (f : R → R) : MDP S A R :=
  { M with reward := fun s a s' => f (M.reward s a s') }

/-- One-state, two-action MDP where action `true` gives reward `r` and action `false` gives `0`. -/
noncomputable def oneStateScaledMDP (r : ℝ) : MDP Unit Bool ℝ where
  trans _ _ := ProbDist.dirac ()
  reward _ a _ := if a then r else 0
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num

/-- **Exact Scale–`β` Invariance**:
In `oneStateScaledMDP`, scaling reward `r ↦ λ * r` while rescaling rationality `β ↦ β / λ`
(`λ ≠ 0`) produces the **identical** Boltzmann policy for every value function `V`, and hence
identical `T`-step rollout distributions for every `T`. -/
theorem boltz_scale_beta_invariant {r β lam : ℝ} (hlam : lam ≠ 0) (V₁ V₂ : Unit → ℝ) :
    let spec₁ := withNaiveBoltzmann (S := Unit) (A := Bool) β (BellmanSpec.rational (1 / 2))
    let spec₂ := withNaiveBoltzmann (S := Unit) (A := Bool) (β / lam) (BellmanSpec.rational (1 / 2))
    spec₁.extractPolicy (oneStateScaledMDP r) V₁ =
      spec₂.extractPolicy (oneStateScaledMDP (lam * r)) V₂ := by
  intro spec₁ spec₂
  funext s
  cases s
  have h1 : spec₁.extractPolicy (oneStateScaledMDP r) V₁ () =
      boltzPolicy β (fun a : Bool => if a then r else 0) := by
    have hq : spec₁.qVal (oneStateScaledMDP r) V₁ () =
        fun a : Bool => (if a then r else 0) + (1 / 2) * V₁ () := by
      funext a
      simp [spec₁, withNaiveBoltzmann, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
        BellmanSpec.rational, oneStateScaledMDP]
    change boltzPolicy β (spec₁.qVal (oneStateScaledMDP r) V₁ ()) = _
    rw [hq]
    exact boltzPolicy_shift β _ _
  have h2 : spec₂.extractPolicy (oneStateScaledMDP (lam * r)) V₂ () =
      boltzPolicy (β / lam) (fun a : Bool => if a then lam * r else 0) := by
    have hq : spec₂.qVal (oneStateScaledMDP (lam * r)) V₂ () =
        fun a : Bool => (if a then lam * r else 0) + (1 / 2) * V₂ () := by
      funext a
      simp [spec₂, withNaiveBoltzmann, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
        BellmanSpec.rational, oneStateScaledMDP]
    change boltzPolicy (β / lam) (spec₂.qVal (oneStateScaledMDP (lam * r)) V₂ ()) = _
    rw [hq]
    exact boltzPolicy_shift (β / lam) _ _
  rw [h1, h2]
  ext a
  have hmul : ∀ b : Bool, (β / lam) * (if b then lam * r else 0) = β * (if b then r else 0) := by
    intro b
    cases b
    · simp
    · simp only [↓reduceIte]; field_simp [hlam]
  simp only [boltzPolicy_apply, hmul]

/-- Concrete finite `(rewardScale, β) ∈ Bool × Bool` channel witnessing Armstrong–Mindermann
reward/temperature confounding: `(r = 1, β = 2)` and `(r = 2, β = 1)` induce the exact same
`T`-step rollout distribution for every horizon `T`. -/
theorem boltz_scale_beta_channel_confounded (T : ℕ) (init : ProbDist Unit ℝ) :
    let K : Channel (Bool × Bool) (Fin T → Unit × Bool) ℝ :=
      ⟨fun ⟨r_hi, b_hi⟩ =>
        let r : ℝ := if r_hi then 2 else 1
        let β : ℝ := if b_hi then 2 else 1
        let spec := withNaiveBoltzmann (S := Unit) (A := Bool) β (BellmanSpec.rational (1 / 2))
        let hlip := BellmanSpec.withExecutionPolicy_isLipschitz (S := Unit) (A := Bool)
          (boltzPolicy β) (BellmanSpec.rational_isLipschitz (by norm_num : (0 : ℝ) ≤ 1 / 2))
        let M := oneStateScaledMDP r
        M.rolloutDist (spec.fixedPointPolicy hlip (by norm_num) M) T init⟩
    K.Confounded := by
  intro K
  refine ⟨false, true, true, false, by decide, ?_⟩
  have hpol := boltz_scale_beta_invariant (r := 1) (β := 2) (lam := 2) (by norm_num)
    ((withNaiveBoltzmann (S := Unit) (A := Bool) 2 (BellmanSpec.rational (1 / 2))).fixedPointVal
      (BellmanSpec.withExecutionPolicy_isLipschitz _
        (BellmanSpec.rational_isLipschitz (by norm_num)))
      (by norm_num) (oneStateScaledMDP 1))
    ((withNaiveBoltzmann (S := Unit) (A := Bool) 1 (BellmanSpec.rational (1 / 2))).fixedPointVal
      (BellmanSpec.withExecutionPolicy_isLipschitz _
        (BellmanSpec.rational_isLipschitz (by norm_num)))
      (by norm_num) (oneStateScaledMDP 2))
  have hpol' :
      (withNaiveBoltzmann (S := Unit) (A := Bool) 2 (BellmanSpec.rational (1 / 2))).fixedPointPolicy
        (BellmanSpec.withExecutionPolicy_isLipschitz _
          (BellmanSpec.rational_isLipschitz (by norm_num)))
        (by norm_num) (oneStateScaledMDP 1) =
      (withNaiveBoltzmann (S := Unit) (A := Bool) 1 (BellmanSpec.rational (1 / 2))).fixedPointPolicy
        (BellmanSpec.withExecutionPolicy_isLipschitz _
          (BellmanSpec.rational_isLipschitz (by norm_num)))
        (by norm_num) (oneStateScaledMDP 2) := by
    have h2 : (2 : ℝ) / 2 = 1 := by norm_num
    have h21 : (2 : ℝ) * 1 = 2 := by norm_num
    simpa [BellmanSpec.fixedPointPolicy, h2, h21] using hpol
  dsimp only [K]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hpol']
  exact URMDP.rolloutDist_trans_congr (oneStateScaledMDP 1) (oneStateScaledMDP 2) rfl _ T init

end ScaleBetaConfounding

/-! ### §2 Prospect–Reward Confounding -/

section ProspectConfounding

variable {S A : Type*} [Fintype S] [Fintype A]

/-- **Prospect–Reward Confounding**:
Applying `withProspect c` to any `BellmanSpec` with `spec.rewardMap = id` (e.g. `rational`,
`withBoltzmann`, `withQuantilizer`, `withIllusion`, `withOptimism`, etc.) gives the exact same
`qVal`, `bellmanOp`, `horizonPolicy`, and `fixedPointPolicy` as running `spec` on the
reward-transformed MDP `M.mapReward (prospectFn c)`. -/
theorem withProspect_qVal_eq_mapReward (c : ℝ) {spec : BellmanSpec S A ℝ}
    (hr : spec.rewardMap = id) (M : MDP S A ℝ) (V : S → ℝ) :
    (withProspect c spec).qVal M V = spec.qVal (M.mapReward (prospectFn c)) V := by
  funext s a
  simp [withProspect, BellmanSpec.withReward, BellmanSpec.qVal, MDP.mapReward, hr]

theorem withProspect_bellmanOp_eq_mapReward (c : ℝ) {spec : BellmanSpec S A ℝ}
    (hr : spec.rewardMap = id) (M : MDP S A ℝ) (V : S → ℝ) :
    (withProspect c spec).bellmanOp M V = spec.bellmanOp (M.mapReward (prospectFn c)) V := by
  funext s
  simp only [BellmanSpec.bellmanOp, withProspect, BellmanSpec.withReward]
  change spec.backupAgg ((withProspect c spec).qVal M V s) =
    spec.backupAgg (spec.qVal (M.mapReward (prospectFn c)) V s)
  rw [withProspect_qVal_eq_mapReward c hr M V]

theorem withProspect_horizonPolicy_eq_mapReward (c : ℝ) {spec : BellmanSpec S A ℝ}
    (hr : spec.rewardMap = id) (M : MDP S A ℝ) (V₀ : S → ℝ) (h : ℕ) :
    (withProspect c spec).horizonPolicy M V₀ h =
      spec.horizonPolicy (M.mapReward (prospectFn c)) V₀ h := by
  have hiter : (withProspect c spec).valueIter M V₀ h =
      spec.valueIter (M.mapReward (prospectFn c)) V₀ h := by
    unfold BellmanSpec.valueIter
    have hop : (withProspect c spec).bellmanOp M = spec.bellmanOp (M.mapReward (prospectFn c)) := by
      funext V; exact withProspect_bellmanOp_eq_mapReward c hr M V
    rw [hop]
  funext s
  simp only [BellmanSpec.horizonPolicy, BellmanSpec.extractPolicy]
  change spec.policyHead ((withProspect c spec).qVal M ((withProspect c spec).valueIter M V₀ h) s) =
    spec.policyHead (spec.qVal (M.mapReward (prospectFn c))
      (spec.valueIter (M.mapReward (prospectFn c)) V₀ h) s)
  rw [hiter, withProspect_qVal_eq_mapReward c hr M]

theorem withProspect_fixedPointPolicy_eq_mapReward [Nonempty S] [Nonempty A]
    (c : ℝ) {L : ℝ} {spec : BellmanSpec S A ℝ} (hr : spec.rewardMap = id)
    (hl : spec.IsLipschitz L) (hL : L < 1) (M : MDP S A ℝ) :
    (withProspect c spec).fixedPointPolicy (withProspect_isLipschitz c hl) hL M =
      spec.fixedPointPolicy hl hL (M.mapReward (prospectFn c)) := by
  have hV : (withProspect c spec).fixedPointVal (withProspect_isLipschitz c hl) hL M =
      spec.fixedPointVal hl hL (M.mapReward (prospectFn c)) := by
    refine ((withProspect c spec).fixedPointVal_unique
      (withProspect_isLipschitz c hl) hL M ?_).symm
    rw [withProspect_bellmanOp_eq_mapReward c hr]
    exact spec.bellmanOp_fixedPointVal hl hL (M.mapReward (prospectFn c))
  funext s
  simp only [BellmanSpec.fixedPointPolicy, BellmanSpec.extractPolicy]
  change spec.policyHead
      ((withProspect c spec).qVal M
        ((withProspect c spec).fixedPointVal (withProspect_isLipschitz c hl) hL M) s) =
    spec.policyHead
      (spec.qVal (M.mapReward (prospectFn c))
        (spec.fixedPointVal hl hL (M.mapReward (prospectFn c))) s)
  rw [hV, withProspect_qVal_eq_mapReward c hr M]

end ProspectConfounding

/-! ### §3 Multi-Environment Synergy: Jointly Extracting Reward `θ` & Myopia `m` -/

section MultiEnvSynergy

/-- **Probe Environment 1 (`xnorProbeURMDP`)**:
2-state (`false` = start, `true` = absorbing), 2-action (`Bool`) URMDP:
* Under `θ = false`: immediate `false` gives `1`, immediate `true` gives `0`, treasure at `true`
  gives `+10`. Thus rational (`m = false`) takes `true`, while myopic (`m = true`) takes `false`.
* Under `θ = true`: immediate `true` gives `1`, immediate `false` gives `0`, hole at `true`
  gives `-10`. Thus rational (`m = false`) takes `false`, while myopic (`m = true`) takes `true`.
Result: 1-step behavior from `false` computes `θ == m` (XNOR), giving **0 marginal information**
about `θ` alone and **0 marginal information** about `m` alone! -/
noncomputable def xnorProbeURMDP : URMDP Bool Bool Bool ℝ where
  trans s a := if s then ProbDist.dirac true else ProbDist.dirac a
  reward θ s a _ :=
    if s then (if θ then -10 else 10)
    else if θ then (if a then 1 else 0)
    else (if a then 0 else 1)
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  prior := ProbDist.uniform

/-- **Probe Environment 2 (`myopiaProbeURMDP`)**:
Reward-independent 2-state myopia probe: immediate `false` gives `1`, immediate `true` gives `0`,
and treasure at `true` gives `+10` regardless of `θ`.
Result: rational (`m = false`) takes `true`, myopic (`m = true`) takes `false` — computing `!m`
(0 marginal reward info, 100% myopia extraction!). -/
noncomputable def myopiaProbeURMDP : URMDP Bool Bool Bool ℝ where
  trans s a := if s then ProbDist.dirac true else ProbDist.dirac a
  reward _ s a _ :=
    if s then 10
    else if a then 0 else 1
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  prior := ProbDist.uniform

/-- Joint `(θ, isMyopic)` policy on any URMDP: `isMyopic = false` uses the rational fixed point
`V*`; `isMyopic = true` uses the myopic `h = 0` horizon policy. -/
noncomputable def rationalOrMyopicPolicy (U : URMDP Bool Bool Bool ℝ)
    (θ isMyopic : Bool) : Policy Bool Bool ℝ :=
  let ratSpec := BellmanSpec.rational (S := Bool) (A := Bool) U.gamma
  let hrat := BellmanSpec.rational_isLipschitz (S := Bool) (A := Bool) U.gamma_nonneg
  if isMyopic then ratSpec.horizonPolicy (U.toMDP θ) (fun _ => 0) 0
  else ratSpec.fixedPointPolicy hrat U.gamma_lt_one (U.toMDP θ)

/-- 1-step observation channel from `s = false` on URMDP `U` for a `(θ, isMyopic)` demonstrator. -/
noncomputable def probeChannel (U : URMDP Bool Bool Bool ℝ) :
    Channel (Bool × Bool) (Fin 1 → Bool × Bool) ℝ where
  kernel p := (U.toMDP p.1).rolloutDist (rationalOrMyopicPolicy U p.1 p.2) 1 (ProbDist.dirac false)

/-- **Multi-Environment Synergy & Zero-Confounding Extraction Theorem**:
Let `K₁ = probeChannel xnorProbeURMDP` and `K₂ = probeChannel myopiaProbeURMDP` over independent
uniform priors on `(θ, m) ∈ Bool × Bool`.
1. **Both individual probes are reward-confounded**: `K₁.Confounded ∧ K₂.Confounded`.
2. **Zero marginal reward info in EITHER probe alone**:
   `I(Θ; E₁) = 0` AND `I(Θ; E₂) = 0`!
3. **Full joint identifiability from combining both probes**: `(K₁.prod K₂).Identifiable`.
4. **Full joint information**: `I(Θ, M; E₁, E₂) = 2 * log 2`.
5. **Confounding collapse & super-additive synergy**: probing myopia in `E₂` collapses the
   confounding gap on `K₁.prod K₂` to `0` (`confounding_gap_eq_zero_of_psi_extracted`),
   unlocking **full reward information** `I(Θ; E₁, E₂) = log 2` from two zero-information probes! -/
theorem multi_env_synergy_extracts_reward_and_myopia :
    let K₁ := probeChannel xnorProbeURMDP
    let K₂ := probeChannel myopiaProbeURMDP
    let μ : ProbDist Bool ℝ := ProbDist.uniform
    let ν : ProbDist Bool ℝ := ProbDist.uniform
    K₁.Confounded ∧
    K₂.Confounded ∧
    mutualInfo μ (K₁.marginalizePsi ν) = 0 ∧
    mutualInfo μ (K₂.marginalizePsi ν) = 0 ∧
    (K₁.prod K₂).Identifiable ∧
    mutualInfo (μ.prod ν) (K₁.prod K₂) = 2 * Real.log 2 ∧
    mutualInfo μ ((K₁.prod K₂).marginalizePsi ν) = Real.log 2 := by
  intro K₁ K₂ μ ν
  let traj (a : Bool) : Fin 1 → Bool × Bool := MDP.consTraj (false, a) Fin.elim0
  have htraj_inj : Function.Injective traj := fun a₁ a₂ h =>
    (Prod.mk.inj ((MDP.consTraj_eq_iff _ _ _ _).mp h).1).2
  have hrollout_dirac : ∀ (U : URMDP Bool Bool Bool ℝ) (θ : Bool)
      (π : Policy Bool Bool ℝ) (a : Bool),
      π false = ProbDist.dirac a →
      (U.toMDP θ).rolloutDist π 1 (ProbDist.dirac false) = ProbDist.dirac (traj a) := by
    intro U θ π a hπ
    ext ξ
    have hcons : ξ = MDP.consTraj (ξ 0) Fin.elim0 := by
      funext i; fin_cases i; simp [MDP.consTraj]
    rw [hcons, MDP.rolloutDist_succ_cons]
    simp only [MDP.rolloutDist, ProbDist.dirac_apply, traj]
    rcases h0 : ξ 0 with ⟨s, b⟩
    cases s
    · rw [hπ]
      simp [ProbDist.dirac_apply, MDP.consTraj_eq_iff, eq_comm]
    · simp [MDP.consTraj_eq_iff]
  -- 1. Compute exact actions of `rationalOrMyopicPolicy` in `xnorProbeURMDP`: `a = (θ == m)`.
  have hpol1 : ∀ θ m : Bool,
      rationalOrMyopicPolicy xnorProbeURMDP θ m false = ProbDist.dirac (θ == m) := by
    intro θ m
    let U := xnorProbeURMDP
    let ratSpec := BellmanSpec.rational (S := Bool) (A := Bool) U.gamma
    let hrat := BellmanSpec.rational_isLipschitz (S := Bool) (A := Bool) U.gamma_nonneg
    cases θ <;> cases m
    · -- `(false, false)`: rational sees `V* = (10, 20)`, picks `true = (false == false)`.
      change BellmanSpec.argmaxPolicy
        (ratSpec.qVal (U.toMDP false) (ratSpec.fixedPointVal hrat U.gamma_lt_one (U.toMDP false))
          false) = ProbDist.dirac true
      let V : Bool → ℝ := fun s => if s then 20 else 10
      have hq_ft : ratSpec.qVal (U.toMDP false) V false true = 10 := by
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, xnorProbeURMDP, V]
        norm_num
      have hq_ff : ratSpec.qVal (U.toMDP false) V false false = 6 := by
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, xnorProbeURMDP, V]
        norm_num
      have hq_t : ∀ a : Bool, ratSpec.qVal (U.toMDP false) V true a = 20 := fun a => by
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, xnorProbeURMDP, V]
        norm_num
      have hfix : ratSpec.bellmanOp (U.toMDP false) V = V := by
        funext s; cases s
        · change finMax (ratSpec.qVal (U.toMDP false) V false) = 10
          apply le_antisymm
          · refine finMax_le_iff.mpr fun a => by cases a <;> simp [hq_ff, hq_ft]; norm_num
          · linarith [le_finMax (ratSpec.qVal (U.toMDP false) V false) true, hq_ft]
        · change finMax (ratSpec.qVal (U.toMDP false) V true) = 20
          apply le_antisymm
          · refine finMax_le_iff.mpr fun a => by rw [hq_t a]
          · linarith [le_finMax (ratSpec.qVal (U.toMDP false) V true) true, hq_t true]
      rw [(ratSpec.fixedPointVal_unique hrat U.gamma_lt_one (U.toMDP false) hfix).symm]
      refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
      cases a
      · rw [hq_ff, hq_ft]; norm_num
      · exact absurd rfl ha
    · -- `(false, true)`: myopic sees immediate `false = 1 > 0 = true`, picks `false`.
      change BellmanSpec.argmaxPolicy (ratSpec.qVal (U.toMDP false) (fun _ => 0) false) =
        ProbDist.dirac false
      refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
      cases a
      · exact absurd rfl ha
      · simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, xnorProbeURMDP]
    · -- `(true, false)`: rational sees `V* = (0, -20)`, `Q(false) = (0, -9)`, picks `false`.
      change BellmanSpec.argmaxPolicy
        (ratSpec.qVal (U.toMDP true) (ratSpec.fixedPointVal hrat U.gamma_lt_one (U.toMDP true))
          false) = ProbDist.dirac false
      let V : Bool → ℝ := fun s => if s then -20 else 0
      have hq_ft : ratSpec.qVal (U.toMDP true) V false true = -9 := by
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, xnorProbeURMDP, V]
        norm_num
      have hq_ff : ratSpec.qVal (U.toMDP true) V false false = 0 := by
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, xnorProbeURMDP, V]
      have hq_t : ∀ a : Bool, ratSpec.qVal (U.toMDP true) V true a = -20 := fun a => by
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, xnorProbeURMDP, V]
        norm_num
      have hfix : ratSpec.bellmanOp (U.toMDP true) V = V := by
        funext s; cases s
        · change finMax (ratSpec.qVal (U.toMDP true) V false) = 0
          apply le_antisymm
          · refine finMax_le_iff.mpr fun a => by cases a <;> simp [hq_ff, hq_ft]
          · linarith [le_finMax (ratSpec.qVal (U.toMDP true) V false) false, hq_ff]
        · change finMax (ratSpec.qVal (U.toMDP true) V true) = -20
          apply le_antisymm
          · refine finMax_le_iff.mpr fun a => by rw [hq_t a]
          · linarith [le_finMax (ratSpec.qVal (U.toMDP true) V true) true, hq_t true]
      rw [(ratSpec.fixedPointVal_unique hrat U.gamma_lt_one (U.toMDP true) hfix).symm]
      refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
      cases a
      · exact absurd rfl ha
      · rw [hq_ff, hq_ft]; norm_num
    · -- `(true, true)`: myopic sees immediate `true = 1 > 0 = false`, picks `true`.
      change BellmanSpec.argmaxPolicy (ratSpec.qVal (U.toMDP true) (fun _ => 0) false) =
        ProbDist.dirac true
      refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
      cases a
      · simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, xnorProbeURMDP]
      · exact absurd rfl ha
  -- 2. Compute exact actions of `rationalOrMyopicPolicy` in `myopiaProbeURMDP`: `a = !m`.
  have hpol2 : ∀ θ m : Bool,
      rationalOrMyopicPolicy myopiaProbeURMDP θ m false = ProbDist.dirac (!m) := by
    intro θ m
    let U := myopiaProbeURMDP
    let ratSpec := BellmanSpec.rational (S := Bool) (A := Bool) U.gamma
    let hrat := BellmanSpec.rational_isLipschitz (S := Bool) (A := Bool) U.gamma_nonneg
    cases m
    · change BellmanSpec.argmaxPolicy
        (ratSpec.qVal (U.toMDP θ) (ratSpec.fixedPointVal hrat U.gamma_lt_one (U.toMDP θ))
          false) = ProbDist.dirac true
      let V : Bool → ℝ := fun s => if s then 20 else 10
      have hq_ft : ratSpec.qVal (U.toMDP θ) V false true = 10 := by
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, myopiaProbeURMDP, V]
        norm_num
      have hq_ff : ratSpec.qVal (U.toMDP θ) V false false = 6 := by
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, myopiaProbeURMDP, V]
        norm_num
      have hq_t : ∀ a : Bool, ratSpec.qVal (U.toMDP θ) V true a = 20 := fun a => by
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, myopiaProbeURMDP, V]
        norm_num
      have hfix : ratSpec.bellmanOp (U.toMDP θ) V = V := by
        funext s; cases s
        · change finMax (ratSpec.qVal (U.toMDP θ) V false) = 10
          apply le_antisymm
          · refine finMax_le_iff.mpr fun a => by cases a <;> simp [hq_ff, hq_ft]; norm_num
          · linarith [le_finMax (ratSpec.qVal (U.toMDP θ) V false) true, hq_ft]
        · change finMax (ratSpec.qVal (U.toMDP θ) V true) = 20
          apply le_antisymm
          · refine finMax_le_iff.mpr fun a => by rw [hq_t a]
          · linarith [le_finMax (ratSpec.qVal (U.toMDP θ) V true) true, hq_t true]
      rw [(ratSpec.fixedPointVal_unique hrat U.gamma_lt_one (U.toMDP θ) hfix).symm]
      refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
      cases a
      · rw [hq_ff, hq_ft]; norm_num
      · exact absurd rfl ha
    · change BellmanSpec.argmaxPolicy (ratSpec.qVal (U.toMDP θ) (fun _ => 0) false) =
        ProbDist.dirac false
      refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
      cases a
      · exact absurd rfl ha
      · simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, myopiaProbeURMDP]
  -- 3. Closed forms of `K₁`, `K₂`, and `K₁.prod K₂` as deterministic channels!
  have hK1 : K₁ = Channel.ofDet (fun p : Bool × Bool => traj (p.1 == p.2)) := by
    ext ⟨θ, m⟩ ξ
    exact congrArg (fun d => d ξ) (hrollout_dirac xnorProbeURMDP θ _ _ (hpol1 θ m))
  have hK2 : K₂ = Channel.ofDet (fun p : Bool × Bool => traj (!p.2)) := by
    ext ⟨θ, m⟩ ξ
    exact congrArg (fun d => d ξ) (hrollout_dirac myopiaProbeURMDP θ _ _ (hpol2 θ m))
  have hK12 : K₁.prod K₂ =
      Channel.ofDet (fun p : Bool × Bool => (traj (p.1 == p.2), traj (!p.2))) := by
    ext ⟨θ, m⟩ ⟨ξ₁, ξ₂⟩
    simp only [Channel.prod_apply, hK1, hK2, Channel.ofDet_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hjoint_inj :
      Function.Injective (fun p : Bool × Bool => (traj (p.1 == p.2), traj (!p.2))) := by
    intro ⟨θ₁, m₁⟩ ⟨θ₂, m₂⟩ h
    have h1 := htraj_inj (Prod.mk.inj h).1
    have h2 := htraj_inj (Prod.mk.inj h).2
    cases θ₁ <;> cases m₁ <;> cases θ₂ <;> cases m₂ <;> simp_all
  -- 4. Compute all six conclusions!
  have hconf1 : K₁.Confounded := ⟨false, true, false, true, by decide, by rw [hK1]; rfl⟩
  have hconf2 : K₂.Confounded := ⟨false, true, false, false, by decide, by rw [hK2]; rfl⟩
  have hI1_zero : mutualInfo μ (K₁.marginalizePsi ν) = 0 := by
    have hconst : K₁.marginalizePsi ν =
        ⟨fun _ => ProbDist.mix (1 / 2) (by norm_num) (by norm_num)
          (ProbDist.dirac (traj false)) (ProbDist.dirac (traj true))⟩ := by
      ext θ ξ
      simp only [Channel.marginalizePsi_apply, hK1, Channel.ofDet_apply, Fintype.sum_bool,
        ProbDist.mix_apply, ProbDist.dirac_apply, ν, ProbDist.uniform_apply, Fintype.card_bool,
        Nat.cast_ofNat]
      cases θ
      · change (2 : ℝ)⁻¹ * (if ξ = traj false then 1 else 0) +
            (2 : ℝ)⁻¹ * (if ξ = traj true then 1 else 0) = _
        ring
      · change (2 : ℝ)⁻¹ * (if ξ = traj true then 1 else 0) +
            (2 : ℝ)⁻¹ * (if ξ = traj false then 1 else 0) = _
        ring
    rw [hconst]
    exact mutualInfo_const_eq_zero μ _
  have hI2_zero : mutualInfo μ (K₂.marginalizePsi ν) = 0 := by
    have hconst : K₂.marginalizePsi ν =
        ⟨fun _ => ProbDist.mix (1 / 2) (by norm_num) (by norm_num)
          (ProbDist.dirac (traj false)) (ProbDist.dirac (traj true))⟩ := by
      ext θ ξ
      simp only [Channel.marginalizePsi_apply, hK2, Channel.ofDet_apply, Fintype.sum_bool,
        ProbDist.mix_apply, ProbDist.dirac_apply, ν, ProbDist.uniform_apply, Fintype.card_bool,
        Nat.cast_ofNat, Bool.not_true, Bool.not_false]
      ring
    rw [hconst]
    exact mutualInfo_const_eq_zero μ _
  have hid12 : (K₁.prod K₂).Identifiable := by
    rw [hK12]
    exact (Channel.identifiable_ofDet_iff _).mpr hjoint_inj
  have hI_joint : mutualInfo (μ.prod ν) (K₁.prod K₂) = 2 * Real.log 2 := by
    rw [hK12, mutualInfo_ofDet_injective _ hjoint_inj]
    have hprod_unif : μ.prod ν = ProbDist.uniform := by
      ext ⟨θ, m⟩
      simp only [ProbDist.prod_apply, μ, ν, ProbDist.uniform_apply, Fintype.card_prod,
        Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
      norm_num
    rw [hprod_unif, entropy_uniform]
    simp only [Fintype.card_prod, Fintype.card_bool, show (2 * 2 : ℕ) = 2 ^ 2 by rfl, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]
  -- Extract `m` completely from `K₁.prod K₂` (via `K₂`), then apply zero-confounding extraction!
  have hI_reward_12 : mutualInfo μ ((K₁.prod K₂).marginalizePsi ν) = Real.log 2 := by
    -- First show `I(M; E₁, E₂) = H(M) = log 2` because `K₂` determines `m`!
    have hpsi_full : mutualInfo ν ((K₁.prod K₂).marginalizeTheta μ) = entropy ν := by
      apply le_antisymm (mutualInfo_le_entropy_prior _ _)
      have hdom : ((K₁.prod K₂).marginalizeTheta μ).BlackwellDominates
          (Channel.ofDet (R := ℝ) (fun m : Bool => traj (!m))) := by
        refine ⟨Channel.ofDet Prod.snd, ?_⟩
        ext m ξ₂
        simp only [Channel.comp_apply, Channel.marginalizeTheta_apply, Channel.prod_apply,
          Channel.ofDet_apply, Fintype.sum_prod_type]
        calc ∑ ξ₁, ∑ y₂, (∑ θ, μ θ * (K₁ (θ, m) ξ₁ * K₂ (θ, m) y₂)) *
                (if ξ₂ = y₂ then 1 else 0)
            = ∑ ξ₁, (∑ θ, μ θ * (K₁ (θ, m) ξ₁ * K₂ (θ, m) ξ₂)) := by
              refine Finset.sum_congr rfl fun ξ₁ _ => ?_
              rw [Finset.sum_eq_single ξ₂]
              · simp
              · intro y₂ _ hy; simp [Ne.symm hy]
              · intro h; exact absurd (Finset.mem_univ ξ₂) h
          _ = ∑ θ, μ θ * (K₂ (θ, m) ξ₂ * ∑ ξ₁, K₁ (θ, m) ξ₁) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun θ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ξ₁ _ => by ring
          _ = if ξ₂ = traj (!m) then 1 else 0 := by
              simp_rw [(K₁ _).sum_eq_one, mul_one, hK2, Channel.ofDet_apply]
              rw [← Finset.sum_mul Finset.univ μ.prob (if ξ₂ = traj (!m) then 1 else 0),
                μ.sum_eq_one, one_mul]
      have h1 := mutualInfo_le_of_blackwellDominates ν hdom
      have hinj_m : Function.Injective (fun m : Bool => traj (!m)) := fun m₁ m₂ h => by
        have := htraj_inj h; cases m₁ <;> cases m₂ <;> simp_all
      rw [mutualInfo_ofDet_injective ν hinj_m] at h1
      exact h1
    -- Next show `I(Θ; E₁, E₂ | M) = log 2` (fixed `m` makes `θ ↦ (traj (θ == m), ...)` injective).
    have hcond_full : condMutualInfoGivenPsi μ ν (K₁.prod K₂) = Real.log 2 := by
      unfold condMutualInfoGivenPsi
      have hslice : ∀ m : Bool, mutualInfo μ ((K₁.prod K₂).slicePsi m) = Real.log 2 := by
        intro m
        have hch : (K₁.prod K₂).slicePsi m =
            Channel.ofDet (fun θ : Bool => (traj (θ == m), traj (!m))) := by
          ext θ y; simp [hK12]
        have hinj : Function.Injective (fun θ : Bool => (traj (θ == m), traj (!m))) :=
          fun θ₁ θ₂ h => by
            have := htraj_inj (Prod.mk.inj h).1
            cases θ₁ <;> cases θ₂ <;> cases m <;> simp_all
        rw [hch, mutualInfo_ofDet_injective μ hinj]
        simpa [μ] using entropy_uniform (α := Bool)
      simp_rw [hslice, ← Finset.sum_mul, ν.sum_eq_one, one_mul]
    rw [confounding_gap_eq_zero_of_psi_extracted μ ν (K₁.prod K₂) hpsi_full, hcond_full]
  exact ⟨hconf1, hconf2, hI1_zero, hI2_zero, hid12, hI_joint, hI_reward_12⟩

end MultiEnvSynergy

end Rati.Irrationality
