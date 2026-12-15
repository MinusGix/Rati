/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Biases
import Rati.Irrationality.Quantilization
import Rati.Learning.Information

/-!
# Core Reward-Inference Theorems: Chan–Critch–Dragan (2021) & Quantilizer Separation

Connects `Rati.Irrationality` (`MDP`, `BellmanSpec`, `Biases`, `Quantilization`) with
`Rati.Learning` (`Channel`, `Information`) to prove the flagship theorems of Chan–Critch–Dragan
(2021) together with our new scale-invariant quantilizer separation theorem:

## Main results

1. **Deterministic Capacity Upper Bound (`detPlanner_mutualInfo_le`)**:
   Every deterministic planner satisfies `I(Θ; d(Θ)) ≤ min(log |Θ|, |S| * log |A|)`.
2. **Chan–Critch–Dragan Propositions 1 & 3 (`det_irrational_full_info_rational_zero`)**:
   For arbitrary nonempty finite `S, A` and any embedding `e : Θ ↪ (S → A)`, there is an URMDP
   where the rational fixed-point planner has `I = 0` (at both policy and all finite-`T` trajectory
   levels) while the deterministic irrational planner `e` achieves `I = log |Θ|` (hitting
   `|S| * log |A|` when `|Θ| = |A|^|S|`).
3. **Chan–Critch–Dragan Propositions 2 & 4 (`boltz_injective_rational_zero`)**:
   One-state two-action URMDP with arbitrarily large `|Θ| = n + 1` where the rational fixed-point
   planner has `I = 0`, whereas for every `β > 0` the Boltzmann planner is injective (policy-level
   `I = log (n + 1)`), contrasted with the finite-sample 1-step trajectory cap
   `boltz_one_step_trajectory_le_log_two` (`I(Θ; Ξ_1) ≤ log 2`).
4. **Chan–Critch–Dragan Proposition 5 (`dynamics_transfer_separates_boltz_and_rational`)**:
   2-state 2-action URMDP with transfer transition family `{trans_i}_{i : Fin (n + 1)}` where
   rational gives zero info, Boltzmann is injective, and acting optimally across all transfer
   dynamics requires full identification of `θ`.
5. **Section V Misspecification Worse Than Sticking to the Prior
   (`myopic_vs_boltz_worse_than_prior`)**:
   Concrete 2-state URMDP (minimal formalization of Fig. 6b) where a myopic `h = 0` demonstrator
   modeled as discounted Boltzmann (`β = 1`) yields `expectedLogLoss > entropy prior`.
6. **New Quantilizer Separation Theorem (`quantilizer_beats_rational_scale_invariant`)**:
   1-state 3-action URMDP with arbitrary per-`θ` positive reward scales `scale θ > 0` where
   rational has `I = 0`, whereas the contractive `ℚ`-exact top-2 quantilizer (`q = 2/3`) is
   policy-identifiable and achieves exact 1-step trajectory information `(1 / 2) * log 2 > 0`,
   completely invariant to unknown reward scaling.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1 Deterministic Planner Capacity & Propositions 1 / 3 -/

section Prop1And3

/-- Capacity upper bound for any deterministic planner `d : Θ → (S → A)`:
`I(Θ; d(Θ)) ≤ min(log |Θ|, |S| * log |A|)`. -/
theorem detPlanner_mutualInfo_le {S A Θ : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Nonempty S] [Nonempty A] [Nonempty Θ]
    [DecidableEq S] [DecidableEq A]
    (prior : ProbDist Θ ℝ) (d : DetPlanner S A Θ) :
    mutualInfo prior (URMDP.detPolicyChannel (R := ℝ) d) ≤
      min (Real.log (Fintype.card Θ)) (Fintype.card S * Real.log (Fintype.card A)) := by
  have h := mutualInfo_le_min_log_card prior (URMDP.detPolicyChannel (R := ℝ) d)
  have hcard : Real.log (Fintype.card (DetPolicy S A)) =
      Fintype.card S * Real.log (Fintype.card A) := by
    rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]
  rwa [hcard] at h

/-- **Chan–Critch–Dragan Propositions 1 & 3**:
For any nonempty finite `S, A` and any nonempty finite `Θ` embedding into `S → A`, there exists an
URMDP with uniform prior on `Θ` such that:
1. The rational fixed-point planner is constant (`dirac a₀`), giving `0` mutual information at both
   policy and every finite-`T` trajectory level.
2. The deterministic irrational planner `e` achieves full mutual information `log |Θ|`. -/
theorem det_irrational_full_info_rational_zero {S A Θ : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [Nonempty S] [Nonempty A] [Nonempty Θ]
    [DecidableEq S] [DecidableEq A]
    (e : Θ ↪ DetPolicy S A) :
    ∃ (U : URMDP S A Θ ℝ) (d_rat_det : DetPlanner S A Θ),
      (∀ θ, (BellmanSpec.rational (S := S) (A := A) U.gamma).fixedPointPolicy
          (BellmanSpec.rational_isLipschitz U.gamma_nonneg) U.gamma_lt_one (U.toMDP θ) =
        MDP.detToPolicy (d_rat_det θ)) ∧
      mutualInfo U.prior (URMDP.detPolicyChannel (R := ℝ) d_rat_det) = 0 ∧
      (∀ T init, mutualInfo U.prior
        (U.trajectoryChannel (fun θ => MDP.detToPolicy (d_rat_det θ)) T init) = 0) ∧
      mutualInfo U.prior (URMDP.detPolicyChannel (R := ℝ) (fun θ => e θ)) =
        Real.log (Fintype.card Θ) := by
  let s₀ : S := Classical.arbitrary S
  let a₀ : A := Classical.arbitrary A
  let rank : Θ → ℝ := fun θ => ((Fintype.equivFin Θ θ).val + 1 : ℝ)
  have hrank_pos : ∀ θ, 0 < rank θ := fun θ => by
    dsimp only [rank]; positivity
  let U : URMDP S A Θ ℝ :=
    { trans := fun _ _ => ProbDist.dirac s₀
      reward := fun θ _ a _ => if a = a₀ then rank θ else 0
      gamma := 1 / 2
      gamma_nonneg := by norm_num
      gamma_lt_one := by norm_num
      prior := ProbDist.uniform }
  let d_rat_det : DetPlanner S A Θ := fun _ _ => a₀
  refine ⟨U, d_rat_det, ?_, ?_, ?_, ?_⟩
  · intro θ
    let spec := BellmanSpec.rational (S := S) (A := A) U.gamma
    let hl := BellmanSpec.rational_isLipschitz (S := S) (A := A) U.gamma_nonneg
    let Vc : S → ℝ := fun _ => 2 * rank θ
    have hq : ∀ s a, spec.qVal (U.toMDP θ) Vc s a =
        (if a = a₀ then rank θ else 0) + rank θ := by
      intro s a
      simp only [spec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, Vc,
        ProbDist.expect_dirac, id_eq]
      ring
    have hmax : ∀ s, finMax (spec.qVal (U.toMDP θ) Vc s) = 2 * rank θ := by
      intro s
      apply le_antisymm
      · refine finMax_le_iff.mpr fun a => ?_
        rw [hq s a]
        split_ifs <;> linarith [hrank_pos θ]
      · have hle := le_finMax (spec.qVal (U.toMDP θ) Vc s) a₀
        rw [hq s a₀] at hle
        simp only [↓reduceIte] at hle
        linarith
    have hfix : spec.bellmanOp (U.toMDP θ) Vc = Vc := by
      funext s
      exact hmax s
    have hVeq : spec.fixedPointVal hl U.gamma_lt_one (U.toMDP θ) = Vc :=
      (spec.fixedPointVal_unique hl U.gamma_lt_one (U.toMDP θ) hfix).symm
    funext s
    change spec.policyHead
      (spec.qVal (U.toMDP θ) (spec.fixedPointVal hl U.gamma_lt_one (U.toMDP θ)) s) =
      ProbDist.dirac a₀
    rw [hVeq]
    refine BellmanSpec.argmaxPolicy_unique _ a₀ fun a hne => ?_
    rw [hq s a, hq s a₀]
    simp only [hne, ↓reduceIte]
    linarith [hrank_pos θ]
  · exact mutualInfo_const_eq_zero U.prior (ProbDist.dirac (fun _ : S => a₀))
  · intro T init
    have hle := mutualInfo_le_of_blackwellDominates U.prior
      (U.detPolicyChannel_blackwellDominates_trajectory d_rat_det T init)
    have h0 : mutualInfo U.prior (URMDP.detPolicyChannel (R := ℝ) d_rat_det) = 0 :=
      mutualInfo_const_eq_zero U.prior (ProbDist.dirac (fun _ : S => a₀))
    have hnn := mutualInfo_nonneg U.prior
      (U.trajectoryChannel (fun θ => MDP.detToPolicy (d_rat_det θ)) T init)
    linarith
  · rw [URMDP.detPolicyChannel, mutualInfo_ofDet_injective U.prior e.injective, entropy_uniform]

end Prop1And3

/-! ### §2 Propositions 2 & 4 (Boltzmann vs. Rational) & Finite-Sample Contrast -/

section Prop2And4

/-- One-state (`Unit`), two-action (`Bool`) URMDP from Chan–Critch–Dragan Propositions 2 & 4
with `|Θ| = n + 1`: action `true` gives reward `θ.val + 1`, action `false` gives `0`. -/
noncomputable def oneStateURMDP (n : ℕ) : URMDP Unit Bool (Fin (n + 1)) ℝ where
  trans _ _ := ProbDist.dirac ()
  reward θ _ a _ := if a then (θ.val + 1 : ℝ) else 0
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  prior := ProbDist.uniform

/-- In `oneStateURMDP n`, for ANY value function `V : Unit → ℝ` and any `β : ℝ`,
the Boltzmann policy at `V` depends ONLY on immediate rewards (independent of `V`!). -/
lemma oneState_boltz_eq (n : ℕ) (β : ℝ) (θ : Fin (n + 1)) (V : Unit → ℝ) :
    (withNaiveBoltzmann (S := Unit) (A := Bool) β
        (BellmanSpec.rational (oneStateURMDP n).gamma)).extractPolicy
      ((oneStateURMDP n).toMDP θ) V () =
    boltzPolicy β (fun a : Bool => if a then (θ.val + 1 : ℝ) else 0) := by
  have hq :
      (withNaiveBoltzmann (S := Unit) (A := Bool) β
          (BellmanSpec.rational (oneStateURMDP n).gamma)).qVal
        ((oneStateURMDP n).toMDP θ) V () =
      fun a : Bool => (if a then (θ.val + 1 : ℝ) else 0) + (1 / 2) * V () := by
    funext a
    simp [withNaiveBoltzmann, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
      BellmanSpec.rational, URMDP.toMDP, oneStateURMDP]
  change boltzPolicy β
    ((withNaiveBoltzmann (S := Unit) (A := Bool) β
        (BellmanSpec.rational (oneStateURMDP n).gamma)).qVal
      ((oneStateURMDP n).toMDP θ) V ()) = _
  rw [hq]
  exact boltzPolicy_shift β (fun a : Bool => if a then (θ.val + 1 : ℝ) else 0) ((1 / 2) * V ())

/-- **Chan–Critch–Dragan Propositions 2 & 4**:
On `oneStateURMDP n` (arbitrarily large `|Θ| = n + 1`):
1. The rational fixed-point planner is constant (`dirac true`) and gives `0` mutual information.
2. For every `β > 0`, the Boltzmann fixed-point planner is **strictly injective** in `θ` (so the
   exact policy carries full `log (n + 1)` nats of information). -/
theorem boltz_injective_rational_zero (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    let U := oneStateURMDP n
    let ratSpec := BellmanSpec.rational (S := Unit) (A := Bool) U.gamma
    let boltzSpec := withNaiveBoltzmann (S := Unit) (A := Bool) β ratSpec
    let hrat := BellmanSpec.rational_isLipschitz (S := Unit) (A := Bool) U.gamma_nonneg
    let hboltz := BellmanSpec.withExecutionPolicy_isLipschitz (S := Unit) (A := Bool)
      (boltzPolicy β) hrat
    let d_rat := ratSpec.fixedPointPlanner hrat U.gamma_lt_one U
    let d_boltz := boltzSpec.fixedPointPlanner hboltz U.gamma_lt_one U
    (∀ θ, d_rat θ = fun _ => ProbDist.dirac true) ∧
    (∀ T init, mutualInfo U.prior (U.trajectoryChannel d_rat T init) = 0) ∧
    Function.Injective d_boltz := by
  intro U ratSpec boltzSpec hrat hboltz d_rat d_boltz
  have hrat_const : ∀ θ, d_rat θ = fun _ => ProbDist.dirac true := by
    intro θ
    let Vc : Unit → ℝ := fun _ => 2 * (θ.val + 1 : ℝ)
    have hq : ∀ a : Bool, ratSpec.qVal (U.toMDP θ) Vc () a =
        (if a then (θ.val + 1 : ℝ) else 0) + (θ.val + 1 : ℝ) := by
      intro a
      simp only [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, oneStateURMDP,
        Vc, ProbDist.expect_dirac, id_eq]
      ring
    have hfix : ratSpec.bellmanOp (U.toMDP θ) Vc = Vc := by
      funext s
      cases s
      change finMax (ratSpec.qVal (U.toMDP θ) Vc ()) = 2 * (θ.val + 1 : ℝ)
      apply le_antisymm
      · refine finMax_le_iff.mpr fun a => ?_
        rw [hq a]
        cases a <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          linarith [Nat.cast_nonneg (α := ℝ) θ.val]
      · have hle := le_finMax (ratSpec.qVal (U.toMDP θ) Vc ()) true
        rw [hq true] at hle
        simp only [↓reduceIte] at hle
        linarith
    have hVeq : ratSpec.fixedPointVal hrat U.gamma_lt_one (U.toMDP θ) = Vc :=
      (ratSpec.fixedPointVal_unique hrat U.gamma_lt_one (U.toMDP θ) hfix).symm
    funext s
    cases s
    change BellmanSpec.argmaxPolicy
      (ratSpec.qVal (U.toMDP θ) (ratSpec.fixedPointVal hrat U.gamma_lt_one (U.toMDP θ)) ()) =
      ProbDist.dirac true
    rw [hVeq]
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · rw [hq false, hq true]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      linarith [Nat.cast_nonneg (α := ℝ) θ.val]
    · exact absurd rfl ha
  refine ⟨hrat_const, ?_, ?_⟩
  · intro T init
    have hchan : U.trajectoryChannel d_rat T init =
        ⟨fun _ => (U.toMDP ⟨0, Nat.succ_pos n⟩).rolloutDist
          (fun _ => ProbDist.dirac true) T init⟩ := by
      ext θ ξ
      simp only [URMDP.trajectoryChannel, hrat_const]
      exact congrFun (congrArg ProbDist.prob
        (URMDP.rolloutDist_trans_congr (U.toMDP θ) (U.toMDP ⟨0, Nat.succ_pos n⟩) rfl _ T init)) ξ
    rw [hchan]
    exact mutualInfo_const_eq_zero U.prior _
  · intro θ₁ θ₂ hEq
    have h1 := oneState_boltz_eq n β θ₁ (boltzSpec.fixedPointVal hboltz U.gamma_lt_one (U.toMDP θ₁))
    have h2 := oneState_boltz_eq n β θ₂ (boltzSpec.fixedPointVal hboltz U.gamma_lt_one (U.toMDP θ₂))
    have hpt :
        boltzPolicy β (fun a : Bool => if a then (θ₁.val + 1 : ℝ) else 0) true =
        boltzPolicy β (fun a : Bool => if a then (θ₂.val + 1 : ℝ) else 0) true := by
      rw [← h1, ← h2]
      exact congrArg (fun π => π () true) hEq
    simp only [boltzPolicy_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, mul_zero,
      Real.exp_zero] at hpt
    set x₁ := Real.exp (β * (θ₁.val + 1 : ℝ))
    set x₂ := Real.exp (β * (θ₂.val + 1 : ℝ))
    have hx1 : 0 < x₁ + 1 := by positivity
    have hx2 : 0 < x₂ + 1 := by positivity
    have hcross : x₁ * (x₂ + 1) = x₂ * (x₁ + 1) := by
      have := (div_eq_div_iff (ne_of_gt hx1) (ne_of_gt hx2)).mp hpt
      linarith
    have hx_eq : x₁ = x₂ := by linarith
    have harg : β * (θ₁.val + 1 : ℝ) = β * (θ₂.val + 1 : ℝ) := Real.exp_injective hx_eq
    have hval : (θ₁.val : ℝ) = (θ₂.val : ℝ) := by
      have := mul_left_cancel₀ (ne_of_gt hβ) harg
      linarith
    exact Fin.ext (Nat.cast_injective hval)

/-- **Finite-Sample Contrast**: Even though `d_boltz` is injective on `oneStateURMDP n`
(policy-level information `= log (n + 1)`), a single 1-step trajectory observation carries
at most `log 2` nats regardless of `n`! -/
theorem boltz_one_step_trajectory_le_log_two (n : ℕ) (β : ℝ) (init : ProbDist Unit ℝ) :
    let U := oneStateURMDP n
    let ratSpec := BellmanSpec.rational (S := Unit) (A := Bool) U.gamma
    let boltzSpec := withNaiveBoltzmann (S := Unit) (A := Bool) β ratSpec
    let hboltz := BellmanSpec.withExecutionPolicy_isLipschitz (S := Unit) (A := Bool)
      (boltzPolicy β) (BellmanSpec.rational_isLipschitz U.gamma_nonneg)
    let d_boltz := boltzSpec.fixedPointPlanner hboltz U.gamma_lt_one U
    mutualInfo U.prior (U.trajectoryChannel d_boltz 1 init) ≤ Real.log 2 := by
  intro U ratSpec boltzSpec hboltz d_boltz
  have hle := mutualInfo_le_min_log_card U.prior (U.trajectoryChannel d_boltz 1 init)
  have hcard : Fintype.card (Fin 1 → Unit × Bool) = 2 := by decide
  rw [hcard] at hle
  exact le_trans hle (min_le_right _ _)

end Prop2And4

/-! ### §3 Proposition 5: Dynamics Transfer Requires Parameter Identification -/

section Prop5

/-- 2-state (`Bool`), 2-action (`Bool`) URMDP from Chan–Critch–Dragan Proposition 5:
`s = true` is `s₁`, `s = false` is `s₂`; `a = true` is `a₁`, `a = false` is `a₂`. -/
noncomputable def transferURMDP (n : ℕ) : URMDP Bool Bool (Fin (n + 1)) ℝ where
  trans _ a := ProbDist.dirac a
  reward θ _ a s' := if s' then (θ.val + 1 : ℝ) else if a then 0 else -1
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  prior := ProbDist.uniform

/-- New transition dynamics `P^{(i)}` from Proposition 5: `a₁ = true` moves deterministically to
`s₂ = false` (reward `0`), while `a₂ = false` moves to `s₁ = true` with probability
`2 / (2*(i+1) + 1)` and `s₂ = false` with `(2*(i+1) - 1) / (2*(i+1) + 1)`. -/
noncomputable def transferTrans {n : ℕ} (i : Fin (n + 1)) : Bool → Bool → ProbDist Bool ℝ :=
  fun _ a =>
    if a then ProbDist.dirac false
    else
      { prob := fun s' =>
          if s' then 2 / (2 * (i.val + 1 : ℝ) + 1)
          else (2 * (i.val + 1 : ℝ) - 1) / (2 * (i.val + 1 : ℝ) + 1)
        nonneg := fun s' => by
          cases s'
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 : (0 : ℝ) ≤ 2 * (i.val + 1 : ℝ) - 1 := by
              have : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
              linarith
            have h2 : (0 : ℝ) < 2 * (i.val + 1 : ℝ) + 1 := by positivity
            exact div_nonneg h1 (le_of_lt h2)
          · simp only [↓reduceIte]
            positivity
        sum_eq_one := by
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          have hden : 2 * (i.val + 1 : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hden]
          ring }

/-- **Chan–Critch–Dragan Proposition 5**:
On `transferURMDP n` with transfer family `{transferTrans i}`:
1. Under the original dynamics, the rational fixed-point planner is constant (`dirac true`),
   yielding zero mutual information.
2. Under the original dynamics, the Boltzmann planner (`β > 0`) is strictly injective in `θ`.
3. Under each transfer transition `transferTrans i`, expected immediate reward strictly favors
   `a₂ = false` iff `i ≤ θ` and strictly favors `a₁ = true` iff `θ < i` — so the map
   `θ ↦ (fun i => expectedReward under transferTrans i favors a₂)` is **injective** (all `log |Θ|`
   nats are required to act optimally across the transfer family). -/
theorem dynamics_transfer_separates_boltz_and_rational (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    let U := transferURMDP n
    let ratSpec := BellmanSpec.rational (S := Bool) (A := Bool) U.gamma
    let boltzSpec := withNaiveBoltzmann (S := Bool) (A := Bool) β ratSpec
    let hrat := BellmanSpec.rational_isLipschitz (S := Bool) (A := Bool) U.gamma_nonneg
    let hboltz := BellmanSpec.withExecutionPolicy_isLipschitz (S := Bool) (A := Bool)
      (boltzPolicy β) hrat
    let d_rat := ratSpec.fixedPointPlanner hrat U.gamma_lt_one U
    let d_boltz := boltzSpec.fixedPointPlanner hboltz U.gamma_lt_one U
    (∀ θ, d_rat θ = fun _ => ProbDist.dirac true) ∧
    Function.Injective d_boltz ∧
    (∀ (θ i : Fin (n + 1)) (s : Bool),
      let M_i := (U.toMDP θ).withTrans (transferTrans i)
      (i.val ≤ θ.val → M_i.expectedReward s true < M_i.expectedReward s false) ∧
      (θ.val < i.val → M_i.expectedReward s false < M_i.expectedReward s true)) ∧
    Function.Injective (fun θ : Fin (n + 1) => fun i : Fin (n + 1) =>
      ((U.toMDP θ).withTrans (transferTrans i)).expectedReward true true <
      ((U.toMDP θ).withTrans (transferTrans i)).expectedReward true false) := by
  intro U ratSpec boltzSpec hrat hboltz d_rat d_boltz
  -- First compute the exact rational fixed-point value function `V*(s) = 2 * (θ.val + 1)`.
  have hV_const : ∀ θ,
      ratSpec.fixedPointVal hrat U.gamma_lt_one (U.toMDP θ) =
        fun _ : Bool => 2 * (θ.val + 1 : ℝ) := by
    intro θ
    let Vc : Bool → ℝ := fun _ => 2 * (θ.val + 1 : ℝ)
    have hq : ∀ s a : Bool, ratSpec.qVal (U.toMDP θ) Vc s a =
        (if a then (θ.val + 1 : ℝ) else -1) + (θ.val + 1 : ℝ) := by
      intro s a
      cases a <;>
        (simp only [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, transferURMDP,
          Vc, ProbDist.expect_dirac, id_eq, ↓reduceIte, Bool.false_eq_true]; ring)
    have hfix : ratSpec.bellmanOp (U.toMDP θ) Vc = Vc := by
      funext s
      change finMax (ratSpec.qVal (U.toMDP θ) Vc s) = 2 * (θ.val + 1 : ℝ)
      apply le_antisymm
      · refine finMax_le_iff.mpr fun a => ?_
        rw [hq s a]
        cases a <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          linarith [Nat.cast_nonneg (α := ℝ) θ.val]
      · have hle := le_finMax (ratSpec.qVal (U.toMDP θ) Vc s) true
        rw [hq s true] at hle
        simp only [↓reduceIte] at hle
        linarith
    exact (ratSpec.fixedPointVal_unique hrat U.gamma_lt_one (U.toMDP θ) hfix).symm
  have hV_boltz : ∀ θ,
      boltzSpec.fixedPointVal hboltz U.gamma_lt_one (U.toMDP θ) =
        fun _ : Bool => 2 * (θ.val + 1 : ℝ) := by
    intro θ
    have hsame : boltzSpec.bellmanOp (U.toMDP θ) = ratSpec.bellmanOp (U.toMDP θ) := rfl
    have hfix : boltzSpec.bellmanOp (U.toMDP θ) (fun _ => 2 * (θ.val + 1 : ℝ)) =
        fun _ => 2 * (θ.val + 1 : ℝ) := by
      rw [hsame, ← hV_const θ]
      exact ratSpec.bellmanOp_fixedPointVal hrat U.gamma_lt_one (U.toMDP θ)
    exact (boltzSpec.fixedPointVal_unique hboltz U.gamma_lt_one (U.toMDP θ) hfix).symm
  have htransfer : ∀ (θ i : Fin (n + 1)) (s : Bool),
      let M_i := (U.toMDP θ).withTrans (transferTrans i)
      (i.val ≤ θ.val → M_i.expectedReward s true < M_i.expectedReward s false) ∧
      (θ.val < i.val → M_i.expectedReward s false < M_i.expectedReward s true) := by
    intro θ i s M_i
    have h1 : M_i.expectedReward s true = 0 := by
      simp [M_i, MDP.expectedReward, MDP.withTrans, URMDP.toMDP, U, transferURMDP, transferTrans]
    have h2 : M_i.expectedReward s false =
        (2 * (θ.val + 1 : ℝ) - (2 * (i.val + 1 : ℝ) - 1)) / (2 * (i.val + 1 : ℝ) + 1) := by
      simp only [M_i, MDP.expectedReward, MDP.withTrans, URMDP.toMDP, U, transferURMDP,
        transferTrans, ProbDist.expect, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      have hden : 2 * (i.val + 1 : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden]
      ring
    have hden_pos : (0 : ℝ) < 2 * (i.val + 1 : ℝ) + 1 := by positivity
    rw [h1, h2]
    constructor
    · intro hle
      have hcast : (i.val : ℝ) ≤ (θ.val : ℝ) := Nat.cast_le.mpr hle
      exact div_pos (by linarith) hden_pos
    · intro hlt
      have hcast : (θ.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
      exact div_neg_of_neg_of_pos (by linarith) hden_pos
  refine ⟨?_, ?_, htransfer, ?_⟩
  · intro θ
    funext s
    change BellmanSpec.argmaxPolicy
      (ratSpec.qVal (U.toMDP θ) (ratSpec.fixedPointVal hrat U.gamma_lt_one (U.toMDP θ)) s) =
      ProbDist.dirac true
    rw [hV_const θ]
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · simp only [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, transferURMDP,
        ProbDist.expect_dirac, id_eq, Bool.false_eq_true, ↓reduceIte]
      linarith [Nat.cast_nonneg (α := ℝ) θ.val]
    · exact absurd rfl ha
  · intro θ₁ θ₂ hEq
    have hpol : ∀ θ, d_boltz θ true =
        boltzPolicy β (fun a : Bool => if a then (θ.val + 1 : ℝ) else -1) := by
      intro θ
      change boltzPolicy β
        (boltzSpec.qVal (U.toMDP θ)
          (boltzSpec.fixedPointVal hboltz U.gamma_lt_one (U.toMDP θ)) true) = _
      rw [hV_boltz θ]
      have hq :
          boltzSpec.qVal (U.toMDP θ) (fun _ => 2 * (θ.val + 1 : ℝ)) true =
          fun a : Bool => (if a then (θ.val + 1 : ℝ) else -1) + (θ.val + 1 : ℝ) := by
        funext a
        cases a <;>
          (simp only [boltzSpec, withNaiveBoltzmann, BellmanSpec.withExecutionPolicy,
            BellmanSpec.qVal, ratSpec, BellmanSpec.rational, URMDP.toMDP, U, transferURMDP,
            ProbDist.expect_dirac, id_eq, ↓reduceIte, Bool.false_eq_true]; ring)
      rw [hq]
      exact boltzPolicy_shift β (fun a : Bool => if a then (θ.val + 1 : ℝ) else -1) (θ.val + 1 : ℝ)
    have hpt :
        boltzPolicy β (fun a : Bool => if a then (θ₁.val + 1 : ℝ) else -1) true =
        boltzPolicy β (fun a : Bool => if a then (θ₂.val + 1 : ℝ) else -1) true := by
      rw [← hpol θ₁, ← hpol θ₂]
      exact congrArg (fun π => π true true) hEq
    simp only [boltzPolicy_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hpt
    set x₁ := Real.exp (β * (θ₁.val + 1 : ℝ))
    set x₂ := Real.exp (β * (θ₂.val + 1 : ℝ))
    set c := Real.exp (β * (-1 : ℝ))
    have hc : 0 < c := Real.exp_pos _
    have hx1 : 0 < x₁ + c := by positivity
    have hx2 : 0 < x₂ + c := by positivity
    have hcross : x₁ * (x₂ + c) = x₂ * (x₁ + c) := by
      have := (div_eq_div_iff (ne_of_gt hx1) (ne_of_gt hx2)).mp hpt
      linarith
    have hx_eq : x₁ = x₂ := by nlinarith
    have harg : β * (θ₁.val + 1 : ℝ) = β * (θ₂.val + 1 : ℝ) := Real.exp_injective hx_eq
    have hval : (θ₁.val : ℝ) = (θ₂.val : ℝ) := by
      have := mul_left_cancel₀ (ne_of_gt hβ) harg
      linarith
    exact Fin.ext (Nat.cast_injective hval)
  · intro θ₁ θ₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have h1 := (htransfer θ₁ θ₂ true).2 hlt
      have h2 := (htransfer θ₂ θ₂ true).1 le_rfl
      have hiff := congrFun hEq θ₂
      dsimp only at hiff
      have : ((U.toMDP θ₁).withTrans (transferTrans θ₂)).expectedReward true true <
          ((U.toMDP θ₁).withTrans (transferTrans θ₂)).expectedReward true false := hiff.mpr h2
      linarith
    · have h1 := (htransfer θ₂ θ₁ true).2 hgt
      have h2 := (htransfer θ₁ θ₁ true).1 le_rfl
      have hiff := congrFun hEq θ₁
      dsimp only at hiff
      have : ((U.toMDP θ₂).withTrans (transferTrans θ₁)).expectedReward true true <
          ((U.toMDP θ₂).withTrans (transferTrans θ₁)).expectedReward true false := hiff.mp h2
      linarith

end Prop5

/-! ### §4 Section V: Misspecified Boltzmann Inference Strictly Worse Than Prior -/

section MisspecificationWorseThanPrior

/-- Minimal 2-state (`Bool`) URMDP formalizing Chan et al. Section V / Fig. 6b:
from start state `false`, action `false` stays at `false` and action `true` moves to `true`.
Under `θ = false`, immediate `true` gives `1` and future treasure at `true` is `0`.
Under `θ = true`, immediate `false` gives `1`, immediate `true` gives `0`, and future treasure
at `true` gives `10` per step. -/
noncomputable def myopicTrapURMDP : URMDP Bool Bool Bool ℝ where
  trans s a := if s then ProbDist.dirac true else ProbDist.dirac a
  reward θ s a _ :=
    if s then (if θ then 10 else 0)
    else if θ then (if a then 0 else 1)
    else (if a then 1 else 0)
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  prior := ProbDist.uniform

/-- **Section V Worse-Than-Prior Theorem**:
On `myopicTrapURMDP`, a myopic (`h = 0`) human demonstrator observed for `T = 1` step from `false`
is completely informative (`I = log 2`), yet a Bayesian learner who misspecifies them as discounted
Boltzmann (`β = 1`, `γ = 1/2`) suffers expected log-loss strictly greater than the prior entropy
`H(Θ) = log 2` — i.e., **worse than ignoring the data and sticking to the prior**. -/
theorem myopic_vs_boltz_worse_than_prior :
    let U := myopicTrapURMDP
    let ratSpec := BellmanSpec.rational (S := Bool) (A := Bool) U.gamma
    let boltzSpec := withNaiveBoltzmann (S := Bool) (A := Bool) 1 ratSpec
    let hboltz := BellmanSpec.withExecutionPolicy_isLipschitz (S := Bool) (A := Bool)
      (boltzPolicy 1) (BellmanSpec.rational_isLipschitz U.gamma_nonneg)
    let d_myopic := ratSpec.horizonPlanner U (fun _ => 0) 0
    let d_boltz := boltzSpec.fixedPointPlanner hboltz U.gamma_lt_one U
    let K_true := U.trajectoryChannel d_myopic 1 (ProbDist.dirac false)
    let K_assumed := U.trajectoryChannel d_boltz 1 (ProbDist.dirac false)
    ∃ hcov : ModelCovers U.prior K_true K_assumed,
      entropy U.prior < expectedLogLoss U.prior K_true K_assumed hcov := by
  intro U ratSpec boltzSpec hboltz d_myopic d_boltz K_true K_assumed
  -- 1. Compute the myopic `h = 0` policies at `s = false`: `θ=false ↦ true`, `θ=true ↦ false`.
  have hmyopic_f : d_myopic false false = ProbDist.dirac true := by
    change BellmanSpec.argmaxPolicy (ratSpec.qVal (U.toMDP false) (fun _ => 0) false) =
      ProbDist.dirac true
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, myopicTrapURMDP]
    · exact absurd rfl ha
  have hmyopic_t : d_myopic true false = ProbDist.dirac false := by
    change BellmanSpec.argmaxPolicy (ratSpec.qVal (U.toMDP true) (fun _ => 0) false) =
      ProbDist.dirac false
    refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
    cases a
    · exact absurd rfl ha
    · simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, myopicTrapURMDP]
  -- 2. Compute exact fixed points `V*` for `boltzSpec` (whose `bellmanOp = ratSpec.bellmanOp`).
  have hVf : boltzSpec.fixedPointVal hboltz U.gamma_lt_one (U.toMDP false) =
      fun s : Bool => if s then 0 else 1 := by
    let Vf : Bool → ℝ := fun s => if s then 0 else 1
    have hqf_ft : boltzSpec.qVal (U.toMDP false) Vf false true = 1 := by
      simp [boltzSpec, withNaiveBoltzmann, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
        ratSpec, BellmanSpec.rational, URMDP.toMDP, U, myopicTrapURMDP, Vf]
    have hqf_ff : boltzSpec.qVal (U.toMDP false) Vf false false = 1 / 2 := by
      simp [boltzSpec, withNaiveBoltzmann, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
        ratSpec, BellmanSpec.rational, URMDP.toMDP, U, myopicTrapURMDP, Vf]
    have hqf_t : ∀ a : Bool, boltzSpec.qVal (U.toMDP false) Vf true a = 0 := fun a => by
      simp [boltzSpec, withNaiveBoltzmann, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
        ratSpec, BellmanSpec.rational, URMDP.toMDP, U, myopicTrapURMDP, Vf]
    have hfix : boltzSpec.bellmanOp (U.toMDP false) Vf = Vf := by
      funext s
      cases s
      · change finMax (boltzSpec.qVal (U.toMDP false) Vf false) = 1
        apply le_antisymm
        · refine finMax_le_iff.mpr fun a => ?_
          cases a
          · rw [hqf_ff]; norm_num
          · rw [hqf_ft]
        · have hle := le_finMax (boltzSpec.qVal (U.toMDP false) Vf false) true
          linarith [hqf_ft]
      · change finMax (boltzSpec.qVal (U.toMDP false) Vf true) = 0
        apply le_antisymm
        · refine finMax_le_iff.mpr fun a => by rw [hqf_t a]
        · have hle := le_finMax (boltzSpec.qVal (U.toMDP false) Vf true) true
          linarith [hqf_t true]
    exact (boltzSpec.fixedPointVal_unique hboltz U.gamma_lt_one (U.toMDP false) hfix).symm
  have hVt : boltzSpec.fixedPointVal hboltz U.gamma_lt_one (U.toMDP true) =
      fun s : Bool => if s then 20 else 10 := by
    let Vt : Bool → ℝ := fun s => if s then 20 else 10
    have hqt_ft : boltzSpec.qVal (U.toMDP true) Vt false true = 10 := by
      simp [boltzSpec, withNaiveBoltzmann, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
        ratSpec, BellmanSpec.rational, URMDP.toMDP, U, myopicTrapURMDP, Vt]; norm_num
    have hqt_ff : boltzSpec.qVal (U.toMDP true) Vt false false = 6 := by
      simp [boltzSpec, withNaiveBoltzmann, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
        ratSpec, BellmanSpec.rational, URMDP.toMDP, U, myopicTrapURMDP, Vt]; norm_num
    have hqt_t : ∀ a : Bool, boltzSpec.qVal (U.toMDP true) Vt true a = 20 := fun a => by
      simp [boltzSpec, withNaiveBoltzmann, BellmanSpec.withExecutionPolicy, BellmanSpec.qVal,
        ratSpec, BellmanSpec.rational, URMDP.toMDP, U, myopicTrapURMDP, Vt]; norm_num
    have hfix : boltzSpec.bellmanOp (U.toMDP true) Vt = Vt := by
      funext s
      cases s
      · change finMax (boltzSpec.qVal (U.toMDP true) Vt false) = 10
        apply le_antisymm
        · refine finMax_le_iff.mpr fun a => ?_
          cases a
          · rw [hqt_ff]; norm_num
          · rw [hqt_ft]
        · have hle := le_finMax (boltzSpec.qVal (U.toMDP true) Vt false) true
          linarith [hqt_ft]
      · change finMax (boltzSpec.qVal (U.toMDP true) Vt true) = 20
        apply le_antisymm
        · refine finMax_le_iff.mpr fun a => by rw [hqt_t a]
        · have hle := le_finMax (boltzSpec.qVal (U.toMDP true) Vt true) true
          linarith [hqt_t true]
    exact (boltzSpec.fixedPointVal_unique hboltz U.gamma_lt_one (U.toMDP true) hfix).symm
  -- 3. Evaluate `K_true` and `K_assumed` on `ξ_f` (emitted w.p. `1` by `d_myopic true`).
  let ξ_f : Fin 1 → Bool × Bool := MDP.consTraj (false, false) Fin.elim0
  have h1step : ∀ (θ : Bool) (π : Policy Bool Bool ℝ) (s a : Bool),
      ((U.toMDP θ).rolloutDist π 1 (ProbDist.dirac false)) (MDP.consTraj (s, a) Fin.elim0) =
        (if s = false then 1 else 0) * π s a := by
    intro θ π s a
    rw [MDP.rolloutDist_succ_cons]
    simp [MDP.rolloutDist, ProbDist.dirac_apply]
  have hcov : ModelCovers U.prior K_true K_assumed := by
    intro θ ξ h
    have he : ξ = MDP.consTraj ((ξ 0).1, (ξ 0).2) Fin.elim0 := by
      funext i
      fin_cases i
      rfl
    have ht : K_true θ ξ ≠ 0 := right_ne_zero_of_mul h
    rw [he] at ht ⊢
    change (U.toMDP θ).rolloutDist (d_myopic θ) 1 (ProbDist.dirac false) _ ≠ 0 at ht
    change (U.toMDP θ).rolloutDist (d_boltz θ) 1 (ProbDist.dirac false) _ ≠ 0
    rw [h1step] at ht ⊢
    refine mul_ne_zero (left_ne_zero_of_mul ht) ?_
    change boltzPolicy 1 (boltzSpec.qVal (U.toMDP θ)
      (boltzSpec.fixedPointVal hboltz U.gamma_lt_one (U.toMDP θ)) (ξ 0).1) (ξ 0).2 ≠ 0
    rw [boltzPolicy_apply]
    exact (div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _)
      Finset.univ_nonempty)).ne'
  refine ⟨hcov, ?_⟩
  have hKtrue_t_f : K_true true ξ_f = 1 := by
    change ((U.toMDP true).rolloutDist (d_myopic true) 1 (ProbDist.dirac false)) ξ_f = 1
    rw [h1step, hmyopic_t]
    simp
  have hKass_t_f : K_assumed true ξ_f = Real.exp 6 / (Real.exp 10 + Real.exp 6) := by
    change ((U.toMDP true).rolloutDist (d_boltz true) 1 (ProbDist.dirac false)) ξ_f = _
    rw [h1step]
    simp only [↓reduceIte, one_mul]
    change boltzPolicy 1
      (boltzSpec.qVal (U.toMDP true)
        (boltzSpec.fixedPointVal hboltz U.gamma_lt_one (U.toMDP true)) false)
      false = _
    rw [hVt]
    simp only [boltzPolicy_apply, Fintype.sum_bool, boltzSpec, withNaiveBoltzmann,
      BellmanSpec.withExecutionPolicy, BellmanSpec.qVal, ratSpec, BellmanSpec.rational,
      URMDP.toMDP, U, myopicTrapURMDP, ProbDist.expect_dirac, id_eq, Bool.false_eq_true, ↓reduceIte]
    norm_num
  have hKass_f_f : K_assumed false ξ_f = Real.exp (1 / 2) / (Real.exp 1 + Real.exp (1 / 2)) := by
    change ((U.toMDP false).rolloutDist (d_boltz false) 1 (ProbDist.dirac false)) ξ_f = _
    rw [h1step]
    simp only [↓reduceIte, one_mul]
    change boltzPolicy 1
      (boltzSpec.qVal (U.toMDP false)
        (boltzSpec.fixedPointVal hboltz U.gamma_lt_one (U.toMDP false)) false)
      false = _
    rw [hVf]
    simp only [boltzPolicy_apply, Fintype.sum_bool, boltzSpec, withNaiveBoltzmann,
      BellmanSpec.withExecutionPolicy, BellmanSpec.qVal, ratSpec, BellmanSpec.rational,
      URMDP.toMDP, U, myopicTrapURMDP, ProbDist.expect_dirac, id_eq, Bool.false_eq_true, ↓reduceIte]
    norm_num
  -- 4. Bound the single `(θ = true, y = ξ_f)` term in `expectedLogLoss`; all others are ≥ 0.
  have hterm_nonneg : ∀ (θ : Bool) (ξ : Fin 1 → Bool × Bool),
      0 ≤ -((U.prior θ * K_true θ ξ) *
        Real.log ((U.prior θ * K_assumed θ ξ) / K_assumed.marginal U.prior ξ)) := by
    intro θ ξ
    rw [neg_nonneg]
    have hcoeff : 0 ≤ U.prior θ * K_true θ ξ := mul_nonneg (U.prior.nonneg θ) ((K_true θ).nonneg ξ)
    have hratio_le : (U.prior θ * K_assumed θ ξ) / K_assumed.marginal U.prior ξ ≤ 1 := by
      by_cases hm : K_assumed.marginal U.prior ξ = 0
      · rw [hm, div_zero]
        exact zero_le_one
      · have hm_pos : 0 < K_assumed.marginal U.prior ξ :=
          lt_of_le_of_ne ((K_assumed.marginal U.prior).nonneg ξ) (Ne.symm hm)
        rw [div_le_one hm_pos]
        exact Finset.single_le_sum
          (fun θ' _ => mul_nonneg (U.prior.nonneg θ') ((K_assumed θ').nonneg ξ)) (Finset.mem_univ θ)
    have hratio_nn : 0 ≤ (U.prior θ * K_assumed θ ξ) / K_assumed.marginal U.prior ξ :=
      div_nonneg (mul_nonneg (U.prior.nonneg θ) ((K_assumed θ).nonneg ξ))
        ((K_assumed.marginal U.prior).nonneg ξ)
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff (Real.log_nonpos hratio_nn hratio_le)
  have hloss_ge_term :
      -((U.prior true * K_true true ξ_f) *
          Real.log ((U.prior true * K_assumed true ξ_f) / K_assumed.marginal U.prior ξ_f)) ≤
        expectedLogLoss U.prior K_true K_assumed hcov := by
    unfold expectedLogLoss
    rw [← Finset.sum_neg_distrib]
    refine le_trans ?_ (Finset.single_le_sum (fun θ _ => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_nonneg fun ξ _ => hterm_nonneg θ ξ) (Finset.mem_univ true))
    rw [← Finset.sum_neg_distrib]
    exact Finset.single_le_sum (fun ξ _ => hterm_nonneg true ξ) (Finset.mem_univ ξ_f)
  -- 5. Prove the assumed posterior `P_assumed(true | ξ_f) < 1 / 4`, giving `-log > 2 * log 2`.
  have hprior_val : ∀ θ : Bool, U.prior θ = 1 / 2 := fun _ => by
    simp [U, myopicTrapURMDP, ProbDist.uniform_apply]
  have hpost_eq :
      (U.prior true * K_assumed true ξ_f) / K_assumed.marginal U.prior ξ_f =
        K_assumed true ξ_f / (K_assumed true ξ_f + K_assumed false ξ_f) := by
    simp only [Channel.marginal_apply, Fintype.sum_bool, hprior_val]
    have h12 : (1 / 2 : ℝ) ≠ 0 := by norm_num
    rw [← mul_add, mul_div_mul_left _ _ h12]
  set e := Real.exp 1
  have he : 2 < e := two_lt_exp_one
  have he_pos : 0 < e := by linarith
  have hKass_t_eq : K_assumed true ξ_f = 1 / (e ^ 4 + 1) := by
    rw [hKass_t_f]
    have h6 : Real.exp 6 = e ^ 6 := by rw [← Real.exp_nat_mul]; norm_num [e]
    have h10 : Real.exp 10 = e ^ 10 := by rw [← Real.exp_nat_mul]; norm_num [e]
    rw [h6, h10]
    have hd1 : e ^ 10 + e ^ 6 ≠ 0 := by positivity
    have hd2 : e ^ 4 + 1 ≠ 0 := by positivity
    field_simp [hd1, hd2]
  have hKass_f_gt : 1 / (e + 1) < K_assumed false ξ_f := by
    rw [hKass_f_f]
    have hhalf_lt : (1 : ℝ) < Real.exp (1 / 2) := by simp
    have hhalf_lt_e : Real.exp (1 / 2) < e := Real.exp_lt_exp.mpr (by norm_num)
    have hd1 : 0 < e + 1 := by positivity
    have hd2 : 0 < Real.exp 1 + Real.exp (1 / 2) := by positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith
  have hpost_pos : 0 < K_assumed true ξ_f / (K_assumed true ξ_f + K_assumed false ξ_f) := by
    rw [hKass_t_eq]
    have hf_pos : 0 < K_assumed false ξ_f := lt_trans (by positivity) hKass_f_gt
    positivity
  have hpost_lt : K_assumed true ξ_f / (K_assumed true ξ_f + K_assumed false ξ_f) < 1 / 4 := by
    have h4 : 3 * (e + 1) < e ^ 4 + 1 := by
      have hpoly : (e - 2) * (e ^ 3 + 2 * e ^ 2 + 4 * e + 5) + 8 = e ^ 4 - 3 * e - 2 := by ring
      have hpos : 0 < (e - 2) * (e ^ 3 + 2 * e ^ 2 + 4 * e + 5) + 8 := by positivity
      linarith
    have h3t_lt_f : 3 * K_assumed true ξ_f < K_assumed false ξ_f := by
      calc 3 * K_assumed true ξ_f = 3 / (e ^ 4 + 1) := by rw [hKass_t_eq]; ring
        _ < 1 / (e + 1) := by
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith
        _ < K_assumed false ξ_f := hKass_f_gt
    have hf_pos : 0 < K_assumed false ξ_f := lt_trans (by positivity) hKass_f_gt
    have ht_pos : 0 < K_assumed true ξ_f := by rw [hKass_t_eq]; positivity
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog_lt : Real.log (K_assumed true ξ_f / (K_assumed true ξ_f + K_assumed false ξ_f)) <
      -(2 * Real.log 2) := by
    have h1 : Real.log (K_assumed true ξ_f / (K_assumed true ξ_f + K_assumed false ξ_f)) <
        Real.log (1 / 4) := Real.log_lt_log hpost_pos hpost_lt
    have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hent : entropy U.prior = Real.log 2 := by
    have h := entropy_uniform (α := Bool)
    simpa [U, myopicTrapURMDP] using h
  rw [hent]
  rw [hpost_eq, hprior_val true, hKtrue_t_f, mul_one] at hloss_ge_term
  linarith

end MisspecificationWorseThanPrior

/-! ### §5 Scale-Invariant Quantilizer Separation Theorem -/

section QuantilizerSeparation

/-- 1-state (`Unit`), 3-action (`Fin 3`) URMDP parameterized by `Θ = Bool` with arbitrary
per-`θ` positive reward scaling `scale : Bool → ℝ`.
Action `0` has top value `10 * scale θ`; actions `1` and `2` swap `(5, 0)` vs `(0, 5)`. -/
noncomputable def quantSepURMDP (scale : Bool → ℝ) : URMDP Unit (Fin 3) Bool ℝ where
  trans _ _ := ProbDist.dirac ()
  reward θ _ a _ :=
    scale θ * (if a = 0 then 10 else if a = 1 then (if θ then 0 else 5) else (if θ then 5 else 0))
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  prior := ProbDist.uniform

/-- **Scale-Invariant Quantilizer Separation Theorem**:
For EVERY choice of positive reward scales `scale : Bool → ℝ`:
1. The rational fixed-point planner always chooses action `0`, giving `I = 0`.
2. Sophisticated Bellman Quantilization (`withQuantilizer ProbDist.uniform (2/3)`) is strictly
   contractive (`L = 1/2`), policy-identifiable (`d_quant false ≠ d_quant true`), completely
   invariant to `scale`, and achieves exact 1-step trajectory mutual information
   `I(Θ; Ξ_1) = (1 / 2) * log 2 > 0`! -/
theorem quantilizer_beats_rational_scale_invariant (scale : Bool → ℝ)
    (hscale : ∀ θ, 0 < scale θ) :
    let U := quantSepURMDP scale
    let ratSpec := BellmanSpec.rational (S := Unit) (A := Fin 3) U.gamma
    let hq0 : (0 : ℝ) < 2 / 3 := by norm_num
    let hq1 : (2 / 3 : ℝ) ≤ 1 := by norm_num
    let qSpec := withQuantilizer (S := Unit) (A := Fin 3) ProbDist.uniform (2 / 3) hq0 hq1 ratSpec
    let hrat := BellmanSpec.rational_isLipschitz (S := Unit) (A := Fin 3) U.gamma_nonneg
    let hqLip := withQuantilizer_isLipschitz ProbDist.uniform (2 / 3) hq0 hq1 hrat
    let d_rat := ratSpec.fixedPointPlanner hrat U.gamma_lt_one U
    let d_quant := qSpec.fixedPointPlanner hqLip U.gamma_lt_one U
    (∀ θ, d_rat θ = fun _ => ProbDist.dirac 0) ∧
    (∀ T init, mutualInfo U.prior (U.trajectoryChannel d_rat T init) = 0) ∧
    Function.Injective d_quant ∧
    mutualInfo U.prior (U.trajectoryChannel d_quant 1 (ProbDist.dirac ())) =
      (1 / 2) * Real.log 2 := by
  intro U ratSpec hq0 hq1 qSpec hrat hqLip d_rat d_quant
  -- 1. Rational planner always chooses action `0`.
  have hrat_const : ∀ θ, d_rat θ = fun _ => ProbDist.dirac 0 := by
    intro θ
    let Vc : Unit → ℝ := fun _ => 20 * scale θ
    have hq : ∀ a : Fin 3, ratSpec.qVal (U.toMDP θ) Vc () a =
        scale θ * (if a = 0 then 10 else if a = 1 then (if θ then 0 else 5)
          else (if θ then 5 else 0)) + 10 * scale θ := by
      intro a
      simp only [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, URMDP.toMDP, U, quantSepURMDP,
        Vc, ProbDist.expect_dirac, id_eq]
      ring
    have hfix : ratSpec.bellmanOp (U.toMDP θ) Vc = Vc := by
      funext s; cases s
      change finMax (ratSpec.qVal (U.toMDP θ) Vc ()) = 20 * scale θ
      apply le_antisymm
      · refine finMax_le_iff.mpr fun a => ?_
        rw [hq a]
        fin_cases a <;> cases θ <;> simp <;> linarith [hscale false, hscale true]
      · have hle := le_finMax (ratSpec.qVal (U.toMDP θ) Vc ()) 0
        rw [hq 0] at hle
        simp only [↓reduceIte] at hle
        linarith
    have hVeq : ratSpec.fixedPointVal hrat U.gamma_lt_one (U.toMDP θ) = Vc :=
      (ratSpec.fixedPointVal_unique hrat U.gamma_lt_one (U.toMDP θ) hfix).symm
    funext s; cases s
    change BellmanSpec.argmaxPolicy
      (ratSpec.qVal (U.toMDP θ) (ratSpec.fixedPointVal hrat U.gamma_lt_one (U.toMDP θ)) ()) =
      ProbDist.dirac 0
    rw [hVeq]
    refine BellmanSpec.argmaxPolicy_unique _ 0 fun a ha => ?_
    rw [hq a, hq 0]
    fin_cases a
    · exact absurd rfl ha
    · cases θ <;> simp <;> linarith [hscale false, hscale true]
    · cases θ <;> simp <;> linarith [hscale false, hscale true]
  -- 2. Exact quantilizer policy for both `θ` (completely independent of `scale θ`!).
  have hquant_f : ∀ a : Fin 3,
      d_quant false () a = if a ∈ ({0, 1} : Finset (Fin 3)) then 1 / 2 else 0 := by
    have hqeq :
        d_quant false () =
        quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1
          (fun a : Fin 3 => if a = 0 then (10 : ℝ) else if a = 1 then 5 else 0) := by
      change quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1
        (qSpec.qVal (U.toMDP false)
          (qSpec.fixedPointVal hqLip U.gamma_lt_one (U.toMDP false)) ()) = _
      have haff :
          qSpec.qVal (U.toMDP false) (qSpec.fixedPointVal hqLip U.gamma_lt_one (U.toMDP false)) () =
          fun a : Fin 3 => scale false * (if a = 0 then (10 : ℝ) else if a = 1 then 5 else 0) +
            (1 / 2) * qSpec.fixedPointVal hqLip U.gamma_lt_one (U.toMDP false) () := by
        funext a
        simp [qSpec, withQuantilizer, BellmanSpec.withChoiceRule, BellmanSpec.qVal, ratSpec,
          BellmanSpec.rational, URMDP.toMDP, U, quantSepURMDP]
      rw [haff]
      exact quantilizePolicy_affine_inv ProbDist.uniform (2 / 3) hq0 hq1 _ (hscale false) _
    intro a
    rw [hqeq]
    have htop := quantilizePolicy_topSet (ProbDist.uniform (α := Fin 3) (R := ℝ)) (2 / 3) hq0 hq1
      (fun a : Fin 3 => if a = 0 then (10 : ℝ) else if a = 1 then 5 else 0)
      ({0, 1} : Finset (Fin 3))
      (by simp [ProbDist.uniform_apply]; norm_num)
      (fun x _ => by simp [ProbDist.uniform_apply])
      (fun x hx y hy => by
        fin_cases x <;> fin_cases y <;> simp_all)
      a
    rw [htop]
    by_cases ha : a ∈ ({0, 1} : Finset (Fin 3))
    · simp only [ha, ↓reduceIte, ProbDist.uniform_apply, Fintype.card_fin]
      norm_num
    · simp [ha]
  have hquant_t : ∀ a : Fin 3,
      d_quant true () a = if a ∈ ({0, 2} : Finset (Fin 3)) then 1 / 2 else 0 := by
    have hqeq :
        d_quant true () =
        quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1
          (fun a : Fin 3 => if a = 0 then (10 : ℝ) else if a = 1 then 0 else 5) := by
      change quantilizePolicy ProbDist.uniform (2 / 3) hq0 hq1
        (qSpec.qVal (U.toMDP true) (qSpec.fixedPointVal hqLip U.gamma_lt_one (U.toMDP true)) ()) = _
      have haff :
          qSpec.qVal (U.toMDP true) (qSpec.fixedPointVal hqLip U.gamma_lt_one (U.toMDP true)) () =
          fun a : Fin 3 => scale true * (if a = 0 then (10 : ℝ) else if a = 1 then 0 else 5) +
            (1 / 2) * qSpec.fixedPointVal hqLip U.gamma_lt_one (U.toMDP true) () := by
        funext a
        simp [qSpec, withQuantilizer, BellmanSpec.withChoiceRule, BellmanSpec.qVal, ratSpec,
          BellmanSpec.rational, URMDP.toMDP, U, quantSepURMDP]
      rw [haff]
      exact quantilizePolicy_affine_inv ProbDist.uniform (2 / 3) hq0 hq1 _ (hscale true) _
    intro a
    rw [hqeq]
    have htop := quantilizePolicy_topSet (ProbDist.uniform (α := Fin 3) (R := ℝ)) (2 / 3) hq0 hq1
      (fun a : Fin 3 => if a = 0 then (10 : ℝ) else if a = 1 then 0 else 5)
      ({0, 2} : Finset (Fin 3))
      (by simp [ProbDist.uniform_apply]; norm_num)
      (fun x _ => by simp [ProbDist.uniform_apply])
      (fun x hx y hy => by
        fin_cases x <;> fin_cases y <;> simp_all)
      a
    rw [htop]
    by_cases ha : a ∈ ({0, 2} : Finset (Fin 3))
    · simp only [ha, ↓reduceIte, ProbDist.uniform_apply, Fintype.card_fin]
      norm_num
    · simp [ha]
  refine ⟨hrat_const, ?_, ?_, ?_⟩
  · intro T init
    have hchan : U.trajectoryChannel d_rat T init =
        ⟨fun _ => (U.toMDP false).rolloutDist (fun _ => ProbDist.dirac 0) T init⟩ := by
      ext θ ξ
      simp only [URMDP.trajectoryChannel, hrat_const]
      exact congrFun (congrArg ProbDist.prob
        (URMDP.rolloutDist_trans_congr (U.toMDP θ) (U.toMDP false) rfl _ T init)) ξ
    rw [hchan]
    exact mutualInfo_const_eq_zero U.prior _
  · intro θ₁ θ₂ hEq
    cases θ₁ <;> cases θ₂
    · rfl
    · exfalso
      have h1 := congrArg (fun π => π () 1) hEq
      rw [hquant_f 1, hquant_t 1] at h1
      norm_num at h1
    · exfalso
      have h1 := congrArg (fun π => π () 1) hEq
      rw [hquant_t 1, hquant_f 1] at h1
      norm_num at h1
    · rfl
  · -- Compute exact 1-step trajectory mutual information = `(1 / 2) * log 2`!
    set K := U.trajectoryChannel d_quant 1 (ProbDist.dirac ())
    have hK_eval : ∀ (θ : Bool) (ξ : Fin 1 → Unit × Fin 3), K θ ξ = d_quant θ () (ξ 0).2 := by
      intro θ ξ
      have hcons : ξ = MDP.consTraj ((), (ξ 0).2) Fin.elim0 := by
        funext i
        fin_cases i
        simp [MDP.consTraj]
      conv_lhs => rw [hcons]
      change ((U.toMDP θ).rolloutDist (d_quant θ) 1 (ProbDist.dirac ()))
        (MDP.consTraj ((), (ξ 0).2) Fin.elim0) = _
      rw [MDP.rolloutDist_succ_cons]
      simp [MDP.rolloutDist]
    -- Reindex the sum over `Fin 1 → Unit × Fin 3` via `Fin 3` (`a ↦ fun _ => ((), a)`).
    let e3 : Fin 3 ≃ (Fin 1 → Unit × Fin 3) :=
      { toFun := fun a _ => ((), a)
        invFun := fun ξ => (ξ 0).2
        left_inv := fun _ => rfl
        right_inv := fun ξ => by
          funext i; fin_cases i; simp }
    have hprior_val : ∀ θ : Bool, U.prior θ = 1 / 2 := fun _ => by
      simp [U, quantSepURMDP, ProbDist.uniform_apply]
    have hmarg : ∀ a : Fin 3, K.marginal U.prior (e3 a) =
        if a = 0 then 1 / 2 else 1 / 4 := by
      intro a
      simp only [Channel.marginal_apply, Fintype.sum_bool, hprior_val, hK_eval, e3,
        Equiv.coe_fn_mk, hquant_f, hquant_t]
      fin_cases a <;> norm_num
    have hcond : condEntropy U.prior K = (1 / 2) * Real.log 2 := by
      unfold condEntropy
      rw [Fintype.sum_bool]
      have hsum_e : ∀ θ : Bool,
          ∑ y : Fin 1 → Unit × Fin 3,
            (U.prior θ * K θ y) * Real.log ((U.prior θ * K θ y) / K.marginal U.prior y) =
          ∑ a : Fin 3,
            (U.prior θ * K θ (e3 a)) *
              Real.log ((U.prior θ * K θ (e3 a)) / K.marginal U.prior (e3 a)) :=
        fun θ => (Equiv.sum_comp e3 _).symm
      rw [hsum_e true, hsum_e false, Fin.sum_univ_three, Fin.sum_univ_three]
      rw [hmarg 0, hmarg 1, hmarg 2]
      simp only [hprior_val, hK_eval, e3, Equiv.coe_fn_mk, hquant_t, hquant_f]
      have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      norm_num [hlog_half]
      ring
    unfold mutualInfo
    have hent : entropy U.prior = Real.log 2 := by
      have h := entropy_uniform (α := Bool)
      simpa [U, quantSepURMDP] using h
    rw [hent, hcond]
    ring

end QuantilizerSeparation

end Rati.Irrationality
