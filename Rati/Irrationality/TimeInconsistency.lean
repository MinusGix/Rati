/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Bellman
import Rati.Learning.Extraction
import Mathlib.Tactic.FinCases

/-!
# Time Inconsistency, Commitment Devices, and False-Belief Dynamics Confounding

Formalizes two non-stationary / epistemic modes of human irrationality beyond stationary Bellman
modifiers (Laibson 1997; O'Donoghue & Rabin 1999; Evans–Stuhlmüller–Goodman 2016; Reddy et al.
2018) and connects false-belief confounding directly to the multi-environment extraction theory in
`Rati.Learning.Extraction`:

## Main definitions & results

1. **`ℝ`-Free Quasi-Hyperbolic `(β, δ)` Present-Bias Framework**:
   * `presentQVal`, `presentPolicy`: present-biased one-step action values and greedy policy using
     effective next-step discount `β * δ` (`δ := M.gamma`).
   * `rationalVal`, `rationalPolicy`: finite-horizon rational backward induction.
   * `naiveQHPolicy`, `naiveQHRealizedVal`: naive `(β, δ)` agent who anticipates rational future
     selves (`V_fut := rationalVal M h`), together with its true realized exponential value.
   * `sophQHVal`, `sophQHPolicy`: sophisticated `(β, δ)` subgame-perfect backward induction where
     each self acts via `presentPolicy M β (sophQHVal M β h)` and evaluates the resulting policy
     under true exponential `δ`-discounting via `M.policyEvalStep`.
   * Sanity & welfare bounds: `qh_eq_rational_at_one`, `qh_eq_rational_at_zero`,
     `sophQHVal_le_rationalVal`, and `naiveQHRealizedVal_le_rationalVal`.
2. **Commitment Device & Procrastination Separation (`commitment_device_separation`)**:
   * Completely `ℝ`-free 5-state deterministic MDP `commitmentMDP` (over any ordered field `R`)
     with `δ = 1 / 2` and `β = 1 / 2`, separating all three agents strictly:
     - Rational refuses commitment (`free`) on Day 0 and works on Day 1 (value `10`).
     - Naive refuses commitment (`free`) on Day 0 and procrastinates (`slack`) on Day 1 (value `6`).
     - Sophisticated foresees temptation, strictly pays `-1` for commitment (`commit`) on Day 0,
       and works inside commitment on Day 1 (value `9`).
3. **False-Belief Dynamics Confounding & Informational Probe Extraction
   (`false_belief_confounding_and_info_probe`)**:
   * `URMDP.withTrans`, `falseBeliefPolicy`, and `falseBeliefChannel`: planning rationally under a
     subjective dynamics model `P_hat` while executing in the true environment `U.toMDP θ`.
   * `riskyDoorURMDP` (`K₁`) exhibits total reward–belief confounding (`K₁.Confounded`,
     `I(Θ; K₁) = 0`, and `I(Ψ; K₁) = 0`).
   * Combining `K₁` with the reward-independent calibration probe `beliefCalibrationURMDP` (`K₂`,
     which satisfies `K₂.Confounded` and `I(Θ; K₂) = 0`) achieves joint identifiability
     `(K₁.prod K₂).Identifiable`, full joint information `I(Θ, Ψ; K₁, K₂) = 2 * log 2`, and —
     via `confounding_gap_eq_zero_of_psi_extracted` — full reward extraction
     `I(Θ; K₁, K₂) = log 2`.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1 `ℝ`-Free Quasi-Hyperbolic `(β, δ)` Present-Bias Framework -/

section QuasiHyperbolic

variable {S A R : Type*} [Fintype S] [Fintype A] [DecidableEq A] [Nonempty A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Present-biased Q-value `Q^β_{V_fut}(s, a) = 𝔼_{s' ∼ P(·|s,a)}[r(s, a, s') + β * δ * V_fut(s')]`
where `δ := M.gamma` is the exponential discount factor and `β` is the present-bias factor. -/
def presentQVal (M : MDP S A R) (β : R) (V_fut : S → R) (s : S) (a : A) : R :=
  (M.trans s a).expect fun s' => M.reward s a s' + β * M.gamma * V_fut s'

/-- Present-biased greedy policy maximizing `presentQVal M β V_fut s` via uniform argmax. -/
def presentPolicy (M : MDP S A R) (β : R) (V_fut : S → R) : Policy S A R :=
  fun s => BellmanSpec.argmaxPolicy (presentQVal M β V_fut s)

/-- `h`-step finite-horizon rational value function from terminal value `0`. -/
def rationalVal (M : MDP S A R) (h : ℕ) : S → R :=
  (BellmanSpec.rational M.gamma).valueIter M (fun _ => 0) h

/-- Finite-horizon rational policy with `h` future steps remaining (i.e. `h + 1` actions left). -/
def rationalPolicy (M : MDP S A R) (h : ℕ) : Policy S A R :=
  (BellmanSpec.rational M.gamma).horizonPolicy M (fun _ => 0) h

/-- Finite-horizon **naive** `(β, δ)` policy with `h` future steps remaining: anticipates that
future selves act rationally (`V_fut := rationalVal M h`) and acts greedily on `presentQVal`. -/
def naiveQHPolicy (M : MDP S A R) (β : R) (h : ℕ) : Policy S A R :=
  presentPolicy M β (rationalVal M h)

/-- True realized exponential `δ`-discounted value of the naive `(β, δ)` policy sequence over `h`
steps starting from terminal value `0`. -/
def naiveQHRealizedVal (M : MDP S A R) (β : R) : ℕ → S → R
  | 0 => fun _ => 0
  | h + 1 => M.policyEvalStep (naiveQHPolicy M β h) (naiveQHRealizedVal M β h)

/-- Finite-horizon **sophisticated** `(β, δ)` continuation value `V_h`: the true exponential
`δ`-discounted value of playing the subgame-perfect sophisticated policy sequence for `h` steps.
At step `h`, self `h` acts via `presentPolicy M β (sophQHVal M β h)` (discounting the future by
`β * δ`), and previous selves evaluate that policy exponentially via `M.policyEvalStep`. -/
def sophQHVal (M : MDP S A R) (β : R) : ℕ → S → R
  | 0 => fun _ => 0
  | h + 1 => M.policyEvalStep (presentPolicy M β (sophQHVal M β h)) (sophQHVal M β h)

/-- Finite-horizon **sophisticated** `(β, δ)` subgame-perfect policy with `h` future steps
remaining. -/
def sophQHPolicy (M : MDP S A R) (β : R) (h : ℕ) : Policy S A R :=
  presentPolicy M β (sophQHVal M β h)

@[simp]
lemma rationalVal_zero (M : MDP S A R) (s : S) : rationalVal M 0 s = 0 := rfl

lemma rationalVal_succ (M : MDP S A R) (h : ℕ) (s : S) :
    rationalVal M (h + 1) s =
      finMax (fun a => (M.trans s a).expect fun s' =>
        M.reward s a s' + M.gamma * rationalVal M h s') := by
  unfold rationalVal BellmanSpec.valueIter
  rw [Function.iterate_succ_apply']
  rfl

@[simp]
lemma sophQHVal_zero (M : MDP S A R) (β : R) (s : S) : sophQHVal M β 0 s = 0 := rfl

lemma sophQHVal_succ (M : MDP S A R) (β : R) (h : ℕ) (s : S) :
    sophQHVal M β (h + 1) s =
      M.policyEvalStep (sophQHPolicy M β h) (sophQHVal M β h) s := rfl

@[simp]
lemma naiveQHRealizedVal_zero (M : MDP S A R) (β : R) (s : S) :
    naiveQHRealizedVal M β 0 s = 0 := rfl

lemma naiveQHRealizedVal_succ (M : MDP S A R) (β : R) (h : ℕ) (s : S) :
    naiveQHRealizedVal M β (h + 1) s =
      M.policyEvalStep (naiveQHPolicy M β h) (naiveQHRealizedVal M β h) s := rfl

lemma presentQVal_one (M : MDP S A R) (V : S → R) :
    presentQVal M 1 V = (BellmanSpec.rational M.gamma).qVal M V := by
  funext s a
  simp only [presentQVal, BellmanSpec.qVal, BellmanSpec.rational, id_eq, one_mul]

lemma presentQVal_zero_val (M : MDP S A R) (β : R) :
    presentQVal M β (fun _ => 0) = (BellmanSpec.rational M.gamma).qVal M (fun _ => 0) := by
  funext s a
  simp only [presentQVal, BellmanSpec.qVal, BellmanSpec.rational, id_eq, mul_zero]

lemma sophQHVal_one (M : MDP S A R) : ∀ h : ℕ, sophQHVal M 1 h = rationalVal M h
  | 0 => rfl
  | h + 1 => by
      funext s
      rw [sophQHVal_succ, sophQHPolicy, sophQHVal_one M h, rationalVal_succ]
      unfold MDP.policyEvalStep presentPolicy
      have hq : presentQVal M 1 (rationalVal M h) s =
          (fun a => (M.trans s a).expect fun s' =>
            M.reward s a s' + M.gamma * rationalVal M h s') := by
        funext a
        simp only [presentQVal, one_mul]
      rw [hq]
      exact BellmanSpec.expect_argmaxPolicy _

lemma naiveQHRealizedVal_one (M : MDP S A R) :
    ∀ h : ℕ, naiveQHRealizedVal M 1 h = rationalVal M h
  | 0 => rfl
  | h + 1 => by
      funext s
      rw [naiveQHRealizedVal_succ, naiveQHPolicy, naiveQHRealizedVal_one M h, rationalVal_succ]
      unfold MDP.policyEvalStep presentPolicy
      have hq : presentQVal M 1 (rationalVal M h) s =
          (fun a => (M.trans s a).expect fun s' =>
            M.reward s a s' + M.gamma * rationalVal M h s') := by
        funext a
        simp only [presentQVal, one_mul]
      rw [hq]
      exact BellmanSpec.expect_argmaxPolicy _

/-- **Consistency at `β = 1`**: with no present bias (`β = 1`), both naive and sophisticated
quasi-hyperbolic agents reduce identically to finite-horizon rational backward induction. -/
theorem qh_eq_rational_at_one (M : MDP S A R) (h : ℕ) :
    sophQHVal M 1 h = rationalVal M h ∧
    naiveQHRealizedVal M 1 h = rationalVal M h ∧
    sophQHPolicy M 1 h = rationalPolicy M h ∧
    naiveQHPolicy M 1 h = rationalPolicy M h := by
  refine ⟨sophQHVal_one M h, naiveQHRealizedVal_one M h, ?_, ?_⟩
  · funext s
    simp only [sophQHPolicy, presentPolicy, sophQHVal_one M h, presentQVal_one,
      rationalPolicy, BellmanSpec.horizonPolicy, BellmanSpec.extractPolicy, BellmanSpec.rational,
      rationalVal]
  · funext s
    simp only [naiveQHPolicy, presentPolicy, presentQVal_one,
      rationalPolicy, BellmanSpec.horizonPolicy, BellmanSpec.extractPolicy, BellmanSpec.rational,
      rationalVal]

/-- **Terminal-Step Coincidence**: with `0` future steps remaining (`h = 0`), present bias `β` has
no future reward to distort, so all three policies coincide with the exact same 1-step value. -/
theorem qh_eq_rational_at_zero (M : MDP S A R) (β : R) :
    sophQHPolicy M β 0 = rationalPolicy M 0 ∧
    naiveQHPolicy M β 0 = rationalPolicy M 0 ∧
    sophQHVal M β 1 = rationalVal M 1 ∧
    naiveQHRealizedVal M β 1 = rationalVal M 1 := by
  have hpol : presentPolicy M β (fun _ => 0) = rationalPolicy M 0 := by
    funext s
    simp only [presentPolicy, presentQVal_zero_val, rationalPolicy, BellmanSpec.horizonPolicy,
      BellmanSpec.extractPolicy, BellmanSpec.valueIter, Function.iterate_zero, id_eq,
      BellmanSpec.rational]
  have hval : M.policyEvalStep (rationalPolicy M 0) (fun _ => 0) = rationalVal M 1 := by
    funext s
    rw [rationalVal_succ]
    unfold MDP.policyEvalStep rationalPolicy BellmanSpec.horizonPolicy BellmanSpec.extractPolicy
    simp only [BellmanSpec.valueIter, Function.iterate_zero, id_eq, BellmanSpec.rational,
      rationalVal_zero]
    exact BellmanSpec.expect_argmaxPolicy _
  refine ⟨hpol, hpol, ?_, ?_⟩
  · change M.policyEvalStep (presentPolicy M β (fun _ => 0)) (fun _ => 0) = rationalVal M 1
    rw [hpol, hval]
  · change M.policyEvalStep (presentPolicy M β (fun _ => 0)) (fun _ => 0) = rationalVal M 1
    rw [hpol, hval]

/-- **Time-Inconsistency Welfare Bound (Sophisticated)**: for every MDP `M`, present-bias `β`, and
horizon `h`, the sophisticated `(β, δ)` agent's true exponential value never exceeds the
time-consistent rational value. -/
theorem sophQHVal_le_rationalVal (M : MDP S A R) (β : R) :
    ∀ (h : ℕ) (s : S), sophQHVal M β h s ≤ rationalVal M h s
  | 0, _ => le_rfl
  | h + 1, s => by
      rw [sophQHVal_succ, rationalVal_succ]
      unfold MDP.policyEvalStep
      calc (sophQHPolicy M β h s).expect
            (fun a => (M.trans s a).expect fun s' => M.reward s a s' + M.gamma * sophQHVal M β h s')
          ≤ (sophQHPolicy M β h s).expect
            (fun a => (M.trans s a).expect fun s' =>
              M.reward s a s' + M.gamma * rationalVal M h s') := by
            refine ProbDist.expect_mono _ fun a => ProbDist.expect_mono _ fun s' => ?_
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left (sophQHVal_le_rationalVal M β h s') M.gamma_nonneg) _
        _ ≤ finMax (fun a => (M.trans s a).expect fun s' =>
              M.reward s a s' + M.gamma * rationalVal M h s') :=
            ProbDist.expect_le_finMax _ _

/-- **Time-Inconsistency Welfare Bound (Naive)**: for every MDP `M`, present-bias `β`, and
horizon `h`, the naive `(β, δ)` agent's true realized exponential value never exceeds the
time-consistent rational value. -/
theorem naiveQHRealizedVal_le_rationalVal (M : MDP S A R) (β : R) :
    ∀ (h : ℕ) (s : S), naiveQHRealizedVal M β h s ≤ rationalVal M h s
  | 0, _ => le_rfl
  | h + 1, s => by
      rw [naiveQHRealizedVal_succ, rationalVal_succ]
      unfold MDP.policyEvalStep
      calc (naiveQHPolicy M β h s).expect
            (fun a => (M.trans s a).expect fun s' =>
              M.reward s a s' + M.gamma * naiveQHRealizedVal M β h s')
          ≤ (naiveQHPolicy M β h s).expect
            (fun a => (M.trans s a).expect fun s' =>
              M.reward s a s' + M.gamma * rationalVal M h s') := by
            refine ProbDist.expect_mono _ fun a => ProbDist.expect_mono _ fun s' => ?_
            exact add_le_add_right
              (mul_le_mul_of_nonneg_left
                (naiveQHRealizedVal_le_rationalVal M β h s') M.gamma_nonneg) _
        _ ≤ finMax (fun a => (M.trans s a).expect fun s' =>
              M.reward s a s' + M.gamma * rationalVal M h s') :=
            ProbDist.expect_le_finMax _ _

end QuasiHyperbolic

/-! ### §2 Commitment Device & Procrastination Separation (`ℝ`-Free) -/

section CommitmentDevice

/-- Five states of the canonical 3-day commitment-device MDP:
* `start` (Day 0): choose between `false` (`free`, reward `0` → `temptation`) and `true`
  (`commit`, cost `-1` → `committed`).
* `temptation` (Day 1, uncommitted): choose between `false` (`slack`, reward `12` → `done`) and
  `true` (`work`, reward `0` → `payoff`).
* `committed` (Day 1, temptation removed): `false` gives `0` → `done`, `true` (`work`) gives
  `0` → `payoff`.
* `payoff` (Day 2): delivers delayed reward `40` → `done`.
* `done` (terminal absorbing): delivers `0` → `done`. -/
inductive CommitmentState
  | start
  | temptation
  | committed
  | payoff
  | done
  deriving DecidableEq, Repr

instance : Nonempty CommitmentState := ⟨.start⟩

instance : Fintype CommitmentState where
  elems := {.start, .temptation, .committed, .payoff, .done}
  complete s := by cases s <;> simp

/-- `ℝ`-free commitment-device MDP over any linearly ordered field `R` with discount `δ = 1 / 2`. -/
def commitmentMDP {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    MDP CommitmentState Bool R where
  trans s a := match s, a with
    | .start, false => ProbDist.dirac .temptation
    | .start, true => ProbDist.dirac .committed
    | .temptation, false => ProbDist.dirac .done
    | .temptation, true => ProbDist.dirac .payoff
    | .committed, false => ProbDist.dirac .done
    | .committed, true => ProbDist.dirac .payoff
    | .payoff, _ => ProbDist.dirac .done
    | .done, _ => ProbDist.dirac .done
  reward s a _ := match s, a with
    | .start, false => 0
    | .start, true => -1
    | .temptation, false => 12
    | .temptation, true => 0
    | .committed, _ => 0
    | .payoff, _ => 40
    | .done, _ => 0
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num

private lemma commitmentMDP_gamma {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (commitmentMDP (R := R)).gamma = 1 / 2 := rfl

private lemma commitmentMDP_trans {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : CommitmentState) (a : Bool) :
    (commitmentMDP (R := R)).trans s a =
      match s, a with
      | .start, false => ProbDist.dirac .temptation
      | .start, true => ProbDist.dirac .committed
      | .temptation, false => ProbDist.dirac .done
      | .temptation, true => ProbDist.dirac .payoff
      | .committed, false => ProbDist.dirac .done
      | .committed, true => ProbDist.dirac .payoff
      | .payoff, _ => ProbDist.dirac .done
      | .done, _ => ProbDist.dirac .done := rfl

private lemma commitmentMDP_reward {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : CommitmentState) (a : Bool) (s' : CommitmentState) :
    (commitmentMDP (R := R)).reward s a s' =
      match s, a with
      | .start, false => 0
      | .start, true => -1
      | .temptation, false => 12
      | .temptation, true => 0
      | .committed, _ => 0
      | .payoff, _ => 40
      | .done, _ => 0 := rfl

private lemma finMax_bool_eq {R : Type*} [LinearOrder R] (f : Bool → R) :
    finMax f = max (f false) (f true) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun a => ?_
    cases a
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_finMax f false) (le_finMax f true)

/-- **Commitment Device & Procrastination Separation Theorem** (Laibson 1997; O'Donoghue & Rabin
1999; Evans–Stuhlmüller–Goodman 2016):
In `commitmentMDP` (`δ = 1 / 2`, `β = 1 / 2`) over ANY linearly ordered field `R`:
1. **Rational (`β = 1`)** refuses the costly commitment device (`free`) on Day 0 and still
   strictly works on Day 1, achieving exponential welfare `10`.
2. **Naive (`β = 1 / 2`)** refuses commitment (`free`) on Day 0 (overoptimistically believing its
   future self will work), then succumbs to temptation (`slack`) on Day 1, achieving welfare `6`.
3. **Sophisticated (`β = 1 / 2`)** anticipates that it would slack if uncommitted, strictly pays
   `-1` to commit (`commit`) on Day 0, and strictly works inside commitment on Day 1, achieving
   welfare `9` — strictly outperforming the naive agent while still paying the commitment cost
   relative to the rational agent (`6 < 9 < 10`). -/
theorem commitment_device_separation {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    let M := commitmentMDP (R := R)
    let β : R := 1 / 2
    rationalPolicy M 2 .start = ProbDist.dirac false ∧
    rationalPolicy M 1 .temptation = ProbDist.dirac true ∧
    naiveQHPolicy M β 2 .start = ProbDist.dirac false ∧
    naiveQHPolicy M β 1 .temptation = ProbDist.dirac false ∧
    sophQHPolicy M β 1 .temptation = ProbDist.dirac false ∧
    sophQHPolicy M β 2 .start = ProbDist.dirac true ∧
    sophQHPolicy M β 1 .committed = ProbDist.dirac true ∧
    naiveQHRealizedVal M β 3 .start = 6 ∧
    sophQHVal M β 3 .start = 9 ∧
    rationalVal M 3 .start = 10 ∧
    naiveQHRealizedVal M β 3 .start < sophQHVal M β 3 .start ∧
    sophQHVal M β 3 .start < rationalVal M 3 .start := by
  intro M β
  have hγ : M.gamma = 1 / 2 := commitmentMDP_gamma
  have htr : ∀ s a, M.trans s a =
      match s, a with
      | .start, false => ProbDist.dirac .temptation
      | .start, true => ProbDist.dirac .committed
      | .temptation, false => ProbDist.dirac .done
      | .temptation, true => ProbDist.dirac .payoff
      | .committed, false => ProbDist.dirac .done
      | .committed, true => ProbDist.dirac .payoff
      | .payoff, _ => ProbDist.dirac .done
      | .done, _ => ProbDist.dirac .done := commitmentMDP_trans
  have hrw : ∀ s a s', M.reward s a s' =
      match s, a with
      | .start, false => 0
      | .start, true => -1
      | .temptation, false => 12
      | .temptation, true => 0
      | .committed, _ => 0
      | .payoff, _ => 40
      | .done, _ => 0 := commitmentMDP_reward
  -- Step 1 (`h = 1` continuation values on `payoff` and `done`): all three agree at `h = 0`!
  have hrat1_pay : rationalVal M 1 .payoff = 40 := by
    rw [rationalVal_succ, finMax_bool_eq]
    simp [htr, hrw]
  have hrat1_done : rationalVal M 1 .done = 0 := by
    rw [rationalVal_succ, finMax_bool_eq]
    simp [htr, hrw]
  have hsoph1_eq : sophQHVal M β 1 = rationalVal M 1 := (qh_eq_rational_at_zero M β).2.2.1
  have hnaive1_eq : naiveQHRealizedVal M β 1 = rationalVal M 1 :=
    (qh_eq_rational_at_zero M β).2.2.2
  have hsoph1_pay : sophQHVal M β 1 .payoff = 40 := by rw [hsoph1_eq, hrat1_pay]
  have hsoph1_done : sophQHVal M β 1 .done = 0 := by rw [hsoph1_eq, hrat1_done]
  have hnaive1_done : naiveQHRealizedVal M β 1 .done = 0 := by rw [hnaive1_eq, hrat1_done]
  -- Step 2 (Day 1 policies at `temptation` and `committed`, `h = 1`):
  have hrat_pol1_temp : rationalPolicy M 1 .temptation = ProbDist.dirac true := by
    change BellmanSpec.argmaxPolicy ((BellmanSpec.rational M.gamma).qVal M (rationalVal M 1)
      .temptation) = ProbDist.dirac true
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · simp only [BellmanSpec.qVal, BellmanSpec.rational, id_eq, htr, hrw, hγ,
        ProbDist.expect_dirac, hrat1_done, hrat1_pay]
      norm_num
    · exact absurd rfl ha
  have hnaive_pol1_temp : naiveQHPolicy M β 1 .temptation = ProbDist.dirac false := by
    unfold naiveQHPolicy presentPolicy
    refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
    cases a
    · exact absurd rfl ha
    · simp only [presentQVal, htr, hrw, hγ, β, ProbDist.expect_dirac, hrat1_done, hrat1_pay]
      norm_num
  have hsoph_pol1_temp : sophQHPolicy M β 1 .temptation = ProbDist.dirac false := by
    unfold sophQHPolicy presentPolicy
    refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
    cases a
    · exact absurd rfl ha
    · simp only [presentQVal, htr, hrw, hγ, β, ProbDist.expect_dirac, hsoph1_done, hsoph1_pay]
      norm_num
  have hsoph_pol1_comm : sophQHPolicy M β 1 .committed = ProbDist.dirac true := by
    unfold sophQHPolicy presentPolicy
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · simp only [presentQVal, htr, hrw, hγ, β, ProbDist.expect_dirac, hsoph1_done, hsoph1_pay]
      norm_num
    · exact absurd rfl ha
  -- Step 3 (`h = 2` continuation values at `temptation` and `committed`):
  have hrat2_temp : rationalVal M 2 .temptation = 20 := by
    rw [rationalVal_succ, finMax_bool_eq]
    simp only [htr, hrw, hγ, ProbDist.expect_dirac, hrat1_done, hrat1_pay]
    norm_num
  have hrat2_comm : rationalVal M 2 .committed = 20 := by
    rw [rationalVal_succ, finMax_bool_eq]
    simp only [htr, hrw, hγ, ProbDist.expect_dirac, hrat1_done, hrat1_pay]
    norm_num
  have hsoph2_temp : sophQHVal M β 2 .temptation = 12 := by
    rw [sophQHVal_succ]
    unfold MDP.policyEvalStep
    rw [hsoph_pol1_temp]
    simp only [ProbDist.expect_dirac, htr, hrw, hγ, hsoph1_done]
    norm_num
  have hsoph2_comm : sophQHVal M β 2 .committed = 20 := by
    rw [sophQHVal_succ]
    unfold MDP.policyEvalStep
    rw [hsoph_pol1_comm]
    simp only [ProbDist.expect_dirac, htr, hrw, hγ, hsoph1_pay]
    norm_num
  have hnaive2_temp : naiveQHRealizedVal M β 2 .temptation = 12 := by
    rw [naiveQHRealizedVal_succ]
    unfold MDP.policyEvalStep
    rw [hnaive_pol1_temp]
    simp only [ProbDist.expect_dirac, htr, hrw, hγ, hnaive1_done]
    norm_num
  -- Step 4 (Day 0 policies at `start`, `h = 2`):
  have hrat_pol2_start : rationalPolicy M 2 .start = ProbDist.dirac false := by
    change BellmanSpec.argmaxPolicy ((BellmanSpec.rational M.gamma).qVal M (rationalVal M 2)
      .start) = ProbDist.dirac false
    refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
    cases a
    · exact absurd rfl ha
    · simp only [BellmanSpec.qVal, BellmanSpec.rational, id_eq, htr, hrw, hγ,
        ProbDist.expect_dirac, hrat2_temp, hrat2_comm]
      norm_num
  have hnaive_pol2_start : naiveQHPolicy M β 2 .start = ProbDist.dirac false := by
    unfold naiveQHPolicy presentPolicy
    refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
    cases a
    · exact absurd rfl ha
    · simp only [presentQVal, htr, hrw, hγ, β, ProbDist.expect_dirac, hrat2_temp, hrat2_comm]
      norm_num
  have hsoph_pol2_start : sophQHPolicy M β 2 .start = ProbDist.dirac true := by
    unfold sophQHPolicy presentPolicy
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · simp only [presentQVal, htr, hrw, hγ, β, ProbDist.expect_dirac, hsoph2_temp, hsoph2_comm]
      norm_num
    · exact absurd rfl ha
  -- Step 5 (3-step realized exponential welfare at `start`, `h = 3`):
  have hnaive3_start : naiveQHRealizedVal M β 3 .start = 6 := by
    rw [naiveQHRealizedVal_succ]
    unfold MDP.policyEvalStep
    rw [hnaive_pol2_start]
    simp only [ProbDist.expect_dirac, htr, hrw, hγ, hnaive2_temp]
    norm_num
  have hsoph3_start : sophQHVal M β 3 .start = 9 := by
    rw [sophQHVal_succ]
    unfold MDP.policyEvalStep
    rw [hsoph_pol2_start]
    simp only [ProbDist.expect_dirac, htr, hrw, hγ, hsoph2_comm]
    norm_num
  have hrat3_start : rationalVal M 3 .start = 10 := by
    rw [rationalVal_succ, finMax_bool_eq]
    simp only [htr, hrw, hγ, ProbDist.expect_dirac, hrat2_temp, hrat2_comm]
    norm_num
  refine ⟨hrat_pol2_start, hrat_pol1_temp, hnaive_pol2_start, hnaive_pol1_temp,
    hsoph_pol1_temp, hsoph_pol2_start, hsoph_pol1_comm,
    hnaive3_start, hsoph3_start, hrat3_start, ?_, ?_⟩
  · rw [hnaive3_start, hsoph3_start]; norm_num
  · rw [hsoph3_start, hrat3_start]; norm_num

end CommitmentDevice

/-! ### §3 False-Belief Dynamics Confounding & Informational Probe Extraction -/

section FalseBeliefConfounding

/-- Replace the transition dynamics of a URMDP (e.g. with an agent's internal dynamics model). -/
def URMDP.withTrans {S A Θ R : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Field R] [LinearOrder R] (U : URMDP S A Θ R) (trans' : S → A → ProbDist S R) :
    URMDP S A Θ R :=
  { U with trans := trans' }

@[simp]
lemma URMDP.toMDP_withTrans {S A Θ R : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [Field R] [LinearOrder R] (U : URMDP S A Θ R) (trans' : S → A → ProbDist S R) (θ : Θ) :
    (U.withTrans trans').toMDP θ = (U.toMDP θ).withTrans trans' := rfl

/-- Policy of an agent who plans rationally under subjective transition model `P_hat` rather than
the true environment dynamics `U.trans`. -/
noncomputable def falseBeliefPolicy {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [DecidableEq A] [Nonempty S] [Nonempty A]
    (U : URMDP S A Θ ℝ) (P_hat : S → A → ProbDist S ℝ) (θ : Θ) : Policy S A ℝ :=
  let ratSpec := BellmanSpec.rational (S := S) (A := A) U.gamma
  let hrat := BellmanSpec.rational_isLipschitz (S := S) (A := A) U.gamma_nonneg
  ratSpec.fixedPointPolicy hrat U.gamma_lt_one ((U.withTrans P_hat).toMDP θ)

/-- When the agent's internal model is accurate (`P_hat = U.trans`), `falseBeliefPolicy` coincides
with the true rational fixed-point policy of `U.toMDP θ`. -/
lemma falseBeliefPolicy_accurate {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [DecidableEq A] [Nonempty S] [Nonempty A] (U : URMDP S A Θ ℝ) (θ : Θ) :
    falseBeliefPolicy U U.trans θ =
      (BellmanSpec.rational (S := S) (A := A) U.gamma).fixedPointPolicy
        (BellmanSpec.rational_isLipschitz (S := S) (A := A) U.gamma_nonneg)
        U.gamma_lt_one (U.toMDP θ) := rfl

/-- `T`-step observation channel in the **true** environment `U.toMDP θ` generated by an agent
whose reward parameter is `θ` and whose subjective dynamics model is `beliefTrans ψ`. -/
noncomputable def falseBeliefChannel {S A Θ Ψ : Type*} [Fintype S] [Fintype A] [Fintype Θ]
    [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A]
    (U : URMDP S A Θ ℝ) (beliefTrans : Ψ → S → A → ProbDist S ℝ)
    (T : ℕ) (init : ProbDist S ℝ) :
    Channel (Θ × Ψ) (Fin T → S × A) ℝ where
  kernel p := (U.toMDP p.1).rolloutDist (falseBeliefPolicy U (beliefTrans p.2) p.1) T init

/-- True transitions of the risky-door environment (`false` = outside, `true` = inside absorbing):
action `true` enters the door, action `false` stays outside. -/
noncomputable def doorTrans : Bool → Bool → ProbDist Bool ℝ :=
  fun s a => if s then ProbDist.dirac true else ProbDist.dirac a

/-- Subjective dynamics model parameterized by `ψ : Bool`:
* `ψ = false`: accurate belief (`doorBeliefTrans false = doorTrans`).
* `ψ = true`: inverted belief (falsely believes `false` opens the door and `true` stays out). -/
noncomputable def doorBeliefTrans (ψ : Bool) : Bool → Bool → ProbDist Bool ℝ :=
  fun s a => if s then ProbDist.dirac true else ProbDist.dirac (if ψ then !a else a)

lemma doorBeliefTrans_false : doorBeliefTrans false = doorTrans := by
  funext s a
  simp [doorBeliefTrans, doorTrans]

/-- **Risky-Door URMDP (`riskyDoorURMDP`)**:
`θ = true` puts reward `+10` inside the door (`s = true`), `θ = false` puts penalty `-10` inside,
and staying outside (`s = false`) gives `0`. Under belief `ψ` (accurate vs. inverted), the rational
fixed-point action from `s = false` is `a = (θ == !ψ)`, completely confounding reward and belief. -/
noncomputable def riskyDoorURMDP : URMDP Bool Bool Bool ℝ where
  trans := doorTrans
  reward θ s _ _ := if s then (if θ then 10 else -10) else 0
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  prior := ProbDist.uniform

/-- **Informational Calibration Probe (`beliefCalibrationURMDP`)**:
Same transitions and subjective belief space `doorBeliefTrans ψ`, but known fixed reward `+10`
inside the door independent of `θ`. Every agent wants to enter, so action at `s = false` equals
`!ψ` — zero marginal reward information, complete belief extraction. -/
noncomputable def beliefCalibrationURMDP : URMDP Bool Bool Bool ℝ where
  trans := doorTrans
  reward _ s _ _ := if s then 10 else 0
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  prior := ProbDist.uniform

private lemma door_policy_of_pos_reward (ψ : Bool) :
    let M : MDP Bool Bool ℝ :=
      { trans := doorBeliefTrans ψ
        reward := fun s _ _ => if s then 10 else 0
        gamma := 1 / 2
        gamma_nonneg := by norm_num
        gamma_lt_one := by norm_num }
    let ratSpec := BellmanSpec.rational (S := Bool) (A := Bool) M.gamma
    let hrat := BellmanSpec.rational_isLipschitz (S := Bool) (A := Bool) M.gamma_nonneg
    ratSpec.fixedPointPolicy hrat M.gamma_lt_one M false = ProbDist.dirac (!ψ) := by
  intro M ratSpec hrat
  let V : Bool → ℝ := fun s => if s then 20 else 10
  have hq_f : ∀ a : Bool,
      ratSpec.qVal M V false a = if (if ψ then !a else a) then 10 else 5 := fun a => by
    cases ψ <;> cases a <;>
      simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, M, doorBeliefTrans, V] <;> norm_num
  have hq_t : ∀ a : Bool, ratSpec.qVal M V true a = 20 := fun a => by
    simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, M, doorBeliefTrans, V]
    norm_num
  have hfix : ratSpec.bellmanOp M V = V := by
    funext s
    cases s
    · change finMax (ratSpec.qVal M V false) = 10
      rw [finMax_bool_eq]
      cases ψ <;> simp [hq_f] <;> norm_num
    · change finMax (ratSpec.qVal M V true) = 20
      rw [finMax_bool_eq]
      simp [hq_t]
  change BellmanSpec.argmaxPolicy
    (ratSpec.qVal M (ratSpec.fixedPointVal hrat M.gamma_lt_one M) false) = ProbDist.dirac (!ψ)
  rw [(ratSpec.fixedPointVal_unique hrat M.gamma_lt_one M hfix).symm]
  refine BellmanSpec.argmaxPolicy_unique _ (!ψ) fun a ha => ?_
  cases ψ <;> cases a <;> simp_all <;> norm_num

private lemma door_policy_of_neg_reward (ψ : Bool) :
    let M : MDP Bool Bool ℝ :=
      { trans := doorBeliefTrans ψ
        reward := fun s _ _ => if s then -10 else 0
        gamma := 1 / 2
        gamma_nonneg := by norm_num
        gamma_lt_one := by norm_num }
    let ratSpec := BellmanSpec.rational (S := Bool) (A := Bool) M.gamma
    let hrat := BellmanSpec.rational_isLipschitz (S := Bool) (A := Bool) M.gamma_nonneg
    ratSpec.fixedPointPolicy hrat M.gamma_lt_one M false = ProbDist.dirac ψ := by
  intro M ratSpec hrat
  let V : Bool → ℝ := fun s => if s then -20 else 0
  have hq_f : ∀ a : Bool,
      ratSpec.qVal M V false a = if (if ψ then !a else a) then -10 else 0 := fun a => by
    cases ψ <;> cases a <;>
      simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, M, doorBeliefTrans, V] <;> norm_num
  have hq_t : ∀ a : Bool, ratSpec.qVal M V true a = -20 := fun a => by
    simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, M, doorBeliefTrans, V]
    norm_num
  have hfix : ratSpec.bellmanOp M V = V := by
    funext s
    cases s
    · change finMax (ratSpec.qVal M V false) = 0
      rw [finMax_bool_eq]
      cases ψ <;> simp [hq_f]
    · change finMax (ratSpec.qVal M V true) = -20
      rw [finMax_bool_eq]
      simp [hq_t]
  change BellmanSpec.argmaxPolicy
    (ratSpec.qVal M (ratSpec.fixedPointVal hrat M.gamma_lt_one M) false) = ProbDist.dirac ψ
  rw [(ratSpec.fixedPointVal_unique hrat M.gamma_lt_one M hfix).symm]
  refine BellmanSpec.argmaxPolicy_unique _ ψ fun a ha => ?_
  cases ψ <;> cases a <;> simp_all

/-- **Belief–Reward Confounding & Informational Probe Extraction** (Evans–Stuhlmüller–Goodman
2016; Reddy et al. 2018):
Let `K₁ = falseBeliefChannel riskyDoorURMDP doorBeliefTrans 1 (ProbDist.dirac false)` and
`K₂ = falseBeliefChannel beliefCalibrationURMDP doorBeliefTrans 1 (ProbDist.dirac false)` under
independent uniform priors `μ, ν` on `(θ, ψ) ∈ Bool × Bool`:
1. Both individual channels are reward-confounded (`K₁.Confounded ∧ K₂.Confounded`).
2. `K₁` alone yields **zero** marginal reward information (`I(Θ; K₁) = 0`) AND **zero** marginal
   belief information (`I(Ψ; K₁) = 0`).
3. `K₂` alone yields **zero** marginal reward information (`I(Θ; K₂) = 0`).
4. Combining `K₁.prod K₂` is **jointly identifiable** (`(K₁.prod K₂).Identifiable`), achieves full
   joint information `I(Θ, Ψ; K₁, K₂) = 2 * log 2`, and — by
   `confounding_gap_eq_zero_of_psi_extracted` — collapses belief confounding to `0` and unlocks
   full reward information `I(Θ; K₁, K₂) = log 2`! -/
theorem false_belief_confounding_and_info_probe :
    let K₁ := falseBeliefChannel riskyDoorURMDP doorBeliefTrans 1 (ProbDist.dirac false)
    let K₂ := falseBeliefChannel beliefCalibrationURMDP doorBeliefTrans 1 (ProbDist.dirac false)
    let μ : ProbDist Bool ℝ := ProbDist.uniform
    let ν : ProbDist Bool ℝ := ProbDist.uniform
    K₁.Confounded ∧
    K₂.Confounded ∧
    mutualInfo μ (K₁.marginalizePsi ν) = 0 ∧
    mutualInfo ν (K₁.marginalizeTheta μ) = 0 ∧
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
  -- 1. Compute exact actions in `riskyDoorURMDP` (`a = (θ == !ψ)`) and
  --    `beliefCalibrationURMDP` (`a = !ψ`).
  have hpol1 : ∀ θ ψ : Bool,
      falseBeliefPolicy riskyDoorURMDP (doorBeliefTrans ψ) θ false =
        ProbDist.dirac (θ == !ψ) := by
    intro θ ψ
    cases θ
    · simpa [falseBeliefPolicy, URMDP.withTrans, URMDP.toMDP, riskyDoorURMDP] using
        door_policy_of_neg_reward ψ
    · simpa [falseBeliefPolicy, URMDP.withTrans, URMDP.toMDP, riskyDoorURMDP] using
        door_policy_of_pos_reward ψ
  have hpol2 : ∀ θ ψ : Bool,
      falseBeliefPolicy beliefCalibrationURMDP (doorBeliefTrans ψ) θ false =
        ProbDist.dirac (!ψ) := by
    intro θ ψ
    simpa [falseBeliefPolicy, URMDP.withTrans, URMDP.toMDP, beliefCalibrationURMDP] using
      door_policy_of_pos_reward ψ
  -- 2. Closed forms of `K₁`, `K₂`, and `K₁.prod K₂` as deterministic channels.
  have hK1 : K₁ = Channel.ofDet (fun p : Bool × Bool => traj (p.1 == !p.2)) := by
    ext ⟨θ, ψ⟩ ξ
    exact congrArg (fun d => d ξ) (hrollout_dirac riskyDoorURMDP θ _ _ (hpol1 θ ψ))
  have hK2 : K₂ = Channel.ofDet (fun p : Bool × Bool => traj (!p.2)) := by
    ext ⟨θ, ψ⟩ ξ
    exact congrArg (fun d => d ξ) (hrollout_dirac beliefCalibrationURMDP θ _ _ (hpol2 θ ψ))
  have hK12 : K₁.prod K₂ =
      Channel.ofDet (fun p : Bool × Bool => (traj (p.1 == !p.2), traj (!p.2))) := by
    ext ⟨θ, ψ⟩ ⟨ξ₁, ξ₂⟩
    simp only [Channel.prod_apply, hK1, hK2, Channel.ofDet_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hjoint_inj :
      Function.Injective (fun p : Bool × Bool => (traj (p.1 == !p.2), traj (!p.2))) := by
    intro ⟨θ₁, ψ₁⟩ ⟨θ₂, ψ₂⟩ h
    have h1 := htraj_inj (Prod.mk.inj h).1
    have h2 := htraj_inj (Prod.mk.inj h).2
    cases θ₁ <;> cases ψ₁ <;> cases θ₂ <;> cases ψ₂ <;> simp_all
  -- 3. Individual confounding and zero marginal mutual informations.
  have hconf1 : K₁.Confounded := ⟨true, false, false, true, by decide, by rw [hK1]; rfl⟩
  have hconf2 : K₂.Confounded := ⟨false, true, false, false, by decide, by rw [hK2]; rfl⟩
  have hI1_theta_zero : mutualInfo μ (K₁.marginalizePsi ν) = 0 := by
    have hconst : K₁.marginalizePsi ν =
        ⟨fun _ => ProbDist.mix (1 / 2) (by norm_num) (by norm_num)
          (ProbDist.dirac (traj false)) (ProbDist.dirac (traj true))⟩ := by
      ext θ ξ
      simp only [Channel.marginalizePsi_apply, hK1, Channel.ofDet_apply, Fintype.sum_bool,
        ProbDist.mix_apply, ProbDist.dirac_apply, ν, ProbDist.uniform_apply, Fintype.card_bool,
        Nat.cast_ofNat]
      cases θ
      · change (2 : ℝ)⁻¹ * (if ξ = traj true then 1 else 0) +
            (2 : ℝ)⁻¹ * (if ξ = traj false then 1 else 0) = _
        ring
      · change (2 : ℝ)⁻¹ * (if ξ = traj false then 1 else 0) +
            (2 : ℝ)⁻¹ * (if ξ = traj true then 1 else 0) = _
        ring
    rw [hconst]
    exact mutualInfo_const_eq_zero μ _
  have hI1_psi_zero : mutualInfo ν (K₁.marginalizeTheta μ) = 0 := by
    have hconst : K₁.marginalizeTheta μ =
        ⟨fun _ => ProbDist.mix (1 / 2) (by norm_num) (by norm_num)
          (ProbDist.dirac (traj false)) (ProbDist.dirac (traj true))⟩ := by
      ext ψ ξ
      simp only [Channel.marginalizeTheta_apply, hK1, Channel.ofDet_apply, Fintype.sum_bool,
        ProbDist.mix_apply, ProbDist.dirac_apply, μ, ProbDist.uniform_apply, Fintype.card_bool,
        Nat.cast_ofNat]
      cases ψ
      · change (2 : ℝ)⁻¹ * (if ξ = traj true then 1 else 0) +
            (2 : ℝ)⁻¹ * (if ξ = traj false then 1 else 0) = _
        ring
      · change (2 : ℝ)⁻¹ * (if ξ = traj false then 1 else 0) +
            (2 : ℝ)⁻¹ * (if ξ = traj true then 1 else 0) = _
        ring
    rw [hconst]
    exact mutualInfo_const_eq_zero ν _
  have hI2_theta_zero : mutualInfo μ (K₂.marginalizePsi ν) = 0 := by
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
  -- 4. Joint identifiability, joint mutual information, and zero-confounding reward extraction.
  have hid12 : (K₁.prod K₂).Identifiable := by
    rw [hK12]
    exact (Channel.identifiable_ofDet_iff _).mpr hjoint_inj
  have hI_joint : mutualInfo (μ.prod ν) (K₁.prod K₂) = 2 * Real.log 2 := by
    rw [hK12, mutualInfo_ofDet_injective _ hjoint_inj]
    have hprod_unif : μ.prod ν = ProbDist.uniform := by
      ext ⟨θ, ψ⟩
      simp only [ProbDist.prod_apply, μ, ν, ProbDist.uniform_apply, Fintype.card_prod,
        Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
      norm_num
    rw [hprod_unif, entropy_uniform]
    simp only [Fintype.card_prod, Fintype.card_bool, show (2 * 2 : ℕ) = 2 ^ 2 by rfl, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]
  have hI_reward_12 : mutualInfo μ ((K₁.prod K₂).marginalizePsi ν) = Real.log 2 := by
    have hpsi_full : mutualInfo ν ((K₁.prod K₂).marginalizeTheta μ) = entropy ν := by
      apply le_antisymm (mutualInfo_le_entropy_prior _ _)
      have hdom : ((K₁.prod K₂).marginalizeTheta μ).BlackwellDominates
          (Channel.ofDet (R := ℝ) (fun ψ : Bool => traj (!ψ))) := by
        refine ⟨Channel.ofDet Prod.snd, ?_⟩
        ext ψ ξ₂
        simp only [Channel.comp_apply, Channel.marginalizeTheta_apply, Channel.prod_apply,
          Channel.ofDet_apply, Fintype.sum_prod_type]
        calc ∑ ξ₁, ∑ y₂, (∑ θ, μ θ * (K₁ (θ, ψ) ξ₁ * K₂ (θ, ψ) y₂)) *
                (if ξ₂ = y₂ then 1 else 0)
            = ∑ ξ₁, (∑ θ, μ θ * (K₁ (θ, ψ) ξ₁ * K₂ (θ, ψ) ξ₂)) := by
              refine Finset.sum_congr rfl fun ξ₁ _ => ?_
              rw [Finset.sum_eq_single ξ₂]
              · simp
              · intro y₂ _ hy; simp [Ne.symm hy]
              · intro h; exact absurd (Finset.mem_univ ξ₂) h
          _ = ∑ θ, μ θ * (K₂ (θ, ψ) ξ₂ * ∑ ξ₁, K₁ (θ, ψ) ξ₁) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun θ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ξ₁ _ => by ring
          _ = if ξ₂ = traj (!ψ) then 1 else 0 := by
              simp_rw [(K₁ _).sum_eq_one, mul_one, hK2, Channel.ofDet_apply]
              rw [← Finset.sum_mul Finset.univ μ.prob (if ξ₂ = traj (!ψ) then 1 else 0),
                μ.sum_eq_one, one_mul]
      have h1 := mutualInfo_le_of_blackwellDominates ν hdom
      have hinj_psi : Function.Injective (fun ψ : Bool => traj (!ψ)) := fun ψ₁ ψ₂ h => by
        have := htraj_inj h; cases ψ₁ <;> cases ψ₂ <;> simp_all
      rw [mutualInfo_ofDet_injective ν hinj_psi] at h1
      exact h1
    have hcond_full : condMutualInfoGivenPsi μ ν (K₁.prod K₂) = Real.log 2 := by
      unfold condMutualInfoGivenPsi
      have hslice : ∀ ψ : Bool, mutualInfo μ ((K₁.prod K₂).slicePsi ψ) = Real.log 2 := by
        intro ψ
        have hch : (K₁.prod K₂).slicePsi ψ =
            Channel.ofDet (fun θ : Bool => (traj (θ == !ψ), traj (!ψ))) := by
          ext θ y; simp [hK12]
        have hinj : Function.Injective (fun θ : Bool => (traj (θ == !ψ), traj (!ψ))) :=
          fun θ₁ θ₂ h => by
            have := htraj_inj (Prod.mk.inj h).1
            cases θ₁ <;> cases θ₂ <;> cases ψ <;> simp_all
        rw [hch, mutualInfo_ofDet_injective μ hinj]
        simpa [μ] using entropy_uniform (α := Bool)
      simp_rw [hslice, ← Finset.sum_mul, ν.sum_eq_one, one_mul]
    rw [confounding_gap_eq_zero_of_psi_extracted μ ν (K₁.prod K₂) hpsi_full, hcond_full]
  exact ⟨hconf1, hconf2, hI1_theta_zero, hI1_psi_zero, hI2_theta_zero,
    hid12, hI_joint, hI_reward_12⟩

end FalseBeliefConfounding

end Rati.Irrationality
