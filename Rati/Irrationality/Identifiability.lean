/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Biases
import Rati.Irrationality.Quantilization
import Rati.Learning.Information

/-!
# Reward Identifiability, Potential-Based Reward Shaping (PBRS), and STARC Regret Bounds

Formalizes the algebraic and information-theoretic structure of reward identifiability under
rational and irrational Bellman planners:

## Main definitions & results

1. **Potential-Based Reward Shaping (PBRS) & Shift-Equivariance (`ℝ`-free core + `ℝ` fixed point)**:
   * `MDP.pbrs`, `MDP.scaleReward`: potential-based reward shaping `r'(s,a,s') = r + γ Φ(s') - Φ(s)`
     and positive reward scaling `c * r`.
   * `ChanceShiftEquiv`, `AggShiftEquiv`, `PolicyShiftInv`: modular shift-equivariance and
     shift-invariance predicates, verified for standard expectation, `finMax`, `argmaxPolicy`,
     `boltzPolicy`, `boltzBackup`, `softMaxBackup`, `quantilizePolicy`, `quantilizeValue`,
     `entropicChanceEval`, and static belief warps.
   * `qVal_pbrs`, `bellmanOp_pbrs`, `valueIter_pbrs`, `horizonPolicy_pbrs`, `fixedPointVal_pbrs`,
     and `fixedPointPolicy_pbrs`: general PBRS value-shift and policy-invariance theorems,
     instantiated for `BellmanSpec.rational`, `withSoftBackup`, `withNaiveBoltzmann`,
     `withQuantilizer`, `withNaiveQuantilizer`, and finite-horizon `withBoltzmann`.
2. **Myopic Irrationality Breaks PBRS Invariance (`myopic_breaks_pbrs_invariance`)**:
   * Explicit finite URMDP `pbrsExampleU` on `Bool` (`γ = 1/2`) whose two reward hypotheses
     `θ = false` and `θ = true` are exact PBRS transforms of each other via `pbrsExamplePhi`.
   * Every PBRS-invariant fixed-point planner at discount `γ` assigns identical policies and yields
     `mutualInfo ProbDist.uniform K = 0` (both at the action-channel and trajectory-channel levels).
   * A myopic planner (`withMyopicDiscount 0`) selects distinct deterministic actions for `false`
     and `true`, achieving `mutualInfo ProbDist.uniform K_myopic = Real.log 2 > 0`.
3. **Exact Policy Evaluation, Downstream Regret, and STARC / PBRS-Quotiented Regret Bounds**:
   * `MDP.policyEval`, `MDP.policyEval_isLipschitz` (`ℝ`-free), `MDP.policyVal`,
     `MDP.policyVal_eq_policyEval`, `MDP.policyVal_unique`, `MDP.optVal`, `MDP.optPolicy`,
     `MDP.policyVal_le_optVal`, `MDP.policyVal_optPolicy_eq`, `MDP.policyRegret`,
     `MDP.policyRegret_nonneg`.
   * Exact invariance and scaling: `MDP.policyVal_pbrs`, `MDP.policyRegret_pbrs`,
     `MDP.policyVal_scaleReward`, `MDP.policyRegret_scaleReward`.
   * Perturbation and STARC regret bounds: `MDP.abs_policyVal_sub_le`, `MDP.policyRegret_opt_le`,
     and `MDP.policyRegret_opt_le_of_pbrs_scale_close`.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ## Part 1: Potential-Based Reward Shaping (PBRS) & Shift-Equivariance -/

namespace MDP

variable {S A R : Type*} [Fintype S] [Field R] [LinearOrder R]

/-- Potential-based reward shaping (Ng, Harada, & Russell 1999):
replaces `r(s, a, s')` by `r(s, a, s') + γ * Φ(s') - Φ(s)` while keeping dynamics and `γ`. -/
def pbrs (M : MDP S A R) (Φ : S → R) : MDP S A R :=
  { M with reward := fun s a s' => M.reward s a s' + M.gamma * Φ s' - Φ s }

/-- Scale all transition rewards of an MDP by a scalar `c : R`. -/
def scaleReward (M : MDP S A R) (c : R) : MDP S A R :=
  { M with reward := fun s a s' => c * M.reward s a s' }

@[simp]
lemma pbrs_trans (M : MDP S A R) (Φ : S → R) : (M.pbrs Φ).trans = M.trans := rfl

@[simp]
lemma pbrs_gamma (M : MDP S A R) (Φ : S → R) : (M.pbrs Φ).gamma = M.gamma := rfl

@[simp]
lemma pbrs_reward (M : MDP S A R) (Φ : S → R) (s : S) (a : A) (s' : S) :
    (M.pbrs Φ).reward s a s' = M.reward s a s' + M.gamma * Φ s' - Φ s := rfl

@[simp]
lemma scaleReward_trans (M : MDP S A R) (c : R) : (M.scaleReward c).trans = M.trans := rfl

@[simp]
lemma scaleReward_gamma (M : MDP S A R) (c : R) : (M.scaleReward c).gamma = M.gamma := rfl

@[simp]
lemma scaleReward_reward (M : MDP S A R) (c : R) (s : S) (a : A) (s' : S) :
    (M.scaleReward c).reward s a s' = c * M.reward s a s' := rfl

end MDP

section ShiftPredicates

variable {S A R : Type*} [Fintype S] [Fintype A] [Field R] [LinearOrder R]

/-- A chance evaluator is shift-equivariant if adding a constant `c` to continuation payoffs
shifts the evaluated value by `c`. -/
def ChanceShiftEquiv (eval : ProbDist S R → (S → R) → R) : Prop :=
  ∀ d u c, eval d (fun s => u s + c) = eval d u + c

/-- An action-value aggregator is shift-equivariant if adding a constant `c` to every action value
shifts the aggregate value by `c`. -/
def AggShiftEquiv (agg : (A → R) → R) : Prop :=
  ∀ q c, agg (fun a => q a + c) = agg q + c

/-- A policy extraction head is shift-invariant if adding a constant `c` to every action value
leaves the extracted policy distribution unchanged. -/
def PolicyShiftInv (head : (A → R) → ProbDist A R) : Prop :=
  ∀ q c, head (fun a => q a + c) = head q

lemma expect_shiftEquiv : ChanceShiftEquiv (S := S) (R := R) (fun d u => d.expect u) := by
  intro d u c
  dsimp only
  rw [ProbDist.expect_add, ProbDist.expect_const]

lemma staticBeliefWarp_shiftEquiv (W : ProbDist S R → ProbDist S R)
    {eval : ProbDist S R → (S → R) → R} (h : ChanceShiftEquiv eval) :
    ChanceShiftEquiv (fun d u => eval (W d) u) :=
  fun d u c => h (W d) u c

/-- Any shift-invariant choice rule induces a shift-equivariant sophisticated backup aggregator. -/
lemma choiceRule_shiftEquiv {head : (A → R) → ProbDist A R} (h : PolicyShiftInv head) :
    AggShiftEquiv (fun q => (head q).expect q) := by
  intro q c
  dsimp only
  rw [h q c, ProbDist.expect_add, ProbDist.expect_const]

section OrderedShift

variable [IsStrictOrderedRing R]

lemma finMax_shiftEquiv [Nonempty A] : AggShiftEquiv (A := A) (R := R) finMax :=
  fun q c => finMax_add_const q c

lemma argmaxPolicy_shiftInv [DecidableEq A] [Nonempty A] :
    PolicyShiftInv (A := A) (R := R) BellmanSpec.argmaxPolicy := by
  intro q c
  have hset : BellmanSpec.argmaxSet (fun a => q a + c) = BellmanSpec.argmaxSet q := by
    ext a
    simp only [BellmanSpec.argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and,
      finMax_add_const, add_left_inj]
  ext a
  simp only [BellmanSpec.argmaxPolicy, ProbDist.uniformOn_apply, hset]

lemma quantilizePolicy_shiftInv [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    PolicyShiftInv (A := A) (R := R) (quantilizePolicy base q hq0 hq1) := by
  intro f c
  have hfun : (fun a => f a + c) = fun a => 1 * f a + c := by funext a; rw [one_mul]
  rw [hfun]
  exact quantilizePolicy_affine_inv base q hq0 hq1 f zero_lt_one c

lemma quantilizeValue_shiftEquiv [Nonempty A] (base : ProbDist A R) (q : R)
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    AggShiftEquiv (A := A) (R := R) (quantilizeValue base q hq0 hq1) :=
  choiceRule_shiftEquiv (quantilizePolicy_shiftInv base q hq0 hq1)

end OrderedShift

section RealShift

lemma boltzPolicy_shiftInv [Nonempty A] (β : ℝ) :
    PolicyShiftInv (A := A) (boltzPolicy β) :=
  fun q c => boltzPolicy_shift β q c

lemma boltzBackup_shiftEquiv [Nonempty A] (β : ℝ) :
    AggShiftEquiv (A := A) (boltzBackup β) :=
  choiceRule_shiftEquiv (boltzPolicy_shiftInv β)

lemma softMaxBackup_shiftEquiv [Nonempty A] {β : ℝ} (hβ : β ≠ 0) :
    AggShiftEquiv (A := A) (softMaxBackup β) := by
  intro q c
  unfold softMaxBackup
  have hsum_pos : 0 < ∑ a : A, Real.exp (β * q a) :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  have hfactor : ∑ a : A, Real.exp (β * (q a + c)) =
      (∑ a : A, Real.exp (β * q a)) * Real.exp (β * c) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_add, Real.exp_add]
  rw [hfactor, Real.log_mul (ne_of_gt hsum_pos) (ne_of_gt (Real.exp_pos (β * c))),
    Real.log_exp]
  field_simp [hβ]

lemma entropicChanceEval_shiftEquiv (ω : ℝ) :
    ChanceShiftEquiv (S := S) (entropicChanceEval ω) := by
  intro P u c
  unfold entropicChanceEval
  split_ifs with hω
  · exact expect_shiftEquiv P u c
  · have hpos : 0 < P.expect (fun s => Real.exp (ω * u s)) := by
      rcases exists_prob_pos P with ⟨s₀, hs₀⟩
      exact lt_of_lt_of_le (mul_pos hs₀ (Real.exp_pos _))
        (Finset.single_le_sum
          (fun s _ => mul_nonneg (P.nonneg s) (le_of_lt (Real.exp_pos _)))
          (Finset.mem_univ s₀))
    have hfactor : P.expect (fun s => Real.exp (ω * (u s + c))) =
        P.expect (fun s => Real.exp (ω * u s)) * Real.exp (ω * c) := by
      rw [← P.expect_mul_const]
      refine P.expect_congr fun s => ?_
      rw [mul_add, Real.exp_add]
    rw [hfactor, Real.log_mul (ne_of_gt hpos) (ne_of_gt (Real.exp_pos (ω * c))), Real.log_exp]
    field_simp [hω]

end RealShift

end ShiftPredicates

section GeneralPBRS

variable {S A R : Type*} [Fintype S] [Fintype A] [Field R] [LinearOrder R]

/-- **General `ℝ`-free PBRS Q-Value Shift**:
under identity reward perception, standard `r + γ v` discounting, and shift-equivariant chance
evaluation, shifting `V` by `-Φ` on `M.pbrs Φ` shifts `Q(s, a)` by `-Φ(s)`. -/
theorem qVal_pbrs (spec : BellmanSpec S A R) (M : MDP S A R) (Φ V : S → R)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v)
    (hchance : ChanceShiftEquiv spec.chanceEval) (s : S) (a : A) :
    spec.qVal (M.pbrs Φ) (fun s' => V s' - Φ s') s a = spec.qVal M V s a - Φ s := by
  simp only [BellmanSpec.qVal, MDP.pbrs_trans, MDP.pbrs_reward, hrew, hcomb, id_eq]
  have hfun : (fun s' => M.reward s a s' + M.gamma * Φ s' - Φ s + M.gamma * (V s' - Φ s')) =
      fun s' => (M.reward s a s' + M.gamma * V s') + (-Φ s) := by
    funext s'
    ring
  rw [hfun, hchance, ← sub_eq_add_neg]

/-- **General `ℝ`-free PBRS Bellman Operator Shift**:
adding shift-equivariance of `backupAgg` yields `T_{M.pbrs Φ} (V - Φ) s = T_M V s - Φ s`. -/
theorem bellmanOp_pbrs (spec : BellmanSpec S A R) (M : MDP S A R) (Φ V : S → R)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v)
    (hchance : ChanceShiftEquiv spec.chanceEval)
    (hagg : AggShiftEquiv spec.backupAgg) (s : S) :
    spec.bellmanOp (M.pbrs Φ) (fun s' => V s' - Φ s') s = spec.bellmanOp M V s - Φ s := by
  simp only [BellmanSpec.bellmanOp]
  have hq : spec.qVal (M.pbrs Φ) (fun s' => V s' - Φ s') s =
      fun a => spec.qVal M V s a + (-Φ s) := by
    funext a
    rw [qVal_pbrs spec M Φ V hrew hcomb hchance s a, sub_eq_add_neg]
  rw [hq, hagg, ← sub_eq_add_neg]

/-- **General `ℝ`-free Finite-Horizon Value-Iteration PBRS Shift** (Wiewiora's initialization
equivalence): `h`-step value iteration on `M.pbrs Φ` from `V₀ - Φ` equals `valueIter M V₀ h - Φ`.
Notice this requires no monotonicity or contractivity (so it applies to `withBoltzmann`). -/
theorem valueIter_pbrs (spec : BellmanSpec S A R) (M : MDP S A R) (Φ V₀ : S → R)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v)
    (hchance : ChanceShiftEquiv spec.chanceEval)
    (hagg : AggShiftEquiv spec.backupAgg) :
    ∀ h : ℕ, spec.valueIter (M.pbrs Φ) (fun s => V₀ s - Φ s) h =
      fun s => spec.valueIter M V₀ h s - Φ s
  | 0 => rfl
  | h + 1 => by
      funext s
      simp only [BellmanSpec.valueIter, Function.iterate_succ_apply']
      change spec.bellmanOp (M.pbrs Φ) (spec.valueIter (M.pbrs Φ) (fun s => V₀ s - Φ s) h) s =
        spec.bellmanOp M (spec.valueIter M V₀ h) s - Φ s
      rw [valueIter_pbrs spec M Φ V₀ hrew hcomb hchance hagg h]
      exact bellmanOp_pbrs spec M Φ (spec.valueIter M V₀ h) hrew hcomb hchance hagg s

/-- **General `ℝ`-free Finite-Horizon Policy PBRS Invariance**:
for any shift-equivariant/shift-invariant `BellmanSpec` (including non-contractive `withBoltzmann`),
`h`-step `horizonPolicy` on `M.pbrs Φ` from `V₀ - Φ` equals `horizonPolicy` on `M` from `V₀`. -/
theorem horizonPolicy_pbrs (spec : BellmanSpec S A R) (M : MDP S A R) (Φ V₀ : S → R) (h : ℕ)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v)
    (hchance : ChanceShiftEquiv spec.chanceEval)
    (hagg : AggShiftEquiv spec.backupAgg)
    (hpol : PolicyShiftInv spec.policyHead) :
    spec.horizonPolicy (M.pbrs Φ) (fun s => V₀ s - Φ s) h = spec.horizonPolicy M V₀ h := by
  funext s
  simp only [BellmanSpec.horizonPolicy, BellmanSpec.extractPolicy]
  rw [valueIter_pbrs spec M Φ V₀ hrew hcomb hchance hagg h]
  have hq : spec.qVal (M.pbrs Φ) (fun s' => spec.valueIter M V₀ h s' - Φ s') s =
      fun a => spec.qVal M (spec.valueIter M V₀ h) s a + (-Φ s) := by
    funext a
    rw [qVal_pbrs spec M Φ (spec.valueIter M V₀ h) hrew hcomb hchance s a, sub_eq_add_neg]
  rw [hq, hpol]

/-- **General Fixed-Point PBRS Value Shift** (over `ℝ`):
for any contractive, shift-equivariant `BellmanSpec`, the unique fixed-point value function on
`M.pbrs Φ` is `V*_M - Φ`. -/
theorem fixedPointVal_pbrs [Nonempty S] [Nonempty A]
    {L : ℝ} {spec : BellmanSpec S A ℝ}
    (hL : spec.IsLipschitz L) (hL_lt : L < 1)
    (M : MDP S A ℝ) (Φ : S → ℝ)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v)
    (hchance : ChanceShiftEquiv spec.chanceEval)
    (hagg : AggShiftEquiv spec.backupAgg) (s : S) :
    spec.fixedPointVal hL hL_lt (M.pbrs Φ) s = spec.fixedPointVal hL hL_lt M s - Φ s := by
  set V := spec.fixedPointVal hL hL_lt M
  have hfix : spec.bellmanOp (M.pbrs Φ) (fun x => V x - Φ x) = fun x => V x - Φ x := by
    funext x
    rw [bellmanOp_pbrs spec M Φ V hrew hcomb hchance hagg x,
      congrFun (spec.bellmanOp_fixedPointVal hL hL_lt M) x]
  have huniq := spec.fixedPointVal_unique hL hL_lt (M.pbrs Φ) hfix
  exact (congrFun huniq s).symm

/-- **General Fixed-Point PBRS Policy Invariance** (over `ℝ`):
for any contractive `BellmanSpec` with shift-equivariant backup and shift-invariant policy head,
PBRS leaves the unique stationary fixed-point policy completely unchanged. -/
theorem fixedPointPolicy_pbrs [Nonempty S] [Nonempty A]
    {L : ℝ} {spec : BellmanSpec S A ℝ}
    (hL : spec.IsLipschitz L) (hL_lt : L < 1)
    (M : MDP S A ℝ) (Φ : S → ℝ)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + M.gamma * v)
    (hchance : ChanceShiftEquiv spec.chanceEval)
    (hagg : AggShiftEquiv spec.backupAgg)
    (hpol : PolicyShiftInv spec.policyHead) :
    spec.fixedPointPolicy hL hL_lt (M.pbrs Φ) = spec.fixedPointPolicy hL hL_lt M := by
  funext s
  simp only [BellmanSpec.fixedPointPolicy, BellmanSpec.extractPolicy]
  have hV : spec.fixedPointVal hL hL_lt (M.pbrs Φ) =
      fun x => spec.fixedPointVal hL hL_lt M x - Φ x := by
    funext x
    exact fixedPointVal_pbrs hL hL_lt M Φ hrew hcomb hchance hagg x
  rw [hV]
  have hq : spec.qVal (M.pbrs Φ) (fun x => spec.fixedPointVal hL hL_lt M x - Φ x) s =
      fun a => spec.qVal M (spec.fixedPointVal hL hL_lt M) s a + (-Φ s) := by
    funext a
    rw [qVal_pbrs spec M Φ (spec.fixedPointVal hL hL_lt M) hrew hcomb hchance s a, sub_eq_add_neg]
  rw [hq, hpol]

end GeneralPBRS

/-! ### Concrete PBRS Instantiations Across Rational & Irrational Planners -/

section PBRSInstances

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

theorem rational_fixedPointVal_pbrs [DecidableEq A] (M : MDP S A ℝ) (Φ : S → ℝ) (s : S) :
    (BellmanSpec.rational M.gamma).fixedPointVal
        (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one (M.pbrs Φ) s =
      (BellmanSpec.rational M.gamma).fixedPointVal
        (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one M s - Φ s :=
  fixedPointVal_pbrs _ M.gamma_lt_one M Φ rfl rfl expect_shiftEquiv finMax_shiftEquiv s

theorem rational_fixedPointPolicy_pbrs [DecidableEq A] (M : MDP S A ℝ) (Φ : S → ℝ) :
    (BellmanSpec.rational M.gamma).fixedPointPolicy
        (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one (M.pbrs Φ) =
      (BellmanSpec.rational M.gamma).fixedPointPolicy
        (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one M :=
  fixedPointPolicy_pbrs _ M.gamma_lt_one M Φ rfl rfl
    expect_shiftEquiv finMax_shiftEquiv argmaxPolicy_shiftInv

theorem softBackup_fixedPointVal_pbrs [DecidableEq A] {β : ℝ} (hβ : 0 < β)
    (M : MDP S A ℝ) (Φ : S → ℝ) (s : S) :
    (withSoftBackup β (BellmanSpec.rational M.gamma)).fixedPointVal
        (withSoftBackup_isLipschitz hβ (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one (M.pbrs Φ) s =
      (withSoftBackup β (BellmanSpec.rational M.gamma)).fixedPointVal
        (withSoftBackup_isLipschitz hβ (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one M s - Φ s :=
  fixedPointVal_pbrs _ M.gamma_lt_one M Φ rfl rfl
    expect_shiftEquiv (softMaxBackup_shiftEquiv (ne_of_gt hβ)) s

theorem softBackup_fixedPointPolicy_pbrs [DecidableEq A] {β : ℝ} (hβ : 0 < β)
    (M : MDP S A ℝ) (Φ : S → ℝ) :
    (withSoftBackup β (BellmanSpec.rational M.gamma)).fixedPointPolicy
        (withSoftBackup_isLipschitz hβ (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one (M.pbrs Φ) =
      (withSoftBackup β (BellmanSpec.rational M.gamma)).fixedPointPolicy
        (withSoftBackup_isLipschitz hβ (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one M :=
  fixedPointPolicy_pbrs _ M.gamma_lt_one M Φ rfl rfl
    expect_shiftEquiv (softMaxBackup_shiftEquiv (ne_of_gt hβ)) (boltzPolicy_shiftInv β)

theorem naiveBoltzmann_fixedPointVal_pbrs [DecidableEq A] (β : ℝ)
    (M : MDP S A ℝ) (Φ : S → ℝ) (s : S) :
    (withNaiveBoltzmann β (BellmanSpec.rational M.gamma)).fixedPointVal
        (BellmanSpec.withExecutionPolicy_isLipschitz _
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one (M.pbrs Φ) s =
      (withNaiveBoltzmann β (BellmanSpec.rational M.gamma)).fixedPointVal
        (BellmanSpec.withExecutionPolicy_isLipschitz _
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one M s - Φ s :=
  fixedPointVal_pbrs _ M.gamma_lt_one M Φ rfl rfl expect_shiftEquiv finMax_shiftEquiv s

theorem naiveBoltzmann_fixedPointPolicy_pbrs [DecidableEq A] (β : ℝ)
    (M : MDP S A ℝ) (Φ : S → ℝ) :
    (withNaiveBoltzmann β (BellmanSpec.rational M.gamma)).fixedPointPolicy
        (BellmanSpec.withExecutionPolicy_isLipschitz _
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one (M.pbrs Φ) =
      (withNaiveBoltzmann β (BellmanSpec.rational M.gamma)).fixedPointPolicy
        (BellmanSpec.withExecutionPolicy_isLipschitz _
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one M :=
  fixedPointPolicy_pbrs _ M.gamma_lt_one M Φ rfl rfl
    expect_shiftEquiv finMax_shiftEquiv (boltzPolicy_shiftInv β)

theorem quantilizer_fixedPointVal_pbrs [DecidableEq A]
    (base : ProbDist A ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (M : MDP S A ℝ) (Φ : S → ℝ) (s : S) :
    (withQuantilizer base q hq0 hq1 (BellmanSpec.rational M.gamma)).fixedPointVal
        (withQuantilizer_isLipschitz base q hq0 hq1
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one (M.pbrs Φ) s =
      (withQuantilizer base q hq0 hq1 (BellmanSpec.rational M.gamma)).fixedPointVal
        (withQuantilizer_isLipschitz base q hq0 hq1
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one M s - Φ s :=
  fixedPointVal_pbrs _ M.gamma_lt_one M Φ rfl rfl
    expect_shiftEquiv (quantilizeValue_shiftEquiv base q hq0 hq1) s

theorem quantilizer_fixedPointPolicy_pbrs [DecidableEq A]
    (base : ProbDist A ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (M : MDP S A ℝ) (Φ : S → ℝ) :
    (withQuantilizer base q hq0 hq1 (BellmanSpec.rational M.gamma)).fixedPointPolicy
        (withQuantilizer_isLipschitz base q hq0 hq1
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one (M.pbrs Φ) =
      (withQuantilizer base q hq0 hq1 (BellmanSpec.rational M.gamma)).fixedPointPolicy
        (withQuantilizer_isLipschitz base q hq0 hq1
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one M :=
  fixedPointPolicy_pbrs _ M.gamma_lt_one M Φ rfl rfl
    expect_shiftEquiv
    (quantilizeValue_shiftEquiv base q hq0 hq1)
    (quantilizePolicy_shiftInv base q hq0 hq1)

theorem naiveQuantilizer_fixedPointVal_pbrs [DecidableEq A]
    (base : ProbDist A ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (M : MDP S A ℝ) (Φ : S → ℝ) (s : S) :
    (withNaiveQuantilizer base q hq0 hq1 (BellmanSpec.rational M.gamma)).fixedPointVal
        (BellmanSpec.withExecutionPolicy_isLipschitz _
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one (M.pbrs Φ) s =
      (withNaiveQuantilizer base q hq0 hq1 (BellmanSpec.rational M.gamma)).fixedPointVal
        (BellmanSpec.withExecutionPolicy_isLipschitz _
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one M s - Φ s :=
  fixedPointVal_pbrs _ M.gamma_lt_one M Φ rfl rfl expect_shiftEquiv finMax_shiftEquiv s

theorem naiveQuantilizer_fixedPointPolicy_pbrs [DecidableEq A]
    (base : ProbDist A ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (M : MDP S A ℝ) (Φ : S → ℝ) :
    (withNaiveQuantilizer base q hq0 hq1 (BellmanSpec.rational M.gamma)).fixedPointPolicy
        (BellmanSpec.withExecutionPolicy_isLipschitz _
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one (M.pbrs Φ) =
      (withNaiveQuantilizer base q hq0 hq1 (BellmanSpec.rational M.gamma)).fixedPointPolicy
        (BellmanSpec.withExecutionPolicy_isLipschitz _
          (BellmanSpec.rational_isLipschitz M.gamma_nonneg))
        M.gamma_lt_one M :=
  fixedPointPolicy_pbrs _ M.gamma_lt_one M Φ rfl rfl
    expect_shiftEquiv finMax_shiftEquiv (quantilizePolicy_shiftInv base q hq0 hq1)

omit [Nonempty S] in
/-- Finite-horizon PBRS policy invariance for sophisticated `withBoltzmann β` (which is
non-contractive in infinite horizon, yet shift-equivariant at every horizon `h`). -/
theorem boltzmann_horizonPolicy_pbrs [DecidableEq A] (β : ℝ)
    (M : MDP S A ℝ) (Φ V₀ : S → ℝ) (h : ℕ) :
    (withBoltzmann β (BellmanSpec.rational M.gamma)).horizonPolicy
        (M.pbrs Φ) (fun s => V₀ s - Φ s) h =
      (withBoltzmann β (BellmanSpec.rational M.gamma)).horizonPolicy M V₀ h :=
  horizonPolicy_pbrs _ M Φ V₀ h rfl rfl
    expect_shiftEquiv (boltzBackup_shiftEquiv β) (boltzPolicy_shiftInv β)

end PBRSInstances

/-! ## Part 2: Myopic Irrationality Breaks PBRS Invariance -/

section MyopicBreaksPBRS

/-- Single-state action observation channel `θ ↦ d θ s₀` induced by a planner `d`. -/
def actionChannel {S A Θ R : Type*} [Fintype A] [Field R] [LinearOrder R]
    (d : Planner S A Θ R) (s₀ : S) : Channel Θ A R :=
  ⟨fun θ => d θ s₀⟩

/-- Potential function `Φ(false) = 0`, `Φ(true) = 4` used to separate myopic and rational planners
under exact PBRS equivalence at discount `γ = 1/2`. -/
def pbrsExamplePhi : Bool → ℝ :=
  fun s => if s then 4 else 0

/-- Explicit finite URMDP on `S = Bool`, `A = Bool`, `Θ = Bool` with `γ = 1/2` and uniform prior,
where action `a` deterministically moves to state `a` and `θ = true` is the exact PBRS transform
of `θ = false` by `pbrsExamplePhi`. -/
noncomputable def pbrsExampleU : URMDP Bool Bool Bool ℝ where
  trans _ a := ProbDist.dirac a
  reward θ s _ s' :=
    if θ then (if s' then 0 else 1) + (1 / 2 : ℝ) * pbrsExamplePhi s' - pbrsExamplePhi s
    else if s' then 0 else 1
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  prior := ProbDist.uniform

/-- The two reward hypotheses of `pbrsExampleU` are exact PBRS transforms of each other. -/
lemma pbrsExampleU_toMDP_true :
    pbrsExampleU.toMDP true = (pbrsExampleU.toMDP false).pbrs pbrsExamplePhi := rfl

private lemma mutualInfo_bool_eq_zero_of_eq {Y : Type*} [Fintype Y]
    (prior : ProbDist Bool ℝ) (K : Channel Bool Y ℝ) (heq : K false = K true) :
    mutualInfo prior K = 0 := by
  have hconst : K = ⟨fun _ => K false⟩ := by
    ext θ y
    cases θ
    · rfl
    · exact congrArg (fun d => d y) heq.symm
  rw [hconst]
  exact mutualInfo_const_eq_zero prior (K false)

/-- Under ANY contractive PBRS-invariant fixed-point planner at `γ = 1/2`, the two hypotheses of
`pbrsExampleU` produce identical policies and zero mutual information at both the action-channel
and finite-horizon trajectory-channel levels. -/
theorem pbrsExample_pbrsInvariant_mutualInfo_eq_zero
    {L : ℝ} {spec : BellmanSpec Bool Bool ℝ}
    (hL : spec.IsLipschitz L) (hL_lt : L < 1)
    (hrew : spec.rewardMap = id)
    (hcomb : spec.combine = fun r v => r + pbrsExampleU.gamma * v)
    (hchance : ChanceShiftEquiv spec.chanceEval)
    (hagg : AggShiftEquiv spec.backupAgg)
    (hpol : PolicyShiftInv spec.policyHead) :
    let d := spec.fixedPointPlanner hL hL_lt pbrsExampleU
    d false = d true ∧
      (∀ s₀ : Bool, mutualInfo ProbDist.uniform (actionChannel d s₀) = 0) ∧
      (∀ (T : ℕ) (init : ProbDist Bool ℝ),
        mutualInfo ProbDist.uniform (pbrsExampleU.trajectoryChannel d T init) = 0) := by
  intro d
  have hpol_eq : d false = d true := by
    change spec.fixedPointPolicy hL hL_lt (pbrsExampleU.toMDP false) =
      spec.fixedPointPolicy hL hL_lt (pbrsExampleU.toMDP true)
    rw [pbrsExampleU_toMDP_true]
    exact (fixedPointPolicy_pbrs hL hL_lt (pbrsExampleU.toMDP false) pbrsExamplePhi
      hrew hcomb hchance hagg hpol).symm
  refine ⟨hpol_eq, ?_, ?_⟩
  · intro s₀
    exact mutualInfo_bool_eq_zero_of_eq ProbDist.uniform (actionChannel d s₀)
      (congrFun hpol_eq s₀)
  · intro T init
    refine mutualInfo_bool_eq_zero_of_eq ProbDist.uniform
      (pbrsExampleU.trajectoryChannel d T init) ?_
    change (pbrsExampleU.toMDP false).rolloutDist (d false) T init =
      (pbrsExampleU.toMDP true).rolloutDist (d true) T init
    rw [hpol_eq]
    exact URMDP.rolloutDist_trans_congr (pbrsExampleU.toMDP false) (pbrsExampleU.toMDP true)
      rfl (d true) T init

/-- Myopic (`γ' = 0`) Bellman specification on `Bool × Bool`. -/
noncomputable def pbrsExampleMyopicSpec : BellmanSpec Bool Bool ℝ :=
  BellmanSpec.withMyopicDiscount 0 (BellmanSpec.rational pbrsExampleU.gamma)

lemma pbrsExampleMyopicSpec_isLipschitz : pbrsExampleMyopicSpec.IsLipschitz 0 :=
  BellmanSpec.withMyopicDiscount_isLipschitz le_rfl
    (BellmanSpec.rational_isLipschitz pbrsExampleU.gamma_nonneg)

/-- On `pbrsExampleU`, the myopic (`γ' = 0`) planner selects deterministic action `θ` in every
state `s`, completely separating `θ = false` from `θ = true`. -/
lemma pbrsExample_myopic_policy (θ s : Bool) :
    pbrsExampleMyopicSpec.fixedPointPlanner
        pbrsExampleMyopicSpec_isLipschitz zero_lt_one pbrsExampleU θ s =
      ProbDist.dirac θ := by
  change BellmanSpec.argmaxPolicy
      (pbrsExampleMyopicSpec.qVal (pbrsExampleU.toMDP θ)
        (pbrsExampleMyopicSpec.fixedPointVal pbrsExampleMyopicSpec_isLipschitz zero_lt_one
          (pbrsExampleU.toMDP θ)) s) =
    ProbDist.dirac θ
  refine BellmanSpec.argmaxPolicy_unique _ θ fun a ha => ?_
  simp only [pbrsExampleMyopicSpec, BellmanSpec.qVal, BellmanSpec.withMyopicDiscount,
    BellmanSpec.withCombine, BellmanSpec.rational, id_eq, zero_mul, add_zero, URMDP.toMDP,
    pbrsExampleU, ProbDist.expect_dirac]
  cases θ <;> cases a <;> cases s <;> simp_all [pbrsExamplePhi] <;> norm_num

private lemma bind_map_eq {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ProbDist α R) (f : α → β) (k : β → ProbDist γ R) :
    (p.map f).bind k = p.bind (fun a => k (f a)) := by
  ext c
  simp only [ProbDist.bind_apply, ProbDist.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

private lemma bind_const_eq {α β R : Type*} [Fintype α] [Fintype β]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ProbDist α R) (q : ProbDist β R) :
    p.bind (fun _ => q) = q := by
  ext b
  simp [ProbDist.bind_apply, ← Finset.sum_mul, p.sum_eq_one]

/-- Under the myopic (`γ' = 0`) planner, the single-state action channel and every nonempty
trajectory channel achieve full mutual information `Real.log 2 > 0`. -/
theorem pbrsExample_myopic_mutualInfo_eq_log_two :
    let d := pbrsExampleMyopicSpec.fixedPointPlanner
      pbrsExampleMyopicSpec_isLipschitz zero_lt_one pbrsExampleU
    (∀ s₀ : Bool, mutualInfo ProbDist.uniform (actionChannel d s₀) = Real.log 2) ∧
      (∀ (T : ℕ) (init : ProbDist Bool ℝ),
        mutualInfo ProbDist.uniform (pbrsExampleU.trajectoryChannel d (T + 1) init) = Real.log 2) ∧
      0 < Real.log 2 := by
  intro d
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hent : entropy (ProbDist.uniform (α := Bool) (R := ℝ)) = Real.log 2 := by
    rw [entropy_uniform]
    norm_num
  have hmi_id : mutualInfo (ProbDist.uniform (α := Bool) (R := ℝ))
      (Channel.ofDet (R := ℝ) (id : Bool → Bool)) = Real.log 2 := by
    rw [mutualInfo_ofDet_injective _ Function.injective_id, hent]
  refine ⟨?_, ?_, hlog2_pos⟩
  · intro s₀
    have hch : actionChannel d s₀ = Channel.ofDet (R := ℝ) (id : Bool → Bool) := by
      ext θ a
      exact congrArg (fun p => p a) (pbrsExample_myopic_policy θ s₀)
    rw [hch, hmi_id]
  · intro T init
    let proj : (Fin (T + 1) → Bool × Bool) → Bool := fun ξ => (ξ 0).2
    let G : Channel (Fin (T + 1) → Bool × Bool) Bool ℝ := Channel.ofDet proj
    have hcomp : G.comp (pbrsExampleU.trajectoryChannel d (T + 1) init) =
        Channel.ofDet (R := ℝ) (id : Bool → Bool) := by
      ext θ b
      have hdist : ((pbrsExampleU.toMDP θ).rolloutDist (d θ) (T + 1) init).bind G.kernel =
          ProbDist.dirac θ := by
        simp only [MDP.rolloutDist, G, Channel.ofDet]
        rw [ProbDist.bind_assoc]
        have hinner : ∀ s : Bool,
            ((d θ s).bind fun a =>
              ((pbrsExampleU.toMDP θ).rolloutDist (d θ) T ((pbrsExampleU.toMDP θ).trans s a)).map
                (MDP.consTraj (s, a))).bind (fun ξ => ProbDist.dirac (proj ξ)) =
              ProbDist.dirac θ := by
          intro s
          rw [ProbDist.bind_assoc]
          have hstep : ∀ a : Bool,
              (((pbrsExampleU.toMDP θ).rolloutDist (d θ) T
                  ((pbrsExampleU.toMDP θ).trans s a)).map (MDP.consTraj (s, a))).bind
                (fun ξ => ProbDist.dirac (proj ξ)) = ProbDist.dirac a := by
            intro a
            rw [bind_map_eq]
            exact bind_const_eq _ (ProbDist.dirac a)
          simp_rw [hstep, ProbDist.bind_dirac]
          exact pbrsExample_myopic_policy θ s
        simp_rw [hinner]
        exact bind_const_eq init (ProbDist.dirac θ)
      exact congrArg (fun p => p b) hdist
    have hge : Real.log 2 ≤
        mutualInfo ProbDist.uniform (pbrsExampleU.trajectoryChannel d (T + 1) init) := by
      rw [← hmi_id, ← hcomp]
      exact mutualInfo_comp_le ProbDist.uniform _ G
    have hle : mutualInfo ProbDist.uniform (pbrsExampleU.trajectoryChannel d (T + 1) init) ≤
        Real.log 2 := by
      rw [← hent]
      exact mutualInfo_le_entropy_prior _ _
    linarith

/-- **Myopic Irrationality Breaks PBRS Invariance**:
There exists a finite URMDP (`pbrsExampleU`) whose two reward hypotheses are exact PBRS transforms
of each other (`U.toMDP true = (U.toMDP false).pbrs Φ`) such that:
1. Every PBRS-invariant fixed-point planner at discount `γ` (including rational, naive Boltzmann,
   Soft-Q/LogSumExp, and sophisticated/naive quantilizers) produces identical policies for `false`
   and `true`, giving `mutualInfo ProbDist.uniform K = 0`.
2. A myopic planner (`withMyopicDiscount 0`) separates `false` and `true` with distinct
   deterministic actions, yielding `mutualInfo ProbDist.uniform K_myopic = Real.log 2 > 0`. -/
theorem myopic_breaks_pbrs_invariance (s₀ : Bool) :
    pbrsExampleU.toMDP true = (pbrsExampleU.toMDP false).pbrs pbrsExamplePhi ∧
    -- Every PBRS-invariant fixed-point planner has 0 mutual information:
    (∀ {L : ℝ} (spec : BellmanSpec Bool Bool ℝ) (hL : spec.IsLipschitz L) (hL_lt : L < 1),
      spec.rewardMap = id →
      spec.combine = (fun r v => r + pbrsExampleU.gamma * v) →
      ChanceShiftEquiv spec.chanceEval →
      AggShiftEquiv spec.backupAgg →
      PolicyShiftInv spec.policyHead →
      let K := actionChannel (spec.fixedPointPlanner hL hL_lt pbrsExampleU) s₀
      K false = K true ∧ mutualInfo ProbDist.uniform K = 0) ∧
    -- Concrete rational planner:
    (mutualInfo ProbDist.uniform
        (actionChannel
          ((BellmanSpec.rational pbrsExampleU.gamma).fixedPointPlanner
            (BellmanSpec.rational_isLipschitz pbrsExampleU.gamma_nonneg)
            pbrsExampleU.gamma_lt_one pbrsExampleU) s₀) = 0) ∧
    -- Concrete naive Boltzmann planner (for every β):
    (∀ β : ℝ, mutualInfo ProbDist.uniform
        (actionChannel
          ((withNaiveBoltzmann β (BellmanSpec.rational pbrsExampleU.gamma)).fixedPointPlanner
            (BellmanSpec.withExecutionPolicy_isLipschitz _
              (BellmanSpec.rational_isLipschitz pbrsExampleU.gamma_nonneg))
            pbrsExampleU.gamma_lt_one pbrsExampleU) s₀) = 0) ∧
    -- Concrete Soft-Q / LogSumExp planner (for every β > 0):
    (∀ (β : ℝ) (hβ : 0 < β), mutualInfo ProbDist.uniform
        (actionChannel
          ((withSoftBackup β (BellmanSpec.rational pbrsExampleU.gamma)).fixedPointPlanner
            (withSoftBackup_isLipschitz hβ
              (BellmanSpec.rational_isLipschitz pbrsExampleU.gamma_nonneg))
            pbrsExampleU.gamma_lt_one pbrsExampleU) s₀) = 0) ∧
    -- Concrete sophisticated quantilizer planner (for every base, q ∈ (0, 1]):
    (∀ (base : ProbDist Bool ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1),
      mutualInfo ProbDist.uniform
        (actionChannel
          ((withQuantilizer base q hq0 hq1
              (BellmanSpec.rational pbrsExampleU.gamma)).fixedPointPlanner
            (withQuantilizer_isLipschitz base q hq0 hq1
              (BellmanSpec.rational_isLipschitz pbrsExampleU.gamma_nonneg))
            pbrsExampleU.gamma_lt_one pbrsExampleU) s₀) = 0) ∧
    -- Myopic (`γ' = 0`) planner breaks PBRS invariance with full `log 2 > 0` mutual information:
    (let d_myopic := pbrsExampleMyopicSpec.fixedPointPlanner
        pbrsExampleMyopicSpec_isLipschitz zero_lt_one pbrsExampleU;
      d_myopic false s₀ = ProbDist.dirac false ∧
      d_myopic true s₀ = ProbDist.dirac true ∧
      mutualInfo ProbDist.uniform (actionChannel d_myopic s₀) = Real.log 2 ∧
      0 < mutualInfo ProbDist.uniform (actionChannel d_myopic s₀)) := by
  refine ⟨pbrsExampleU_toMDP_true, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L spec hL hL_lt hrew hcomb hchance hagg hpol
    have hres := pbrsExample_pbrsInvariant_mutualInfo_eq_zero hL hL_lt hrew hcomb hchance hagg hpol
    exact ⟨congrFun hres.1 s₀, hres.2.1 s₀⟩
  · exact (pbrsExample_pbrsInvariant_mutualInfo_eq_zero _ pbrsExampleU.gamma_lt_one
      rfl rfl expect_shiftEquiv (finMax_shiftEquiv (A := Bool) (R := ℝ))
      argmaxPolicy_shiftInv).2.1 s₀
  · intro β
    exact (pbrsExample_pbrsInvariant_mutualInfo_eq_zero _ pbrsExampleU.gamma_lt_one
      rfl rfl expect_shiftEquiv (finMax_shiftEquiv (A := Bool) (R := ℝ))
      (boltzPolicy_shiftInv β)).2.1 s₀
  · intro β hβ
    exact (pbrsExample_pbrsInvariant_mutualInfo_eq_zero _ pbrsExampleU.gamma_lt_one
      rfl rfl expect_shiftEquiv (softMaxBackup_shiftEquiv (ne_of_gt hβ))
      (boltzPolicy_shiftInv β)).2.1 s₀
  · intro base q hq0 hq1
    exact (pbrsExample_pbrsInvariant_mutualInfo_eq_zero _ pbrsExampleU.gamma_lt_one
      rfl rfl expect_shiftEquiv (quantilizeValue_shiftEquiv base q hq0 hq1)
      (quantilizePolicy_shiftInv base q hq0 hq1)).2.1 s₀
  · have hmyo := pbrsExample_myopic_mutualInfo_eq_log_two
    refine ⟨pbrsExample_myopic_policy false s₀, pbrsExample_myopic_policy true s₀, hmyo.1 s₀, ?_⟩
    rw [hmyo.1 s₀]
    exact hmyo.2.2

end MyopicBreaksPBRS

/-! ## Part 3: Exact Policy Evaluation, Downstream Regret, & STARC/PBRS-Quotiented Regret Bounds -/

namespace MDP

section PolicyEvalAlgebra

variable {S A R : Type*} [Fintype S] [Fintype A] [Field R] [LinearOrder R]

/-- One-step policy evaluation Bellman operator `(T_π V)(s)`. -/
def policyEval (M : MDP S A R) (π : Policy S A R) (V : S → R) (s : S) : R :=
  (π s).expect (fun a => (M.trans s a).expect (fun s' => M.reward s a s' + M.gamma * V s'))

lemma policyEval_eq_policyEvalStep (M : MDP S A R) (π : Policy S A R) :
    M.policyEval π = M.policyEvalStep π := rfl

lemma policyEval_pbrs (M : MDP S A R) (Φ : S → R) (π : Policy S A R) (V : S → R) (s : S) :
    (M.pbrs Φ).policyEval π (fun s' => V s' - Φ s') s = M.policyEval π V s - Φ s := by
  unfold policyEval
  have hinner : ∀ a : A,
      ((M.pbrs Φ).trans s a).expect
        (fun s' => (M.pbrs Φ).reward s a s' + (M.pbrs Φ).gamma * (V s' - Φ s')) =
      (M.trans s a).expect (fun s' => M.reward s a s' + M.gamma * V s') - Φ s := by
    intro a
    simp only [pbrs_trans, pbrs_reward, pbrs_gamma]
    have hfun : (fun s' => M.reward s a s' + M.gamma * Φ s' - Φ s + M.gamma * (V s' - Φ s')) =
        fun s' => (M.reward s a s' + M.gamma * V s') - Φ s := by
      funext s'
      ring
    rw [hfun, ProbDist.expect_sub, ProbDist.expect_const]
  simp_rw [hinner]
  rw [ProbDist.expect_sub, ProbDist.expect_const]

lemma policyEval_scaleReward (M : MDP S A R) (c : R) (π : Policy S A R) (V : S → R) (s : S) :
    (M.scaleReward c).policyEval π (fun s' => c * V s') s = c * M.policyEval π V s := by
  unfold policyEval
  rw [← ProbDist.expect_const_mul]
  refine (π s).expect_congr fun a => ?_
  simp only [scaleReward_trans, scaleReward_reward, scaleReward_gamma]
  rw [← ProbDist.expect_const_mul]
  refine (M.trans s a).expect_congr fun s' => by ring

section OrderedPolicyEval

variable [IsStrictOrderedRing R]

private lemma abs_expect_le {α : Type*} [Fintype α]
    (p : ProbDist α R) (f : α → R) {B : R} (hB : ∀ a, |f a| ≤ B) :
    |p.expect f| ≤ B := by
  calc |∑ a : α, p a * f a|
      ≤ ∑ a : α, |p a * f a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, p a * |f a| :=
        Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg (p.nonneg a)]
    _ ≤ ∑ a : α, p a * B :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hB a) (p.nonneg a)
    _ = B := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

lemma policyEval_mono (M : MDP S A R) (π : Policy S A R)
    {V₁ V₂ : S → R} (hV : ∀ s, V₁ s ≤ V₂ s) (s : S) :
    M.policyEval π V₁ s ≤ M.policyEval π V₂ s :=
  (π s).expect_mono fun a =>
    (M.trans s a).expect_mono fun s' =>
      add_le_add_right (mul_le_mul_of_nonneg_left (hV s') M.gamma_nonneg) _

/-- **`ℝ`-free `M.gamma`-Lipschitz bound** for the policy evaluation operator `T_π` in `ℓ_∞`. -/
theorem policyEval_isLipschitz [Nonempty S] (M : MDP S A R) (π : Policy S A R)
    (V₁ V₂ : S → R) (s : S) :
    |M.policyEval π V₁ s - M.policyEval π V₂ s| ≤
      M.gamma * finMax (fun s' => |V₁ s' - V₂ s'|) := by
  have hdiff : M.policyEval π V₁ s - M.policyEval π V₂ s =
      M.gamma * (π s).expect (fun a => (M.trans s a).expect (fun s' => V₁ s' - V₂ s')) := by
    unfold policyEval
    rw [← ProbDist.expect_sub, ← ProbDist.expect_const_mul]
    refine (π s).expect_congr fun a => ?_
    rw [← ProbDist.expect_sub, ← ProbDist.expect_const_mul]
    refine (M.trans s a).expect_congr fun s' => by ring
  rw [hdiff, abs_mul, abs_of_nonneg M.gamma_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ M.gamma_nonneg
  refine abs_expect_le (π s) _ fun a => ?_
  exact abs_expect_le (M.trans s a) _ fun s' => le_finMax (fun x => |V₁ x - V₂ x|) s'

end OrderedPolicyEval

end PolicyEvalAlgebra

section RealPolicyValAndRegret

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]

/-- Over `ℝ`, `M.policyEval π` is a `ContractingWith M.gamma` map on `S → ℝ`. -/
theorem policyEval_contractingWith (M : MDP S A ℝ) (π : Policy S A ℝ) :
    ContractingWith ⟨M.gamma, M.gamma_nonneg⟩ (M.policyEval π) := by
  refine ⟨by exact_mod_cast M.gamma_lt_one, LipschitzWith.of_dist_le_mul fun V₁ V₂ => ?_⟩
  rw [BellmanSpec.pi_dist_eq_finMax, BellmanSpec.pi_dist_eq_finMax]
  exact finMax_le_iff.mpr fun s => M.policyEval_isLipschitz π V₁ V₂ s

/-- Unique discounted policy value function `V^π_M` via Banach's contraction mapping theorem. -/
noncomputable def policyVal (M : MDP S A ℝ) (π : Policy S A ℝ) : S → ℝ :=
  (M.policyEval_contractingWith π).fixedPoint (M.policyEval π)

theorem policyVal_eq_policyEval (M : MDP S A ℝ) (π : Policy S A ℝ) :
    M.policyEval π (M.policyVal π) = M.policyVal π :=
  (M.policyEval_contractingWith π).fixedPoint_isFixedPt

theorem policyVal_unique (M : MDP S A ℝ) (π : Policy S A ℝ) {V : S → ℝ}
    (hfix : M.policyEval π V = V) :
    V = M.policyVal π :=
  (M.policyEval_contractingWith π).fixedPoint_unique hfix

/-- Optimal value function `V*_M` (unique fixed point of the rational Bellman operator). -/
noncomputable def optVal [DecidableEq A] [Nonempty A] (M : MDP S A ℝ) : S → ℝ :=
  (BellmanSpec.rational M.gamma).fixedPointVal
    (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one M

/-- Canonical optimal stationary policy `π*_M` extracted from `M.optVal`. -/
noncomputable def optPolicy [DecidableEq A] [Nonempty A] (M : MDP S A ℝ) : Policy S A ℝ :=
  (BellmanSpec.rational M.gamma).fixedPointPolicy
    (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one M

/-- Every stationary policy `π` has value bounded above by the optimal Bellman value `V*_M`. -/
theorem policyVal_le_optVal [DecidableEq A] [Nonempty A] (M : MDP S A ℝ) (π : Policy S A ℝ)
    (s : S) :
    M.policyVal π s ≤ M.optVal s := by
  set Vπ := M.policyVal π
  set Vstar := M.optVal
  set D := finMax (fun x => Vπ x - Vstar x)
  have hstep : ∀ x : S, Vπ x - Vstar x ≤ M.gamma * D := by
    intro x
    have hVπ : Vπ x ≤ (BellmanSpec.rational M.gamma).bellmanOp M Vπ x := by
      have hfix : Vπ x = M.policyEval π Vπ x := (congrFun (M.policyVal_eq_policyEval π) x).symm
      rw [hfix]
      exact (π x).expect_le_finMax _
    have hVstar : (BellmanSpec.rational M.gamma).bellmanOp M Vstar x = Vstar x :=
      congrFun ((BellmanSpec.rational M.gamma).bellmanOp_fixedPointVal
        (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one M) x
    calc Vπ x - Vstar x
        ≤ (BellmanSpec.rational M.gamma).bellmanOp M Vπ x -
            (BellmanSpec.rational M.gamma).bellmanOp M Vstar x := by linarith
      _ ≤ finMax (fun a => (BellmanSpec.rational M.gamma).qVal M Vπ x a -
            (BellmanSpec.rational M.gamma).qVal M Vstar x a) :=
          (finMax_sub_finMax_bounds _ _).2
      _ ≤ M.gamma * D := by
          refine finMax_le_iff.mpr fun a => ?_
          have hq : (BellmanSpec.rational M.gamma).qVal M Vπ x a -
              (BellmanSpec.rational M.gamma).qVal M Vstar x a =
              M.gamma * (M.trans x a).expect (fun s' => Vπ s' - Vstar s') := by
            simp only [BellmanSpec.qVal, BellmanSpec.rational, id_eq]
            rw [← ProbDist.expect_sub, ← ProbDist.expect_const_mul]
            refine (M.trans x a).expect_congr fun s' => by ring
          rw [hq]
          refine mul_le_mul_of_nonneg_left ?_ M.gamma_nonneg
          calc (M.trans x a).expect (fun s' => Vπ s' - Vstar s')
              ≤ (M.trans x a).expect (fun _ => D) :=
                (M.trans x a).expect_mono fun s' => le_finMax (fun y => Vπ y - Vstar y) s'
            _ = D := (M.trans x a).expect_const D
  have hD : D ≤ M.gamma * D := finMax_le_iff.mpr hstep
  have hD_nonpos : D ≤ 0 := by nlinarith [M.gamma_lt_one]
  have hle : Vπ s - Vstar s ≤ 0 := le_trans (le_finMax (fun y => Vπ y - Vstar y) s) hD_nonpos
  linarith

/-- The canonical optimal policy `M.optPolicy` attains `M.optVal` at every state. -/
theorem policyVal_optPolicy_eq [DecidableEq A] [Nonempty A] (M : MDP S A ℝ) :
    M.policyVal M.optPolicy = M.optVal := by
  symm
  refine M.policyVal_unique M.optPolicy ?_
  funext s
  have hstep : M.policyEval M.optPolicy M.optVal s =
      (BellmanSpec.rational M.gamma).bellmanOp M M.optVal s := by
    change (BellmanSpec.argmaxPolicy ((BellmanSpec.rational M.gamma).qVal M M.optVal s)).expect
        ((BellmanSpec.rational M.gamma).qVal M M.optVal s) =
      finMax ((BellmanSpec.rational M.gamma).qVal M M.optVal s)
    exact BellmanSpec.expect_argmaxPolicy _
  rw [hstep]
  exact congrFun ((BellmanSpec.rational M.gamma).bellmanOp_fixedPointVal
    (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one M) s

/-- Suboptimality / downstream policy regret `V*_M(s) - V^π_M(s)` of policy `π` in state `s`. -/
noncomputable def policyRegret [DecidableEq A] [Nonempty A] (M : MDP S A ℝ)
    (π : Policy S A ℝ) (s : S) : ℝ :=
  M.optVal s - M.policyVal π s

theorem policyRegret_nonneg [DecidableEq A] [Nonempty A] (M : MDP S A ℝ)
    (π : Policy S A ℝ) (s : S) :
    0 ≤ M.policyRegret π s :=
  sub_nonneg.mpr (M.policyVal_le_optVal π s)

@[simp]
theorem policyRegret_optPolicy [DecidableEq A] [Nonempty A] (M : MDP S A ℝ) (s : S) :
    M.policyRegret M.optPolicy s = 0 := by
  simp [policyRegret, M.policyVal_optPolicy_eq]

/-- **Exact PBRS Policy-Value Shift**: for every stationary policy `π`, potential-based shaping
shifts `V^π(s)` by `-Φ(s)`. -/
theorem policyVal_pbrs (M : MDP S A ℝ) (Φ : S → ℝ) (π : Policy S A ℝ) (s : S) :
    (M.pbrs Φ).policyVal π s = M.policyVal π s - Φ s := by
  have hfix : (M.pbrs Φ).policyEval π (fun x => M.policyVal π x - Φ x) =
      fun x => M.policyVal π x - Φ x := by
    funext x
    rw [M.policyEval_pbrs Φ π (M.policyVal π) x, congrFun (M.policyVal_eq_policyEval π) x]
  exact (congrFun ((M.pbrs Φ).policyVal_unique π hfix) s).symm

theorem optVal_pbrs [DecidableEq A] [Nonempty A] (M : MDP S A ℝ) (Φ : S → ℝ) (s : S) :
    (M.pbrs Φ).optVal s = M.optVal s - Φ s :=
  rational_fixedPointVal_pbrs M Φ s

/-- **PBRS Preserves Exact Downstream Regret**: for every policy `π` and potential `Φ`,
regret under `M.pbrs Φ` equals true regret under `M`. -/
theorem policyRegret_pbrs [DecidableEq A] [Nonempty A] (M : MDP S A ℝ) (Φ : S → ℝ)
    (π : Policy S A ℝ) (s : S) :
    (M.pbrs Φ).policyRegret π s = M.policyRegret π s := by
  simp only [policyRegret, M.optVal_pbrs Φ s, M.policyVal_pbrs Φ π s]
  ring

/-- **Exact Scaling of Policy Value**: scaling all rewards by any `c : ℝ` scales `V^π` by `c`. -/
theorem policyVal_scaleReward (M : MDP S A ℝ) (c : ℝ) (π : Policy S A ℝ) (s : S) :
    (M.scaleReward c).policyVal π s = c * M.policyVal π s := by
  have hfix : (M.scaleReward c).policyEval π (fun x => c * M.policyVal π x) =
      fun x => c * M.policyVal π x := by
    funext x
    rw [M.policyEval_scaleReward c π (M.policyVal π) x, congrFun (M.policyVal_eq_policyEval π) x]
  exact (congrFun ((M.scaleReward c).policyVal_unique π hfix) s).symm

/-- Nonnegative reward scaling scales the optimal value function `V*_M` by `c`. -/
theorem optVal_scaleReward [DecidableEq A] [Nonempty A] (M : MDP S A ℝ) {c : ℝ} (hc : 0 ≤ c)
    (s : S) :
    (M.scaleReward c).optVal s = c * M.optVal s := by
  have hfix : (BellmanSpec.rational M.gamma).bellmanOp (M.scaleReward c)
      (fun x => c * M.optVal x) = fun x => c * M.optVal x := by
    funext x
    have hq : (BellmanSpec.rational M.gamma).qVal (M.scaleReward c)
        (fun y => c * M.optVal y) x =
        fun a => c * (BellmanSpec.rational M.gamma).qVal M M.optVal x a := by
      funext a
      simp only [BellmanSpec.qVal, BellmanSpec.rational, id_eq, scaleReward_trans,
        scaleReward_reward]
      rw [← ProbDist.expect_const_mul]
      refine (M.trans x a).expect_congr fun s' => by ring
    change finMax ((BellmanSpec.rational M.gamma).qVal (M.scaleReward c)
        (fun y => c * M.optVal y) x) = c * M.optVal x
    rw [hq, finMax_mul_nonneg hc]
    exact congrArg (c * ·)
      (congrFun ((BellmanSpec.rational M.gamma).bellmanOp_fixedPointVal
        (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one M) x)
  exact (congrFun ((BellmanSpec.rational M.gamma).fixedPointVal_unique
    (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one (M.scaleReward c) hfix) s).symm

/-- Nonnegative reward scaling scales policy regret linearly by `c`. -/
theorem policyRegret_scaleReward [DecidableEq A] [Nonempty A] (M : MDP S A ℝ) {c : ℝ}
    (hc : 0 ≤ c) (π : Policy S A ℝ) (s : S) :
    (M.scaleReward c).policyRegret π s = c * M.policyRegret π s := by
  simp only [policyRegret, M.optVal_scaleReward hc s, M.policyVal_scaleReward c π s]
  ring

/-- **Reward Perturbation Bound**: if two MDPs share dynamics and discount factor and differ in
reward by at most `ε` everywhere, then their policy values differ by at most `ε / (1 - γ)` for
every policy `π` and state `s`. -/
theorem abs_policyVal_sub_le (M₁ M₂ : MDP S A ℝ)
    (htrans : M₁.trans = M₂.trans) (hgamma : M₁.gamma = M₂.gamma)
    {ε : ℝ} (hrew : ∀ s a s', |M₁.reward s a s' - M₂.reward s a s'| ≤ ε)
    (π : Policy S A ℝ) (s : S) :
    |M₁.policyVal π s - M₂.policyVal π s| ≤ ε / (1 - M₁.gamma) := by
  set V₁ := M₁.policyVal π
  set V₂ := M₂.policyVal π
  set D := finMax (fun x => |V₁ x - V₂ x|)
  have hstep : ∀ x : S, |V₁ x - V₂ x| ≤ ε + M₁.gamma * D := by
    intro x
    have hfix1 : V₁ x = M₁.policyEval π V₁ x := (congrFun (M₁.policyVal_eq_policyEval π) x).symm
    have hfix2 : V₂ x = M₂.policyEval π V₂ x := (congrFun (M₂.policyVal_eq_policyEval π) x).symm
    rw [hfix1, hfix2]
    unfold policyEval
    rw [← ProbDist.expect_sub]
    refine abs_expect_le (π x) _ fun a => ?_
    rw [← htrans, ← hgamma, ← ProbDist.expect_sub]
    refine abs_expect_le (M₁.trans x a) _ fun s' => ?_
    have hEq : (M₁.reward x a s' + M₁.gamma * V₁ s') - (M₂.reward x a s' + M₁.gamma * V₂ s') =
        (M₁.reward x a s' - M₂.reward x a s') + M₁.gamma * (V₁ s' - V₂ s') := by ring
    rw [hEq]
    calc |(M₁.reward x a s' - M₂.reward x a s') + M₁.gamma * (V₁ s' - V₂ s')|
        ≤ |M₁.reward x a s' - M₂.reward x a s'| + |M₁.gamma * (V₁ s' - V₂ s')| :=
          abs_add_le _ _
      _ = |M₁.reward x a s' - M₂.reward x a s'| + M₁.gamma * |V₁ s' - V₂ s'| := by
          rw [abs_mul, abs_of_nonneg M₁.gamma_nonneg]
      _ ≤ ε + M₁.gamma * D :=
          add_le_add (hrew x a s')
            (mul_le_mul_of_nonneg_left (le_finMax (fun y => |V₁ y - V₂ y|) s') M₁.gamma_nonneg)
  have hD : D ≤ ε + M₁.gamma * D := finMax_le_iff.mpr hstep
  have hpos : 0 < 1 - M₁.gamma := sub_pos.mpr M₁.gamma_lt_one
  have hD_le : D ≤ ε / (1 - M₁.gamma) := by
    rw [le_div_iff₀ hpos]
    linarith
  exact le_trans (le_finMax (fun y => |V₁ y - V₂ y|) s) hD_le

/-- General regret transfer bound under `ℓ_∞` reward error `ε`: for EVERY policy `π`,
`Regret_M(π, s) ≤ Regret_{M_hat}(π, s) + 2 ε / (1 - γ)`. -/
theorem policyRegret_le_add_of_reward_close [DecidableEq A] [Nonempty A]
    (M M_hat : MDP S A ℝ)
    (htrans : M.trans = M_hat.trans) (hgamma : M.gamma = M_hat.gamma)
    {ε : ℝ} (hrew : ∀ s a s', |M.reward s a s' - M_hat.reward s a s'| ≤ ε)
    (π : Policy S A ℝ) (s : S) :
    M.policyRegret π s ≤ M_hat.policyRegret π s + 2 * ε / (1 - M.gamma) := by
  have h1 : M.policyVal M.optPolicy s - M_hat.policyVal M.optPolicy s ≤ ε / (1 - M.gamma) :=
    le_trans (le_abs_self _) (M.abs_policyVal_sub_le M_hat htrans hgamma hrew M.optPolicy s)
  have h2 : M_hat.policyVal M.optPolicy s ≤ M_hat.optVal s :=
    M_hat.policyVal_le_optVal M.optPolicy s
  have h3 : M_hat.policyVal π s - M.policyVal π s ≤ ε / (1 - M.gamma) := by
    have habs := M.abs_policyVal_sub_le M_hat htrans hgamma hrew π s
    rw [abs_sub_comm] at habs
    exact le_trans (le_abs_self _) habs
  have hopt : M.policyVal M.optPolicy s = M.optVal s := congrFun M.policyVal_optPolicy_eq s
  unfold policyRegret
  have hdiv : 2 * ε / (1 - M.gamma) = ε / (1 - M.gamma) + ε / (1 - M.gamma) := by ring
  linarith

/-- **Downstream Policy Regret from Reward Error**:
if `π_hat` is optimal for an estimated MDP `M_hat` within `ε` of `M` in `ℓ_∞` reward error,
then its true regret under `M` is at most `2 * ε / (1 - M.gamma)`. -/
theorem policyRegret_opt_le [DecidableEq A] [Nonempty A]
    (M M_hat : MDP S A ℝ)
    (htrans : M.trans = M_hat.trans) (hgamma : M.gamma = M_hat.gamma)
    {ε : ℝ} (hrew : ∀ s a s', |M.reward s a s' - M_hat.reward s a s'| ≤ ε)
    {π_hat : Policy S A ℝ} {s : S} (hopt : M_hat.policyVal π_hat s = M_hat.optVal s) :
    M.policyRegret π_hat s ≤ 2 * ε / (1 - M.gamma) := by
  have h := M.policyRegret_le_add_of_reward_close M_hat htrans hgamma hrew π_hat s
  have hzero : M_hat.policyRegret π_hat s = 0 := by simp [policyRegret, hopt]
  linarith

/-- General PBRS- and scale-quotiented regret transfer bound for arbitrary policies `π`. -/
theorem policyRegret_le_of_pbrs_scale_close [DecidableEq A] [Nonempty A]
    (M M_hat : MDP S A ℝ)
    (htrans : M.trans = M_hat.trans) (hgamma : M.gamma = M_hat.gamma)
    (Φ : S → ℝ) {c ε : ℝ} (hc : 0 < c)
    (hrew : ∀ s a s', |M_hat.reward s a s' - c * ((M.pbrs Φ).reward s a s')| ≤ ε)
    (π : Policy S A ℝ) (s : S) :
    M.policyRegret π s ≤ M_hat.policyRegret π s / c + 2 * ε / (c * (1 - M.gamma)) := by
  set M' := (M.pbrs Φ).scaleReward c
  have hrew' : ∀ x a x', |M'.reward x a x' - M_hat.reward x a x'| ≤ ε := by
    intro x a x'
    rw [abs_sub_comm]
    exact hrew x a x'
  have hbound : M'.policyRegret π s ≤ M_hat.policyRegret π s + 2 * ε / (1 - M.gamma) :=
    M'.policyRegret_le_add_of_reward_close M_hat htrans hgamma hrew' π s
  have hreg : M'.policyRegret π s = c * M.policyRegret π s := by
    rw [MDP.policyRegret_scaleReward (M.pbrs Φ) (le_of_lt hc) π s, M.policyRegret_pbrs Φ π s]
  rw [hreg] at hbound
  have hdiv := div_le_div_of_nonneg_right hbound (le_of_lt hc)
  have hL : c * M.policyRegret π s / c = M.policyRegret π s := by field_simp [ne_of_gt hc]
  have hR : (M_hat.policyRegret π s + 2 * ε / (1 - M.gamma)) / c =
      M_hat.policyRegret π s / c + 2 * ε / (c * (1 - M.gamma)) := by
    have h1g : 1 - M.gamma ≠ 0 := ne_of_gt (sub_pos.mpr M.gamma_lt_one)
    field_simp [ne_of_gt hc, h1g]
  linarith

/-- **STARC / PBRS-Quotiented Regret Bound**:
if an inferred reward `M_hat` approximates ANY positive rescaling `c > 0` of ANY potential-based
shaping `M.pbrs Φ` of the true reward within `ε` in `ℓ_∞`, then any optimal policy `π_hat` for
`M_hat` achieves true regret at most `2 * ε / (c * (1 - M.gamma))`. -/
theorem policyRegret_opt_le_of_pbrs_scale_close [DecidableEq A] [Nonempty A]
    (M M_hat : MDP S A ℝ)
    (htrans : M.trans = M_hat.trans) (hgamma : M.gamma = M_hat.gamma)
    (Φ : S → ℝ) {c ε : ℝ} (hc : 0 < c)
    (hrew : ∀ s a s', |M_hat.reward s a s' - c * ((M.pbrs Φ).reward s a s')| ≤ ε)
    {π_hat : Policy S A ℝ} {s : S} (hopt : M_hat.policyVal π_hat s = M_hat.optVal s) :
    M.policyRegret π_hat s ≤ 2 * ε / (c * (1 - M.gamma)) := by
  have h := M.policyRegret_le_of_pbrs_scale_close M_hat htrans hgamma Φ hc hrew π_hat s
  have hzero : M_hat.policyRegret π_hat s = 0 := by simp [policyRegret, hopt]
  rw [hzero, zero_div, zero_add] at h
  exact h

end RealPolicyValAndRegret

end MDP

end Rati.Irrationality
