/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Extraction

/-!
# Robust Reward Inference: No-Free-Lunch, Bayesian Model Averaging, and Smoothness

Information-theoretic foundations for robust reward inference under unknown or misspecified
irrationality / planning models (`ψ ∈ Ψ`), strictly independent of `Rati/Irrationality/`:

## Main definitions & results

1. **Armstrong & Mindermann (2018) Universal No-Free-Lunch / Indistinguishability**:
   * `evalChannel`: unrestricted planner space `Ψ := Θ → ProbDist Y R` with
     `evalChannel (θ, ψ) = ψ θ`.
   * `armstrong_mindermann_universal_realization`, `armstrong_mindermann_universal_confounding`,
     `armstrong_mindermann_swap_confounding`, `evalChannel_confounded` (`ℝ`-free).
   * `UniformExplanation`: clean measure-preserving equivariance condition under which biases can
     mimic any reward transformation with equal prior weight.
   * `nfl_marginalizePsi_eq`, `nfl_marginalizePsi_const`, `nfl_posterior_eq_prior` (`ℝ`-free),
     and `nfl_mutualInfo_eq_zero` (over `ℝ`).
   * Concrete non-vacuous finite witness `xorChannel` (`Θ = Ψ = Y = Bool`), where marginalized
     mutual information vanishes (`0`) while the known-`ψ` oracle recovers full entropy `H(μ)`.
2. **Exact Channel-KL Misspecification Identity & Upper Bound**:
   * `expectedLogLoss_sub_condEntropy_eq_channelKL_sub_marginalKL`:
     `LogLoss(K_hat ‖ K) - H(Θ | Y_K) = ∑ θ, μ(θ) D_KL(K θ ‖ K_hat θ) - D_KL(P_Y ‖ P̂_Y)`.
   * `expectedLogLoss_le_condEntropy_add_channelKL`:
     `LogLoss(K_hat ‖ K) ≤ H(Θ | Y_K) + ∑ θ, μ(θ) D_KL(K θ ‖ K_hat θ)`.
   * `expectedLogLoss_iid_le_condEntropy_add_mul_channelKL`: linear-in-`T` bound for fixed
     misspecified channels over `T` i.i.d. observations.
3. **Bayesian Model Averaging (BMA) Robustness Theorems** (Shah et al. 2019 / Chan et al.):
   * Average-case guarantees: `bma_never_worse_than_prior`, `bma_excess_over_oracle_eq`,
     and `bma_excess_over_oracle_le`.
   * Pointwise fixed-true-`ψ*` BMA guarantees: `bma_joint_support`, `bma_modelCovers`,
     `bma_pointwise_logLoss_le_sub_kl`, and `bma_pointwise_logLoss_le`:
     `LogLoss(K_bma ‖ K_{ψ*}) ≤ H(Θ | Y_{ψ*}) + log (1 / ν(ψ*))`.
   * `T`-step i.i.d. corollary `bma_iid_pointwise_logLoss_le`: even across `T` i.i.d. observations,
     BMA's excess log-loss over the `ψ*`-oracle remains bounded by the `T`-independent constant
     `log (1 / ν(ψ*))`.
4. **Boltzmann / Gibbs Parameter-Perturbation Smoothness** (Chan et al. §V-B):
   * Self-contained `softmaxZ`, `softmaxDist`, and `softmaxChannel`.
   * `klDiv_softmax_eq`, `klDiv_softmax_general_perturb_le`, and `klDiv_softmax_perturb_le`:
     `D_KL(softmaxDist β q ‖ softmaxDist β' q) ≤ 2 * M * |β - β'|` whenever `∀ a, |q a| ≤ M`.
   * `expectedLogLoss_softmax_perturb_le`:
     `LogLoss(K_hat ‖ K) ≤ H(Θ | Y_K) + 2 * M * |β - β'|`.
-/

namespace Rati.Learning

/-! ### §1 Armstrong & Mindermann (2018) Universal No-Free-Lunch / Indistinguishability -/

section ArmstrongMindermannNFL

/-- Unrestricted planner evaluation channel: given reward `θ` and an arbitrary planner/bias map
`ψ : Θ → ProbDist Y R`, outputs the behavior distribution `ψ θ`. -/
def evalChannel (Θ Y R : Type*) [Fintype Y] [Field R] [LinearOrder R] :
    Channel (Θ × (Θ → ProbDist Y R)) Y R where
  kernel p := p.2 p.1

@[simp]
lemma evalChannel_apply {Θ Y R : Type*} [Fintype Y] [Field R] [LinearOrder R]
    (θ : Θ) (ψ : Θ → ProbDist Y R) (y : Y) :
    evalChannel Θ Y R (θ, ψ) y = ψ θ y := rfl

/-- **Armstrong & Mindermann (2018) Universal Realization (`ℝ`-free)**:
In the unrestricted planner space `Ψ := Θ → ProbDist Y R`, for every reward `θ` and every observed
behavior distribution `d`, there exists a planner `ψ` generating `d` under `θ`. -/
theorem armstrong_mindermann_universal_realization {Θ Y R : Type*} [Fintype Y]
    [Field R] [LinearOrder R] (θ : Θ) (d : ProbDist Y R) :
    ∃ ψ : Θ → ProbDist Y R, evalChannel Θ Y R (θ, ψ) = d :=
  ⟨fun _ => d, rfl⟩

/-- Any pair of rewards `θ₁, θ₂` can be completely confounded for any observed behavior `d`
in the unrestricted planner space `Θ → ProbDist Y R`. -/
theorem armstrong_mindermann_universal_confounding {Θ Y R : Type*} [Fintype Y]
    [Field R] [LinearOrder R] (θ₁ θ₂ : Θ) (d : ProbDist Y R) :
    ∃ ψ₁ ψ₂ : Θ → ProbDist Y R,
      evalChannel Θ Y R (θ₁, ψ₁) = d ∧ evalChannel Θ Y R (θ₂, ψ₂) = d :=
  ⟨fun _ => d, fun _ => d, rfl, rfl⟩

/-- Even restricting to reward-permuting planners `ψ₀ ∘ Equiv.swap θ₁ θ₂`, any reward `θ₂` can
reproduce the exact behavior distribution `ψ₀ θ₁` of any reference planner `ψ₀` on `θ₁`. -/
theorem armstrong_mindermann_swap_confounding {Θ Y R : Type*} [Fintype Y]
    [Field R] [LinearOrder R] (ψ₀ : Θ → ProbDist Y R) (θ₁ θ₂ : Θ) :
    ∃ ψ' : Θ → ProbDist Y R,
      evalChannel Θ Y R (θ₂, ψ') = evalChannel Θ Y R (θ₁, ψ₀) := by
  classical
  exact ⟨fun θ => ψ₀ (Equiv.swap θ₁ θ₂ θ), by
    change ψ₀ (Equiv.swap θ₁ θ₂ θ₂) = ψ₀ θ₁
    simp⟩

/-- Whenever `Θ` has two distinct rewards and `Y` is nonempty, `evalChannel` is `Confounded`. -/
theorem evalChannel_confounded {Θ Y R : Type*} [Nontrivial Θ] [Fintype Y] [Nonempty Y]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (evalChannel Θ Y R).Confounded := by
  rcases exists_pair_ne Θ with ⟨θ₁, θ₂, hne⟩
  exact ⟨θ₁, θ₂, fun _ => ProbDist.uniform, fun _ => ProbDist.uniform, hne, rfl⟩

/-- **Uniform-Explanation Condition**: for every pair of rewards `θ₁, θ₂ : Θ`, there exists a
`ν`-measure-preserving bijection `σ : Ψ ≃ Ψ` such that `(θ₂, σ ψ)` induces the exact same
observation distribution as `(θ₁, ψ)` for every bias parameter `ψ`. -/
def UniformExplanation {Θ Ψ Y R : Type*} [Fintype Ψ] [Fintype Y] [Field R] [LinearOrder R]
    (K : Channel (Θ × Ψ) Y R) (ν : ProbDist Ψ R) : Prop :=
  ∀ θ₁ θ₂ : Θ, ∃ σ : Ψ ≃ Ψ,
    (∀ ψ : Ψ, ν (σ ψ) = ν ψ) ∧ (∀ ψ : Ψ, K (θ₂, σ ψ) = K (θ₁, ψ))

/-- Under `UniformExplanation K ν`, marginalizing out `ψ ∼ ν` yields the same observation law
for every pair of rewards `θ₁, θ₂`. -/
theorem nfl_marginalizePsi_eq {Θ Ψ Y R : Type*} [Fintype Ψ] [Fintype Y]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ν : ProbDist Ψ R) (K : Channel (Θ × Ψ) Y R) (h : UniformExplanation K ν)
    (θ₁ θ₂ : Θ) :
    K.marginalizePsi ν θ₁ = K.marginalizePsi ν θ₂ := by
  rcases h θ₁ θ₂ with ⟨σ, hν, hK⟩
  ext y
  simp only [Channel.marginalizePsi_apply]
  rw [← Equiv.sum_comp σ (fun ψ => ν ψ * K (θ₂, ψ) y)]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [hν ψ, hK ψ]

/-- Under `UniformExplanation K ν` (with nonempty `Θ`), `K.marginalizePsi ν` is a constant
channel independent of `θ`. -/
theorem nfl_marginalizePsi_const {Θ Ψ Y R : Type*} [Nonempty Θ] [Fintype Ψ] [Fintype Y]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (ν : ProbDist Ψ R) (K : Channel (Θ × Ψ) Y R) (h : UniformExplanation K ν) :
    ∃ q : ProbDist Y R, K.marginalizePsi ν = ⟨fun _ => q⟩ := by
  let θ₀ : Θ := Classical.arbitrary Θ
  refine ⟨K.marginalizePsi ν θ₀, ?_⟩
  ext θ y
  exact congrArg (fun d => d y) (nfl_marginalizePsi_eq ν K h θ θ₀)

lemma nfl_marginalizePsi_marginal_eq {Θ Ψ Y R : Type*} [Fintype Θ] [Fintype Ψ] [Fintype Y]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (μ : ProbDist Θ R) (ν : ProbDist Ψ R) (K : Channel (Θ × Ψ) Y R)
    (h : UniformExplanation K ν) (θ : Θ) (y : Y) :
    (K.marginalizePsi ν).marginal μ y = K.marginalizePsi ν θ y := by
  simp only [Channel.marginal_apply]
  have hrew : ∀ θ' : Θ, μ θ' * K.marginalizePsi ν θ' y = μ θ' * K.marginalizePsi ν θ y := by
    intro θ'
    rw [nfl_marginalizePsi_eq ν K h θ' θ]
  simp_rw [hrew, ← Finset.sum_mul, μ.sum_eq_one, one_mul]

/-- **No-Free-Lunch Exact Bayes Posterior Invariance (`ℝ`-free)**:
Under `UniformExplanation K ν`, for every observation `y` in the marginal support, the exact
Bayesian posterior after observing `y` equals the prior `μ`. -/
theorem nfl_posterior_eq_prior {Θ Ψ Y R : Type*} [Fintype Θ] [Fintype Ψ] [Fintype Y]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (μ : ProbDist Θ R) (ν : ProbDist Ψ R) (K : Channel (Θ × Ψ) Y R)
    (h : UniformExplanation K ν)
    (y : Y) (hy : 0 < (K.marginalizePsi ν).marginal μ y) :
    (K.marginalizePsi ν).posterior μ y hy = μ := by
  ext θ
  simp only [Channel.posterior_apply]
  rw [← nfl_marginalizePsi_marginal_eq μ ν K h θ y, mul_div_cancel_right₀ _ (ne_of_gt hy)]

/-- **No-Free-Lunch Zero Mutual Information**:
Under `UniformExplanation K ν`, marginalizing out `ψ ∼ ν` leaves zero mutual information about
the reward parameter `θ`: `I(Θ; Y) = 0`. -/
theorem nfl_mutualInfo_eq_zero {Θ Ψ Y : Type*} [Fintype Θ] [Fintype Ψ] [Fintype Y]
    (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ) (K : Channel (Θ × Ψ) Y ℝ)
    (h : UniformExplanation K ν) :
    mutualInfo μ (K.marginalizePsi ν) = 0 := by
  rw [mutualInfo_eq_klDiv_joint_prod, klDiv_eq_zero_iff (joint_absCont_prod μ _)]
  ext x
  simp only [Channel.joint_apply, ProbDist.prod_apply]
  rw [nfl_marginalizePsi_marginal_eq μ ν K h x.1 x.2]

/-- Concrete finite NFL witness: one-time-pad / XOR channel `K(θ, ψ) = dirac (xor θ ψ)` on
`Θ = Ψ = Y = Bool`. -/
def xorChannel (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Channel (Bool × Bool) Bool R where
  kernel p := ProbDist.dirac (xor p.1 p.2)

@[simp]
lemma xorChannel_apply {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (θ ψ y : Bool) :
    xorChannel R (θ, ψ) y = if y = xor θ ψ then 1 else 0 := rfl

lemma xorChannel_uniformExplanation (R : Type*) [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    UniformExplanation (xorChannel R) (ProbDist.uniform (α := Bool) (R := R)) := by
  intro θ₁ θ₂
  let c : Bool := xor θ₁ θ₂
  let σ : Bool ≃ Bool :=
    { toFun := fun ψ => xor c ψ
      invFun := fun ψ => xor c ψ
      left_inv := fun ψ => by cases θ₁ <;> cases θ₂ <;> cases ψ <;> rfl
      right_inv := fun ψ => by cases θ₁ <;> cases θ₂ <;> cases ψ <;> rfl }
  refine ⟨σ, fun _ => rfl, fun ψ => ?_⟩
  ext y
  cases θ₁ <;> cases θ₂ <;> cases ψ <;> cases y <;> rfl

/-- Non-vacuous finite witness of `nfl_posterior_eq_prior`: under a uniform bias prior on
`xorChannel`, the Bayesian posterior on `θ` equals the prior `μ` for every observation `y`. -/
theorem xorChannel_nfl_posterior_eq_prior {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (μ : ProbDist Bool R) (y : Bool)
    (hy : 0 < ((xorChannel R).marginalizePsi ProbDist.uniform).marginal μ y) :
    ((xorChannel R).marginalizePsi ProbDist.uniform).posterior μ y hy = μ :=
  nfl_posterior_eq_prior μ ProbDist.uniform (xorChannel R) (xorChannel_uniformExplanation R) y hy

/-- Non-vacuous finite witness of `nfl_mutualInfo_eq_zero`: `I(Θ; Y) = 0` for every reward prior
`μ` under `xorChannel` with uniform unknown bias `ψ`. -/
theorem xorChannel_nfl_mutualInfo_eq_zero (μ : ProbDist Bool ℝ) :
    mutualInfo μ ((xorChannel ℝ).marginalizePsi ProbDist.uniform) = 0 :=
  nfl_mutualInfo_eq_zero μ ProbDist.uniform (xorChannel ℝ) (xorChannel_uniformExplanation ℝ)

/-- Contrast witness: knowing `ψ` in `xorChannel` recovers full reward entropy `I(Θ; Y | Ψ) = H(μ)`
(e.g. `log 2 > 0` for uniform `μ`), proving `nfl_mutualInfo_eq_zero` applies non-trivially. -/
theorem xorChannel_oracle_condMutualInfoGivenPsi (μ : ProbDist Bool ℝ) :
    condMutualInfoGivenPsi μ ProbDist.uniform (xorChannel ℝ) = entropy μ := by
  unfold condMutualInfoGivenPsi
  have hslice : ∀ ψ : Bool, mutualInfo μ ((xorChannel ℝ).slicePsi ψ) = entropy μ := by
    intro ψ
    have hdet : (xorChannel ℝ).slicePsi ψ = Channel.ofDet (R := ℝ) (fun θ => xor θ ψ) := by
      ext θ y
      rfl
    have hinj : Function.Injective (fun θ : Bool => xor θ ψ) := by
      intro a b h
      cases a <;> cases b <;> cases ψ <;> simp_all
    rw [hdet]
    exact mutualInfo_ofDet_injective μ hinj
  simp_rw [hslice, ← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]

/-- Explicit numerical non-vacuity witness on uniform `Θ = Ψ = Y = Bool`:
marginalized mutual information is `0`, whereas the known-`ψ` oracle achieves `log 2 > 0`. -/
theorem xorChannel_nfl_vs_oracle_uniform :
    mutualInfo (ProbDist.uniform (α := Bool) (R := ℝ))
        ((xorChannel ℝ).marginalizePsi ProbDist.uniform) = 0 ∧
      0 < condMutualInfoGivenPsi (ProbDist.uniform (α := Bool) (R := ℝ))
        ProbDist.uniform (xorChannel ℝ) := by
  refine ⟨xorChannel_nfl_mutualInfo_eq_zero _, ?_⟩
  rw [xorChannel_oracle_condMutualInfoGivenPsi, entropy_uniform]
  have h1 : (1 : ℝ) < (Fintype.card Bool : ℝ) := by norm_num
  exact Real.log_pos h1

end ArmstrongMindermannNFL

/-! ### §2 Exact Channel-KL Misspecification Identity & Upper Bound -/

section ChannelKLMisspecification

variable {Θ Y : Type*} [Fintype Θ] [Fintype Y]

lemma modelCovers_of_joint_support (μ : ProbDist Θ ℝ) {K K_hat : Channel Θ Y ℝ}
    (hsupp : ∀ θ y, μ θ * K θ y ≠ 0 → μ θ * K_hat θ y ≠ 0) :
    ModelCovers μ K K_hat :=
  fun θ y h => right_ne_zero_of_mul (hsupp θ y h)

lemma marginal_absCont_of_joint_support (μ : ProbDist Θ ℝ) {K K_hat : Channel Θ Y ℝ}
    (hsupp : ∀ θ y, μ θ * K θ y ≠ 0 → μ θ * K_hat θ y ≠ 0) :
    AbsCont (K.marginal μ) (K_hat.marginal μ) := by
  intro y hy
  have hnot : ¬ ∀ θ : Θ, μ θ * K θ y = 0 := by
    intro hall
    exact hy (by simp [Channel.marginal_apply, hall])
  push Not at hnot
  rcases hnot with ⟨θ, hθ⟩
  exact joint_absCont_marginal μ K_hat θ y (hsupp θ y hθ)

/-- **Exact Joint-KL Misspecification Identity**:
For any prior `μ` and channels `K, K_hat` satisfying joint support containment, the excess
expected log-loss of assuming `K_hat` when data comes from `K` equals the prior-averaged channel
KL minus the marginal observation KL:
`LogLoss(K_hat ‖ K) - H(Θ | Y_K) = ∑ θ, μ(θ) D_KL(K θ ‖ K_hat θ) - D_KL(P_Y ‖ P̂_Y)`. -/
theorem expectedLogLoss_sub_condEntropy_eq_channelKL_sub_marginalKL
    (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (hsupp : ∀ θ y, μ θ * K θ y ≠ 0 → μ θ * K_hat θ y ≠ 0) :
    expectedLogLoss μ K K_hat (modelCovers_of_joint_support μ hsupp) - condEntropy μ K =
      (∑ θ : Θ, μ θ * klDiv (K θ) (K_hat θ)) - klDiv (K.marginal μ) (K_hat.marginal μ) := by
  unfold expectedLogLoss condEntropy klDiv
  set m := K.marginal μ
  set m_hat := K_hat.marginal μ
  have hLHS :
      (- ∑ θ : Θ, ∑ y : Y, (μ θ * K θ y) * Real.log ((μ θ * K_hat θ y) / m_hat y)) -
        (- ∑ θ : Θ, ∑ y : Y, (μ θ * K θ y) * Real.log ((μ θ * K θ y) / m y)) =
      ∑ θ : Θ, ∑ y : Y,
        (μ θ * K θ y) *
          (Real.log ((μ θ * K θ y) / m y) - Real.log ((μ θ * K_hat θ y) / m_hat y)) := by
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hR1 :
      ∑ θ : Θ, μ θ * ∑ y : Y, K θ y * Real.log (K θ y / K_hat θ y) =
      ∑ θ : Θ, ∑ y : Y, (μ θ * K θ y) * Real.log (K θ y / K_hat θ y) := by
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hR2 :
      ∑ y : Y, m y * Real.log (m y / m_hat y) =
      ∑ θ : Θ, ∑ y : Y, (μ θ * K θ y) * Real.log (m y / m_hat y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [m, Channel.marginal_apply, Finset.sum_mul]
  rw [hLHS, hR1, hR2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : μ θ * K θ y = 0
  · simp [h0]
  · have hμ : μ θ ≠ 0 := left_ne_zero_of_mul h0
    have hk : K θ y ≠ 0 := right_ne_zero_of_mul h0
    have h0_hat : μ θ * K_hat θ y ≠ 0 := hsupp θ y h0
    have hk_hat : K_hat θ y ≠ 0 := right_ne_zero_of_mul h0_hat
    have hm : m y ≠ 0 := joint_absCont_marginal μ K θ y h0
    have hm_hat : m_hat y ≠ 0 := joint_absCont_marginal μ K_hat θ y h0_hat
    rw [Real.log_div h0 hm, Real.log_mul hμ hk,
      Real.log_div h0_hat hm_hat, Real.log_mul hμ hk_hat,
      Real.log_div hk hk_hat, Real.log_div hm hm_hat]
    ring

/-- Equivalent posterior-KL form of the exact channel-KL identity. -/
theorem expectedPosteriorKL_eq_channelKL_sub_marginalKL
    (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (hsupp : ∀ θ y, μ θ * K θ y ≠ 0 → μ θ * K_hat θ y ≠ 0) :
    expectedPosteriorKL μ K K_hat (modelCovers_of_joint_support μ hsupp) =
      (∑ θ : Θ, μ θ * klDiv (K θ) (K_hat θ)) - klDiv (K.marginal μ) (K_hat.marginal μ) := by
  have h1 := expectedLogLoss_eq_condEntropy_add_kl μ (modelCovers_of_joint_support μ hsupp)
  have h2 := expectedLogLoss_sub_condEntropy_eq_channelKL_sub_marginalKL μ K K_hat hsupp
  linarith

/-- **Channel-KL Misspecification Upper Bound**:
`LogLoss(K_hat ‖ K) ≤ H(Θ | Y_K) + ∑ θ, μ(θ) D_KL(K θ ‖ K_hat θ)`. -/
theorem expectedLogLoss_le_condEntropy_add_channelKL
    (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (hsupp : ∀ θ y, μ θ * K θ y ≠ 0 → μ θ * K_hat θ y ≠ 0) :
    expectedLogLoss μ K K_hat (modelCovers_of_joint_support μ hsupp) ≤
      condEntropy μ K + ∑ θ : Θ, μ θ * klDiv (K θ) (K_hat θ) := by
  have hEq := expectedLogLoss_sub_condEntropy_eq_channelKL_sub_marginalKL μ K K_hat hsupp
  have hkl : 0 ≤ klDiv (K.marginal μ) (K_hat.marginal μ) :=
    klDiv_nonneg (marginal_absCont_of_joint_support μ hsupp)
  linarith

lemma iid_joint_support (μ : ProbDist Θ ℝ) {K K_hat : Channel Θ Y ℝ}
    (hac : ∀ θ, AbsCont (K θ) (K_hat θ)) (T : ℕ) :
    ∀ θ ξ, μ θ * K.iid T θ ξ ≠ 0 → μ θ * K_hat.iid T θ ξ ≠ 0 := by
  intro θ ξ hne
  have hμ : μ θ ≠ 0 := left_ne_zero_of_mul hne
  have hprod : ∏ t : Fin T, K θ (ξ t) ≠ 0 := right_ne_zero_of_mul hne
  have hprod_hat : ∏ t : Fin T, K_hat θ (ξ t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht =>
      hac θ (ξ t) (Finset.prod_ne_zero_iff.mp hprod t ht)
  exact mul_ne_zero hμ hprod_hat

/-- `T`-step i.i.d. channel-KL upper bound: under fixed misspecification `K_hat`, the channel-KL
bound grows linearly as `T * ∑ θ, μ(θ) D_KL(K θ ‖ K_hat θ)`. -/
theorem expectedLogLoss_iid_le_condEntropy_add_mul_channelKL
    (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ Y ℝ)
    (hac : ∀ θ, AbsCont (K θ) (K_hat θ)) (T : ℕ) :
    expectedLogLoss μ (K.iid T) (K_hat.iid T)
        (modelCovers_of_joint_support μ (iid_joint_support μ hac T)) ≤
      condEntropy μ (K.iid T) + (T : ℝ) * ∑ θ : Θ, μ θ * klDiv (K θ) (K_hat θ) := by
  have hsupp := iid_joint_support μ hac T
  have hle := expectedLogLoss_le_condEntropy_add_channelKL μ (K.iid T) (K_hat.iid T) hsupp
  have hsum :
      ∑ θ : Θ, μ θ * klDiv (K.iid T θ) (K_hat.iid T θ) =
        (T : ℝ) * ∑ θ : Θ, μ θ * klDiv (K θ) (K_hat θ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    change μ θ * klDiv ((K θ).iid T) ((K_hat θ).iid T) = (T : ℝ) * (μ θ * klDiv (K θ) (K_hat θ))
    rw [klDiv_iid (hac θ) T]
    ring
  linarith

end ChannelKLMisspecification

/-! ### §3 Bayesian Model Averaging (BMA) Robustness Theorems -/

section BMARobustness

variable {Θ Ψ Y : Type*} [Fintype Θ] [Fintype Ψ] [Fintype Y]

/-- Expected conditional entropy of `Θ` given observation `Y` and known bias parameter `Ψ`:
`H(Θ | Y, Ψ) = ∑ ψ, ν(ψ) * H(Θ | Y, Ψ = ψ)`. -/
noncomputable def condEntropyGivenPsi (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) : ℝ :=
  ∑ ψ : Ψ, ν ψ * condEntropy μ (K.slicePsi ψ)

/-- **Average-Case BMA Safety**:
Bayesian model averaging `K_bma := K.marginalizePsi ν` never performs worse in expected log-loss
than sticking to the prior `H(μ)`. -/
theorem bma_never_worse_than_prior (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) :
    expectedLogLoss μ (K.marginalizePsi ν) (K.marginalizePsi ν) (.refl _ _) ≤ entropy μ := by
  rw [expectedLogLoss_self]
  have hmi : 0 ≤ mutualInfo μ (K.marginalizePsi ν) := mutualInfo_nonneg μ _
  unfold mutualInfo at hmi
  linarith

/-- **Exact Average-Case BMA Excess Over the Known-`ψ` Oracle**:
The excess expected log-loss of BMA over the oracle who observes `ψ` equals *exactly* the
explaining-away conditional mutual information `I(Θ; Ψ | Y)`. -/
theorem bma_excess_over_oracle_eq (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) :
    expectedLogLoss μ (K.marginalizePsi ν) (K.marginalizePsi ν) (.refl _ _) -
      condEntropyGivenPsi μ ν K =
      condMutualInfoThetaPsiGivenY μ ν K := by
  rw [expectedLogLoss_self, ← confounding_chain_rule μ ν K]
  unfold condMutualInfoGivenPsi condEntropyGivenPsi mutualInfo
  have hsum :
      ∑ ψ : Ψ, ν ψ * (entropy μ - condEntropy μ (K.slicePsi ψ)) =
        entropy μ - ∑ ψ : Ψ, ν ψ * condEntropy μ (K.slicePsi ψ) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ν.sum_eq_one, one_mul]
  rw [hsum]
  ring

/-- **Average-Case BMA Oracle Regret Bound**:
BMA incurs at most `H(ν)` nats of excess expected log-loss over the oracle knowing `ψ`. -/
theorem bma_excess_over_oracle_le (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) :
    expectedLogLoss μ (K.marginalizePsi ν) (K.marginalizePsi ν) (.refl _ _) ≤
      condEntropyGivenPsi μ ν K + entropy ν := by
  have hEq := bma_excess_over_oracle_eq μ ν K
  have hchain := confounding_chain_rule μ ν K
  have hle := confounding_gap_le_entropy_psi μ ν K
  linarith

omit [Fintype Θ] in
/-- Pointwise mixture dominance: `ν(ψ*) * K(y | θ, ψ*) ≤ K_bma(y | θ)`. -/
lemma slicePsi_mul_le_marginalizePsi (ν : ProbDist Ψ ℝ) (K : Channel (Θ × Ψ) Y ℝ)
    (ψ_star : Ψ) (θ : Θ) (y : Y) :
    ν ψ_star * K.slicePsi ψ_star θ y ≤ K.marginalizePsi ν θ y := by
  simp only [Channel.marginalizePsi_apply, Channel.slicePsi_apply]
  exact Finset.single_le_sum
    (fun ψ _ => mul_nonneg (ν.nonneg ψ) ((K (θ, ψ)).nonneg y))
    (Finset.mem_univ ψ_star)

/-- Automatic joint support containment for BMA whenever the true bias `ψ*` has positive prior
weight `0 < ν ψ*`. -/
theorem bma_joint_support (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) {ψ_star : Ψ} (hν : 0 < ν ψ_star) :
    ∀ θ y, μ θ * K.slicePsi ψ_star θ y ≠ 0 → μ θ * K.marginalizePsi ν θ y ≠ 0 := by
  intro θ y hne
  have hμ : μ θ ≠ 0 := left_ne_zero_of_mul hne
  have hk_pos : 0 < K.slicePsi ψ_star θ y :=
    lt_of_le_of_ne ((K.slicePsi ψ_star θ).nonneg y) (Ne.symm (right_ne_zero_of_mul hne))
  have hbma_pos : 0 < K.marginalizePsi ν θ y :=
    lt_of_lt_of_le (mul_pos hν hk_pos) (slicePsi_mul_le_marginalizePsi ν K ψ_star θ y)
  exact mul_ne_zero hμ (ne_of_gt hbma_pos)

/-- Automatic `ModelCovers` support condition for BMA whenever `0 < ν ψ*`. -/
theorem bma_modelCovers (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) {ψ_star : Ψ} (hν : 0 < ν ψ_star) :
    ModelCovers μ (K.slicePsi ψ_star) (K.marginalizePsi ν) :=
  modelCovers_of_joint_support μ (bma_joint_support μ ν K hν)

omit [Fintype Θ] in
/-- Channel-KL bound for any mixture component `ψ*` with `0 < ν ψ*`:
`D_KL(K_{ψ*}(· | θ) ‖ K_bma(· | θ)) ≤ log (1 / ν(ψ*))`. -/
lemma klDiv_slicePsi_marginalizePsi_le (ν : ProbDist Ψ ℝ) (K : Channel (Θ × Ψ) Y ℝ)
    {ψ_star : Ψ} (hν : 0 < ν ψ_star) (θ : Θ) :
    klDiv (K.slicePsi ψ_star θ) (K.marginalizePsi ν θ) ≤ Real.log (1 / ν ψ_star) := by
  unfold klDiv
  have hterm : ∀ y : Y,
      K.slicePsi ψ_star θ y * Real.log (K.slicePsi ψ_star θ y / K.marginalizePsi ν θ y) ≤
        K.slicePsi ψ_star θ y * Real.log (1 / ν ψ_star) := by
    intro y
    by_cases hk0 : K.slicePsi ψ_star θ y = 0
    · rw [hk0]
      simp
    · have hk_pos : 0 < K.slicePsi ψ_star θ y :=
        lt_of_le_of_ne ((K.slicePsi ψ_star θ).nonneg y) (Ne.symm hk0)
      have hdom : ν ψ_star * K.slicePsi ψ_star θ y ≤ K.marginalizePsi ν θ y :=
        slicePsi_mul_le_marginalizePsi ν K ψ_star θ y
      have hbma_pos : 0 < K.marginalizePsi ν θ y := lt_of_lt_of_le (mul_pos hν hk_pos) hdom
      have hdiv_le : K.slicePsi ψ_star θ y / K.marginalizePsi ν θ y ≤ 1 / ν ψ_star := by
        rw [div_le_div_iff₀ hbma_pos hν]
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (div_pos hk_pos hbma_pos) hdiv_le) (le_of_lt hk_pos)
  calc ∑ y : Y, K.slicePsi ψ_star θ y *
          Real.log (K.slicePsi ψ_star θ y / K.marginalizePsi ν θ y)
      ≤ ∑ y : Y, K.slicePsi ψ_star θ y * Real.log (1 / ν ψ_star) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = Real.log (1 / ν ψ_star) := by
        rw [← Finset.sum_mul, (K.slicePsi ψ_star θ).sum_eq_one, one_mul]

/-- **Sharp Pointwise Fixed-True-`ψ*` BMA Bound (with Marginal-KL Slack)**:
For *any* fixed true bias `ψ*` receiving positive prior mass `0 < ν ψ*`,
`LogLoss(K_bma ‖ K_{ψ*}) ≤ H(Θ | Y_{ψ*}) + log (1 / ν(ψ*)) - D_KL(P_{Y, ψ*} ‖ P_{Y, bma})`. -/
theorem bma_pointwise_logLoss_le_sub_kl (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) {ψ_star : Ψ} (hν : 0 < ν ψ_star) :
    expectedLogLoss μ (K.slicePsi ψ_star) (K.marginalizePsi ν)
        (bma_modelCovers μ ν K hν) ≤
      condEntropy μ (K.slicePsi ψ_star) + Real.log (1 / ν ψ_star) -
        klDiv ((K.slicePsi ψ_star).marginal μ) ((K.marginalizePsi ν).marginal μ) := by
  have hsupp := bma_joint_support μ ν K hν
  have hEq := expectedLogLoss_sub_condEntropy_eq_channelKL_sub_marginalKL
    μ (K.slicePsi ψ_star) (K.marginalizePsi ν) hsupp
  have hsum :
      ∑ θ : Θ, μ θ * klDiv (K.slicePsi ψ_star θ) (K.marginalizePsi ν θ) ≤
        Real.log (1 / ν ψ_star) := by
    calc ∑ θ : Θ, μ θ * klDiv (K.slicePsi ψ_star θ) (K.marginalizePsi ν θ)
        ≤ ∑ θ : Θ, μ θ * Real.log (1 / ν ψ_star) :=
          Finset.sum_le_sum fun θ _ =>
            mul_le_mul_of_nonneg_left (klDiv_slicePsi_marginalizePsi_le ν K hν θ) (μ.nonneg θ)
      _ = Real.log (1 / ν ψ_star) := by
          rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
  linarith

/-- **Pointwise Fixed-True-`ψ*` BMA Bound**:
For *any* fixed true bias `ψ*` with `0 < ν ψ*`, BMA incurs at most `log (1 / ν(ψ*))` excess
expected log-loss relative to an oracle who knows `ψ*`:
`LogLoss(K_bma ‖ K_{ψ*}) ≤ H(Θ | Y_{ψ*}) + log (1 / ν(ψ*))`. -/
theorem bma_pointwise_logLoss_le (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) {ψ_star : Ψ} (hν : 0 < ν ψ_star) :
    expectedLogLoss μ (K.slicePsi ψ_star) (K.marginalizePsi ν)
        (bma_modelCovers μ ν K hν) ≤
      condEntropy μ (K.slicePsi ψ_star) + Real.log (1 / ν ψ_star) := by
  have hsub := bma_pointwise_logLoss_le_sub_kl μ ν K hν
  have hkl : 0 ≤ klDiv ((K.slicePsi ψ_star).marginal μ) ((K.marginalizePsi ν).marginal μ) :=
    klDiv_nonneg (marginal_absCont_of_joint_support μ (bma_joint_support μ ν K hν))
  linarith

omit [Fintype Θ] [Fintype Ψ] in
@[simp]
lemma iid_slicePsi_eq (K : Channel (Θ × Ψ) Y ℝ) (T : ℕ) (ψ : Ψ) :
    (K.iid T).slicePsi ψ = (K.slicePsi ψ).iid T := rfl

/-- Sharp `T`-step i.i.d. pointwise BMA bound with marginal-KL slack. -/
theorem bma_iid_pointwise_logLoss_le_sub_kl (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (T : ℕ) {ψ_star : Ψ} (hν : 0 < ν ψ_star) :
    expectedLogLoss μ ((K.slicePsi ψ_star).iid T) ((K.iid T).marginalizePsi ν)
        (bma_modelCovers μ ν (K.iid T) hν) ≤
      condEntropy μ ((K.slicePsi ψ_star).iid T) + Real.log (1 / ν ψ_star) -
        klDiv (((K.slicePsi ψ_star).iid T).marginal μ)
          (((K.iid T).marginalizePsi ν).marginal μ) :=
  bma_pointwise_logLoss_le_sub_kl μ ν (K.iid T) hν

/-- **`T`-Step i.i.d. Pointwise BMA Bound (Horizon-Independent Regret)**:
Even over `T` i.i.d. samples from `K_T (θ, ψ) := (K.slicePsi ψ).iid T`, the excess log-loss of
BMA over the `ψ*`-oracle remains bounded by the **`T`-independent** constant `log (1 / ν(ψ*))`. -/
theorem bma_iid_pointwise_logLoss_le (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (T : ℕ) {ψ_star : Ψ} (hν : 0 < ν ψ_star) :
    expectedLogLoss μ ((K.slicePsi ψ_star).iid T) ((K.iid T).marginalizePsi ν)
        (bma_modelCovers μ ν (K.iid T) hν) ≤
      condEntropy μ ((K.slicePsi ψ_star).iid T) + Real.log (1 / ν ψ_star) :=
  bma_pointwise_logLoss_le μ ν (K.iid T) hν

end BMARobustness

/-! ### §4 Boltzmann / Gibbs Parameter-Perturbation Smoothness (Chan et al. §V-B) -/

section SoftmaxPerturbation

variable {Θ A : Type*} [Fintype A]

/-- Softmax partition function `Z(β, q) = ∑ a, exp (β * q a)`. -/
noncomputable def softmaxZ (β : ℝ) (q : A → ℝ) : ℝ :=
  ∑ a : A, Real.exp (β * q a)

lemma softmaxZ_pos [Nonempty A] (β : ℝ) (q : A → ℝ) : 0 < softmaxZ β q :=
  Finset.sum_pos (fun a _ => Real.exp_pos (β * q a)) Finset.univ_nonempty

/-- Softmax (Boltzmann / Gibbs) distribution `p(a) = exp (β * q a) / ∑ a', exp (β * q a')`. -/
noncomputable def softmaxDist [Nonempty A] (β : ℝ) (q : A → ℝ) : ProbDist A ℝ :=
  ProbDist.ofNonnegWeights (fun a => Real.exp (β * q a))
    (fun a => le_of_lt (Real.exp_pos (β * q a)))
    (softmaxZ_pos β q)

@[simp]
lemma softmaxDist_apply [Nonempty A] (β : ℝ) (q : A → ℝ) (a : A) :
    softmaxDist β q a = Real.exp (β * q a) / softmaxZ β q := rfl

lemma softmaxDist_pos [Nonempty A] (β : ℝ) (q : A → ℝ) (a : A) :
    0 < softmaxDist β q a :=
  div_pos (Real.exp_pos (β * q a)) (softmaxZ_pos β q)

theorem softmax_modelCovers [Fintype Θ] [Nonempty A] (μ : ProbDist Θ ℝ)
    (K : Channel Θ A ℝ) {K_hat : Channel Θ A ℝ} {β : ℝ} {q : Θ → A → ℝ}
    (h : ∀ θ, K_hat θ = softmaxDist β (q θ)) : ModelCovers μ K K_hat := by
  intro θ a _
  rw [h θ]
  exact (softmaxDist_pos _ _ _).ne'

/-- Exact KL divergence formula between two softmax distributions with inverse temperatures
`β, β'` and utility functions `q, q'`. -/
lemma klDiv_softmax_eq [Nonempty A] (β β' : ℝ) (q q' : A → ℝ) :
    klDiv (softmaxDist β q) (softmaxDist β' q') =
      (softmaxDist β q).expect (fun a => β * q a - β' * q' a) +
        Real.log (softmaxZ β' q' / softmaxZ β q) := by
  unfold klDiv ProbDist.expect
  have hZ : 0 < softmaxZ β q := softmaxZ_pos β q
  have hZ' : 0 < softmaxZ β' q' := softmaxZ_pos β' q'
  have hterm : ∀ a : A,
      softmaxDist β q a * Real.log (softmaxDist β q a / softmaxDist β' q' a) =
        softmaxDist β q a * (β * q a - β' * q' a) +
          softmaxDist β q a * Real.log (softmaxZ β' q' / softmaxZ β q) := by
    intro a
    simp only [softmaxDist_apply]
    have hexp' : 0 < Real.exp (β' * q' a) := Real.exp_pos _
    have hratio :
        (Real.exp (β * q a) / softmaxZ β q) / (Real.exp (β' * q' a) / softmaxZ β' q') =
          Real.exp (β * q a - β' * q' a) * (softmaxZ β' q' / softmaxZ β q) := by
      rw [Real.exp_sub]
      field_simp [ne_of_gt hZ, ne_of_gt hZ', ne_of_gt hexp']
    rw [hratio, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (div_pos hZ' hZ)),
      Real.log_exp, mul_add]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (softmaxDist β q).sum_eq_one, one_mul]

/-- General logit-perturbation KL bound for softmax distributions: if
`∀ a, |β * q a - β' * q' a| ≤ δ`, then `D_KL(softmaxDist β q ‖ softmaxDist β' q') ≤ 2 * δ`. -/
theorem klDiv_softmax_general_perturb_le [Nonempty A] (β β' : ℝ) (q q' : A → ℝ) {δ : ℝ}
    (hδ : ∀ a : A, |β * q a - β' * q' a| ≤ δ) :
    klDiv (softmaxDist β q) (softmaxDist β' q') ≤ 2 * δ := by
  rw [klDiv_softmax_eq]
  have hZ : 0 < softmaxZ β q := softmaxZ_pos β q
  have hZ' : 0 < softmaxZ β' q' := softmaxZ_pos β' q'
  have hpart1 : (softmaxDist β q).expect (fun a => β * q a - β' * q' a) ≤ δ := by
    calc (softmaxDist β q).expect (fun a => β * q a - β' * q' a)
        ≤ (softmaxDist β q).expect (fun _ => δ) :=
          (softmaxDist β q).expect_mono fun a => le_trans (le_abs_self _) (hδ a)
      _ = δ := (softmaxDist β q).expect_const δ
  have hZ_le : softmaxZ β' q' ≤ softmaxZ β q * Real.exp δ := by
    unfold softmaxZ
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiff : β' * q' a - β * q a ≤ δ := by
      calc β' * q' a - β * q a
          ≤ |β' * q' a - β * q a| := le_abs_self _
        _ = |β * q a - β' * q' a| := abs_sub_comm _ _
        _ ≤ δ := hδ a
    linarith
  have hpart2 : Real.log (softmaxZ β' q' / softmaxZ β q) ≤ δ := by
    have hdiv : softmaxZ β' q' / softmaxZ β q ≤ Real.exp δ :=
      (div_le_iff₀ hZ).mpr (by linarith)
    calc Real.log (softmaxZ β' q' / softmaxZ β q)
        ≤ Real.log (Real.exp δ) := Real.log_le_log (div_pos hZ' hZ) hdiv
      _ = δ := Real.log_exp δ
  linarith

/-- **Boltzmann / Gibbs Parameter-Perturbation Smoothness**:
If `∀ a, |q a| ≤ M`, then perturbing the inverse temperature from `β` to `β'` incurs KL
divergence at most `2 * M * |β - β'|`. -/
theorem klDiv_softmax_perturb_le [Nonempty A] (β β' M : ℝ) (q : A → ℝ)
    (hq : ∀ a : A, |q a| ≤ M) :
    klDiv (softmaxDist β q) (softmaxDist β' q) ≤ 2 * M * |β - β'| := by
  have hδ : ∀ a : A, |β * q a - β' * q a| ≤ M * |β - β'| := by
    intro a
    rw [← sub_mul, abs_mul, mul_comm M |β - β'|]
    exact mul_le_mul_of_nonneg_left (hq a) (abs_nonneg _)
  have h := klDiv_softmax_general_perturb_le β β' q q hδ
  linarith

/-- Boltzmann / softmax channel `θ ↦ softmaxDist β (q θ)`. -/
noncomputable def softmaxChannel [Nonempty A] (β : ℝ) (q : Θ → A → ℝ) : Channel Θ A ℝ where
  kernel θ := softmaxDist β (q θ)

@[simp]
lemma softmaxChannel_apply [Nonempty A] (β : ℝ) (q : Θ → A → ℝ) (θ : Θ) (a : A) :
    softmaxChannel β q θ a = softmaxDist β (q θ) a := rfl

/-- **Smooth Misspecification Bound for Boltzmann Rationality**:
If the true channel is `K θ = softmaxDist β (q θ)` and the learner assumes
`K_hat θ = softmaxDist β' (q θ)` with bounded utilities `|q θ a| ≤ M`, then the expected log-loss
degrades smoothly by at most `2 * M * |β - β'|`:
`LogLoss(K_hat ‖ K) ≤ H(Θ | Y_K) + 2 * M * |β - β'|`. -/
theorem expectedLogLoss_softmax_perturb_le [Fintype Θ] [Nonempty A]
    (μ : ProbDist Θ ℝ) (K K_hat : Channel Θ A ℝ) (β β' M : ℝ) (q : Θ → A → ℝ)
    (hK : ∀ θ, K θ = softmaxDist β (q θ))
    (hKhat : ∀ θ, K_hat θ = softmaxDist β' (q θ))
    (hq : ∀ θ a, |q θ a| ≤ M) :
    expectedLogLoss μ K K_hat (softmax_modelCovers μ K hKhat) ≤
      condEntropy μ K + 2 * M * |β - β'| := by
  have hsupp : ∀ θ a, μ θ * K θ a ≠ 0 → μ θ * K_hat θ a ≠ 0 := by
    intro θ a hne
    have hμ : μ θ ≠ 0 := left_ne_zero_of_mul hne
    have hpos : 0 < K_hat θ a := by
      rw [hKhat θ]
      exact softmaxDist_pos β' (q θ) a
    exact mul_ne_zero hμ (ne_of_gt hpos)
  have hle := expectedLogLoss_le_condEntropy_add_channelKL μ K K_hat hsupp
  have hsum : ∑ θ : Θ, μ θ * klDiv (K θ) (K_hat θ) ≤ 2 * M * |β - β'| := by
    calc ∑ θ : Θ, μ θ * klDiv (K θ) (K_hat θ)
        ≤ ∑ θ : Θ, μ θ * (2 * M * |β - β'|) := by
          refine Finset.sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
          rw [hK θ, hKhat θ]
          exact klDiv_softmax_perturb_le β β' M (q θ) (hq θ)
      _ = 2 * M * |β - β'| := by
          rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
  linarith

end SoftmaxPerturbation

end Rati.Learning
