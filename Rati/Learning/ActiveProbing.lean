/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Extraction
import Mathlib.Tactic.FinCases

/-!
# Active Probing, Bayesian Experimental Design, and Dual-Channel (Behavior + Language) Inference

Formalizes two-step adaptive experimental design (Lindley / Bayesian optimal experimental design),
proves a strict information-theoretic and identifiability separation between adaptive and static
probing, and introduces an algebraic dual-channel framework combining biased behavioral and
language/reporting channels.

## Main definitions & results

1. **`ℝ`-free Two-Step Adaptive Channels (`adaptiveChannel`)**:
   * `adaptiveChannel K₁ K₂`: two-step channel where probe 2 (`K₂ y₁`) depends on outcome `y₁` of
     probe 1 (`K₁`).
   * `adaptiveChannel_const`: reduces to `K₁.prod K₂` when `K₂` is non-adaptive.
   * `adaptiveChannel_blackwellDominates_fst`: observing `(Y₁, Y₂)` Blackwell-dominates `Y₁`.
   * `adaptiveChannel_marginal_fst`, `adaptiveChannel_marginal_eq`, and
     **`adaptiveChannel_posterior_eq`** (exact sequential Bayes updating).
2. **Exact Lindley / Bayesian Optimal Experimental Design Chain Rule (`R := ℝ`)**:
   * `expectedAdaptiveInfoGain`: expected posterior mutual information of the adaptive second probe.
   * **`adaptive_condEntropy_eq`**: `H(Θ | Y₁, Y₂) = 𝔼_{y₁}[H(Θ | Y₁ = y₁, Y₂)]`.
   * **`adaptive_mutualInfo_eq`**: exact chain rule
     `I(Θ; Y₁, Y₂) = I(Θ; Y₁) + 𝔼_{y₁}[I(Θ; Y₂ | Y₁ = y₁)]`.
   * `expectedAdaptiveInfoGain_nonneg`, `mutualInfo_le_adaptive`, and
     **`adaptive_mutualInfo_mono_step2`** (optimality of greedy posterior-MI-maximizing step 2).
3. **Strict Value-of-Adaptivity Separation**:
   * `probeFamily : Fin 3 → Channel (Bool × Bool) Bool ℝ`: 4-hypothesis, 3-probe binary family.
   * **`adaptive_strictly_beats_all_static_pairs`**: an adaptive 2-probe protocol achieves exact
     identifiability and full mutual information `2 * log 2`, whereas *every* static 2-probe pair
     `(i, j)` fails identifiability and achieves at most `(3 / 2) * log 2 < 2 * log 2`.
4. **Dual-Process / Dual-Channel (Behavior + Language) Framework (`dualChannel`)**:
   * `dualChannel K_beh K_lang`: joint channel over `(Θ × (Ψ_b × Ψ_l))` observing `(Y_b × Y_l)`.
   * **`dualChannel_marginalizePsi_eq_prod`** (`ℝ`-free): under independent biases `ν_b ⊗ ν_l`,
     marginalizing out both biases factorizes into the product of marginalized channels.
   * `mutualInfo_dual_ge_beh`, `mutualInfo_dual_ge_lang`, and `mutualInfo_dual_eq_beh_add_gain`.
   * **`dual_channel_breaks_double_bias`**: concrete bias-orthogonal erasure witness where each
     single modality achieves only `(1 / 2) * log 2 < log 2`, while the dual channel achieves
     `(3 / 4) * log 2`, strictly lower conditional entropy, and exact posterior recovery whenever
     only one modality suffers bias.
-/

namespace Rati.Learning

/-! ### §1 Two-Step Adaptive Experimental Design (`ℝ`-free) -/

section AdaptiveAlgebra

variable {Θ Y₁ Y₂ R : Type*} [Fintype Y₁] [Fintype Y₂]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Two-step adaptive channel: first run probe `K₁ : Channel Θ Y₁ R` producing `y₁`, then run the
outcome-dependent probe `K₂ y₁ : Channel Θ Y₂ R` producing `y₂`. -/
def adaptiveChannel (K₁ : Channel Θ Y₁ R) (K₂ : Y₁ → Channel Θ Y₂ R) :
    Channel Θ (Y₁ × Y₂) R where
  kernel θ :=
    { prob := fun y => K₁ θ y.1 * K₂ y.1 θ y.2
      nonneg := fun y => mul_nonneg ((K₁ θ).nonneg y.1) ((K₂ y.1 θ).nonneg y.2)
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (K₂ _ θ).sum_eq_one, mul_one]
        exact (K₁ θ).sum_eq_one }

@[simp]
lemma adaptiveChannel_apply (K₁ : Channel Θ Y₁ R) (K₂ : Y₁ → Channel Θ Y₂ R)
    (θ : Θ) (y : Y₁ × Y₂) :
    adaptiveChannel K₁ K₂ θ y = K₁ θ y.1 * K₂ y.1 θ y.2 := rfl

/-- When the second probe does not depend on `y₁`, `adaptiveChannel` coincides with the static
product channel `K₁.prod K₂`. -/
lemma adaptiveChannel_const (K₁ : Channel Θ Y₁ R) (K₂ : Channel Θ Y₂ R) :
    adaptiveChannel K₁ (fun _ => K₂) = K₁.prod K₂ := by
  ext θ y
  rfl

/-- Observing both stages of an adaptive experiment Blackwell-dominates observing only stage 1. -/
theorem adaptiveChannel_blackwellDominates_fst
    (K₁ : Channel Θ Y₁ R) (K₂ : Y₁ → Channel Θ Y₂ R) :
    (adaptiveChannel K₁ K₂).BlackwellDominates K₁ := by
  classical
  refine ⟨Channel.ofDet Prod.fst, ?_⟩
  ext θ y₁
  simp only [Channel.comp_apply, Channel.ofDet_apply, adaptiveChannel_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y₁]
  · simp [← Finset.mul_sum, (K₂ y₁ θ).sum_eq_one]
  · intro y₁' _ hne
    have hne' : y₁ ≠ y₁' := Ne.symm hne
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ y₁) h

/-- A product channel `K₁.prod K₂` Blackwell-dominates its first factor `K₁`. -/
theorem Channel.prod_blackwellDominates_fst (K₁ : Channel Θ Y₁ R) (K₂ : Channel Θ Y₂ R) :
    (K₁.prod K₂).BlackwellDominates K₁ := by
  rw [← adaptiveChannel_const]
  exact adaptiveChannel_blackwellDominates_fst K₁ (fun _ => K₂)

/-- A product channel `K₁.prod K₂` Blackwell-dominates its second factor `K₂`. -/
theorem Channel.prod_blackwellDominates_snd (K₁ : Channel Θ Y₁ R) (K₂ : Channel Θ Y₂ R) :
    (K₁.prod K₂).BlackwellDominates K₂ := by
  classical
  refine ⟨Channel.ofDet Prod.snd, ?_⟩
  ext θ y₂
  simp only [Channel.comp_apply, Channel.ofDet_apply, Channel.prod_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single y₂]
  · simp [← Finset.sum_mul, (K₁ θ).sum_eq_one]
  · intro y₂' _ hne
    have hne' : y₂ ≠ y₂' := Ne.symm hne
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ y₂) h

/-- Product of two deterministic channels equals the deterministic channel of their pairing. -/
lemma Channel.ofDet_prod_ofDet [DecidableEq Y₁] [DecidableEq Y₂] (f : Θ → Y₁) (g : Θ → Y₂) :
    (Channel.ofDet (R := R) f).prod (Channel.ofDet (R := R) g) =
      Channel.ofDet (R := R) (fun θ => (f θ, g θ)) := by
  ext θ ⟨y₁, y₂⟩
  simp only [Channel.prod_apply, Channel.ofDet_apply, Prod.mk.injEq]
  by_cases h1 : y₁ = f θ <;> by_cases h2 : y₂ = g θ <;> simp [h1, h2]

/-- Summing out the second observation `y₂` recovers the stage-1 marginal distribution. -/
lemma adaptiveChannel_marginal_fst [Fintype Θ] (μ : ProbDist Θ R)
    (K₁ : Channel Θ Y₁ R) (K₂ : Y₁ → Channel Θ Y₂ R) (y₁ : Y₁) :
    ∑ y₂ : Y₂, (adaptiveChannel K₁ K₂).marginal μ (y₁, y₂) = K₁.marginal μ y₁ := by
  simp only [Channel.marginal_apply, adaptiveChannel_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp_rw [← mul_assoc, ← Finset.mul_sum, (K₂ y₁ θ).sum_eq_one, mul_one]

/-- Positive joint marginal probability at `(y₁, y₂)` implies positive stage-1 marginal at `y₁`. -/
lemma adaptiveChannel_marginal_fst_pos [Fintype Θ] (μ : ProbDist Θ R)
    (K₁ : Channel Θ Y₁ R) (K₂ : Y₁ → Channel Θ Y₂ R) {y₁ : Y₁} {y₂ : Y₂}
    (h : 0 < (adaptiveChannel K₁ K₂).marginal μ (y₁, y₂)) :
    0 < K₁.marginal μ y₁ := by
  rw [← adaptiveChannel_marginal_fst μ K₁ K₂ y₁]
  exact lt_of_lt_of_le h
    (Finset.single_le_sum (fun y₂' _ => ((adaptiveChannel K₁ K₂).marginal μ).nonneg (y₁, y₂'))
      (Finset.mem_univ y₂))

/-- Exact marginal factorization for an adaptive two-step channel:
`P(y₁, y₂) = P_{K₁}(y₁) * P_{K₂ y₁}(y₂ | y₁)`. -/
lemma adaptiveChannel_marginal_eq [Fintype Θ] (μ : ProbDist Θ R)
    (K₁ : Channel Θ Y₁ R) (K₂ : Y₁ → Channel Θ Y₂ R)
    (y₁ : Y₁) (hy₁ : 0 < K₁.marginal μ y₁) (y₂ : Y₂) :
    (adaptiveChannel K₁ K₂).marginal μ (y₁, y₂) =
      K₁.marginal μ y₁ * (K₂ y₁).marginal (K₁.posterior μ y₁ hy₁) y₂ := by
  calc (adaptiveChannel K₁ K₂).marginal μ (y₁, y₂)
      = ∑ θ : Θ, (μ θ * K₁ θ y₁) * K₂ y₁ θ y₂ := by
        simp only [Channel.marginal_apply, adaptiveChannel_apply, mul_assoc]
    _ = ∑ θ : Θ, (K₁.marginal μ y₁ * K₁.posterior μ y₁ hy₁ θ) * K₂ y₁ θ y₂ := by
        refine Finset.sum_congr rfl fun θ _ => ?_
        rw [Channel.bayes_rule μ K₁ y₁ hy₁ θ]
    _ = K₁.marginal μ y₁ * (K₂ y₁).marginal (K₁.posterior μ y₁ hy₁) y₂ := by
        simp only [mul_assoc, ← Finset.mul_sum]
        rfl

/-- Positive joint marginal probability at `(y₁, y₂)` implies positive conditional stage-2
marginal at `y₂` under the stage-1 posterior. -/
lemma adaptiveChannel_marginal_snd_pos [Fintype Θ] (μ : ProbDist Θ R)
    (K₁ : Channel Θ Y₁ R) (K₂ : Y₁ → Channel Θ Y₂ R)
    {y₁ : Y₁} {y₂ : Y₂} (hy₁ : 0 < K₁.marginal μ y₁)
    (h : 0 < (adaptiveChannel K₁ K₂).marginal μ (y₁, y₂)) :
    0 < (K₂ y₁).marginal (K₁.posterior μ y₁ hy₁) y₂ := by
  rw [adaptiveChannel_marginal_eq μ K₁ K₂ y₁ hy₁ y₂] at h
  exact pos_of_mul_pos_right h (le_of_lt hy₁)

/-- **Bayes Sequential Updating**: the joint posterior after observing `(y₁, y₂)` from
`adaptiveChannel K₁ K₂` equals updating the stage-1 posterior `K₁.posterior μ y₁ hy₁` on `y₂`
through `K₂ y₁`. -/
theorem adaptiveChannel_posterior_eq [Fintype Θ] (μ : ProbDist Θ R)
    (K₁ : Channel Θ Y₁ R) (K₂ : Y₁ → Channel Θ Y₂ R)
    (y₁ : Y₁) (y₂ : Y₂)
    (h : 0 < (adaptiveChannel K₁ K₂).marginal μ (y₁, y₂))
    (hy₁ : 0 < K₁.marginal μ y₁ := adaptiveChannel_marginal_fst_pos μ K₁ K₂ h)
    (hy₂ : 0 < (K₂ y₁).marginal (K₁.posterior μ y₁ hy₁) y₂ :=
      adaptiveChannel_marginal_snd_pos μ K₁ K₂ hy₁ h) :
    (adaptiveChannel K₁ K₂).posterior μ (y₁, y₂) h =
      (K₂ y₁).posterior (K₁.posterior μ y₁ hy₁) y₂ hy₂ := by
  ext θ
  simp only [Channel.posterior_apply, adaptiveChannel_apply,
    adaptiveChannel_marginal_eq μ K₁ K₂ y₁ hy₁ y₂]
  rw [div_mul_eq_mul_div, div_div, mul_assoc]

end AdaptiveAlgebra

/-! ### §2 Exact Lindley / Bayesian Optimal Experimental Design Chain Rule (`R := ℝ`) -/

section AdaptiveInformation

variable {Θ Y₁ Y₂ Y₂' : Type*} [Fintype Θ] [Fintype Y₁] [Fintype Y₂] [Fintype Y₂']

/-- Expected posterior information gain (Lindley utility) of the adaptive second probe `K₂`
following probe `K₁`: `𝔼_{y₁ ∼ P_{K₁}}[I(Θ; Y₂ | Y₁ = y₁)]`. -/
noncomputable def expectedAdaptiveInfoGain (μ : ProbDist Θ ℝ)
    (K₁ : Channel Θ Y₁ ℝ) (K₂ : Y₁ → Channel Θ Y₂ ℝ) : ℝ :=
  ∑ y₁ : Y₁, if h : 0 < K₁.marginal μ y₁ then
    K₁.marginal μ y₁ * mutualInfo (K₁.posterior μ y₁ h) (K₂ y₁)
  else 0

/-- **Adaptive Conditional Entropy Chain Rule**:
`H(Θ | Y₁, Y₂) = ∑ y₁, P(y₁) * H(Θ | Y₁ = y₁, Y₂)`. -/
theorem adaptive_condEntropy_eq (μ : ProbDist Θ ℝ)
    (K₁ : Channel Θ Y₁ ℝ) (K₂ : Y₁ → Channel Θ Y₂ ℝ) :
    condEntropy μ (adaptiveChannel K₁ K₂) =
      ∑ y₁ : Y₁, if h : 0 < K₁.marginal μ y₁ then
        K₁.marginal μ y₁ * condEntropy (K₁.posterior μ y₁ h) (K₂ y₁)
      else 0 := by
  rw [condEntropy_eq_sum_posterior_entropy, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  split_ifs with hy₁
  · rw [condEntropy_eq_sum_posterior_entropy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    by_cases h12 : 0 < (adaptiveChannel K₁ K₂).marginal μ (y₁, y₂)
    · have hy₂ : 0 < (K₂ y₁).marginal (K₁.posterior μ y₁ hy₁) y₂ :=
        adaptiveChannel_marginal_snd_pos μ K₁ K₂ hy₁ h12
      rw [dite_eq_left h12, dite_eq_left hy₂, adaptiveChannel_marginal_eq μ K₁ K₂ y₁ hy₁ y₂,
        adaptiveChannel_posterior_eq μ K₁ K₂ y₁ y₂ h12 hy₁ hy₂, mul_assoc]
    · have hnot : ¬ 0 < (K₂ y₁).marginal (K₁.posterior μ y₁ hy₁) y₂ := by
        intro hy₂
        exact h12 (by
          rw [adaptiveChannel_marginal_eq μ K₁ K₂ y₁ hy₁ y₂]
          exact mul_pos hy₁ hy₂)
      rw [dite_eq_right h12, dite_eq_right hnot, mul_zero]
  · refine Finset.sum_eq_zero fun y₂ _ => ?_
    have hnot : ¬ 0 < (adaptiveChannel K₁ K₂).marginal μ (y₁, y₂) := fun h12 =>
      hy₁ (adaptiveChannel_marginal_fst_pos μ K₁ K₂ h12)
    rw [dite_eq_right hnot]

/-- **Exact Adaptive Mutual Information Chain Rule** (Lindley / Bayesian Optimal Experimental
Design): `I(Θ; Y₁, Y₂) = I(Θ; Y₁) + 𝔼_{y₁}[I(Θ; Y₂ | Y₁ = y₁)]`. -/
theorem adaptive_mutualInfo_eq (μ : ProbDist Θ ℝ)
    (K₁ : Channel Θ Y₁ ℝ) (K₂ : Y₁ → Channel Θ Y₂ ℝ) :
    mutualInfo μ (adaptiveChannel K₁ K₂) =
      mutualInfo μ K₁ + expectedAdaptiveInfoGain μ K₁ K₂ := by
  have hgain : expectedAdaptiveInfoGain μ K₁ K₂ =
      condEntropy μ K₁ - condEntropy μ (adaptiveChannel K₁ K₂) := by
    unfold expectedAdaptiveInfoGain
    rw [condEntropy_eq_sum_posterior_entropy, adaptive_condEntropy_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    split_ifs with h
    · unfold mutualInfo
      ring
    · ring
  unfold mutualInfo
  linarith

/-- Expected adaptive information gain is always nonnegative. -/
lemma expectedAdaptiveInfoGain_nonneg (μ : ProbDist Θ ℝ)
    (K₁ : Channel Θ Y₁ ℝ) (K₂ : Y₁ → Channel Θ Y₂ ℝ) :
    0 ≤ expectedAdaptiveInfoGain μ K₁ K₂ := by
  unfold expectedAdaptiveInfoGain
  refine Finset.sum_nonneg fun y₁ _ => ?_
  split_ifs with h
  · exact mul_nonneg (le_of_lt h) (mutualInfo_nonneg _ _)
  · exact le_rfl

/-- Adding an adaptive second probe never decreases mutual information. -/
theorem mutualInfo_le_adaptive (μ : ProbDist Θ ℝ)
    (K₁ : Channel Θ Y₁ ℝ) (K₂ : Y₁ → Channel Θ Y₂ ℝ) :
    mutualInfo μ K₁ ≤ mutualInfo μ (adaptiveChannel K₁ K₂) := by
  rw [adaptive_mutualInfo_eq]
  linarith [expectedAdaptiveInfoGain_nonneg μ K₁ K₂]

/-- **Optimality of Greedy Step-2 Choice**: if for every positive-probability stage-1 outcome `y₁`,
probe `K₂' y₁` has at least as much posterior mutual information as `K₂ y₁`, then the adaptive
protocol using `K₂'` achieves at least as much total mutual information. -/
theorem adaptive_mutualInfo_mono_step2 (μ : ProbDist Θ ℝ)
    (K₁ : Channel Θ Y₁ ℝ) (K₂ : Y₁ → Channel Θ Y₂ ℝ) (K₂' : Y₁ → Channel Θ Y₂' ℝ)
    (hmono : ∀ (y₁ : Y₁) (h : 0 < K₁.marginal μ y₁),
      mutualInfo (K₁.posterior μ y₁ h) (K₂ y₁) ≤
        mutualInfo (K₁.posterior μ y₁ h) (K₂' y₁)) :
    mutualInfo μ (adaptiveChannel K₁ K₂) ≤
      mutualInfo μ (adaptiveChannel K₁ K₂') := by
  rw [adaptive_mutualInfo_eq, adaptive_mutualInfo_eq]
  refine add_le_add le_rfl ?_
  unfold expectedAdaptiveInfoGain
  refine Finset.sum_le_sum fun y₁ _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hmono y₁ h) (le_of_lt h)
  · exact le_rfl

/-- A point-mass (Dirac) prior carries zero mutual information with any channel. -/
lemma mutualInfo_dirac [DecidableEq Θ] (θ₀ : Θ) (K : Channel Θ Y₁ ℝ) :
    mutualInfo (ProbDist.dirac (R := ℝ) θ₀) K = 0 := by
  have h1 := mutualInfo_nonneg (ProbDist.dirac (R := ℝ) θ₀) K
  have h2 := mutualInfo_le_entropy_prior (ProbDist.dirac (R := ℝ) θ₀) K
  rw [entropy_dirac] at h2
  linarith

end AdaptiveInformation

/-! ### §3 Strict Value-of-Adaptivity Separation -/

section AdaptivitySeparation

/-- Underlying deterministic readout functions for the 4-hypothesis (`Bool × Bool`), 3-probe
binary separation family:
* `0` reads the first bit `p.1`;
* `1` reads `p.2` gated on `p.1 = false`;
* `2` reads `p.2` gated on `p.1 = true`. -/
def probeFun : Fin 3 → Bool × Bool → Bool
  | 0, p => p.1
  | 1, p => if !p.1 then p.2 else false
  | 2, p => if p.1 then p.2 else false

/-- The 3-probe binary deterministic channel family on `Bool × Bool`. -/
noncomputable def probeFamily (i : Fin 3) : Channel (Bool × Bool) Bool ℝ :=
  Channel.ofDet (probeFun i)

lemma probeFamily_zero :
    probeFamily 0 = Channel.ofDet (fun p : Bool × Bool => p.1) := rfl

lemma probeFamily_one :
    probeFamily 1 = Channel.ofDet (fun p : Bool × Bool => if !p.1 then p.2 else false) := rfl

lemma probeFamily_two :
    probeFamily 2 = Channel.ofDet (fun p : Bool × Bool => if p.1 then p.2 else false) := rfl

/-- The adaptive 2-probe protocol (`probeFamily 0`, then `probeFamily 1` if `false` else
`probeFamily 2`) equals the noiseless identity channel on `Bool × Bool`. -/
lemma adaptiveProbe_eq_ofDet_id :
    adaptiveChannel (probeFamily 0)
      (fun y₁ => if !y₁ then probeFamily 1 else probeFamily 2) =
      Channel.ofDet (R := ℝ) (id : Bool × Bool → Bool × Bool) := by
  ext ⟨a, b⟩ ⟨y₁, y₂⟩
  cases a <;> cases b <;> cases y₁ <;> cases y₂ <;>
    simp [adaptiveChannel_apply, probeFamily, probeFun, Channel.ofDet_apply]

/-- The adaptive 2-probe protocol achieves exact identifiability on `Bool × Bool`. -/
theorem adaptiveProbe_identifiable :
    (adaptiveChannel (probeFamily 0)
      (fun y₁ => if !y₁ then probeFamily 1 else probeFamily 2)).Identifiable := by
  rw [adaptiveProbe_eq_ofDet_id, Channel.identifiable_ofDet_iff]
  exact Function.injective_id

/-- The adaptive 2-probe protocol extracts the full `2 * log 2` nats of mutual information under
the uniform prior on `Bool × Bool`. -/
theorem adaptiveProbe_mutualInfo :
    mutualInfo (ProbDist.uniform (α := Bool × Bool) (R := ℝ))
      (adaptiveChannel (probeFamily 0)
        (fun y₁ => if !y₁ then probeFamily 1 else probeFamily 2)) =
      2 * Real.log 2 := by
  rw [adaptiveProbe_eq_ofDet_id, mutualInfo_ofDet_injective _ Function.injective_id,
    entropy_uniform]
  have hcard : (Fintype.card (Bool × Bool) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hcard, Real.log_pow]
  norm_num

/-- Every static 2-probe pair `(i, j)` fails to be identifiable on `Bool × Bool`. -/
theorem staticPair_not_identifiable (i j : Fin 3) :
    ¬ ((probeFamily i).prod (probeFamily j)).Identifiable := by
  simp only [probeFamily, Channel.ofDet_prod_ofDet, Channel.identifiable_ofDet_iff]
  fin_cases i <;> fin_cases j <;> decide

private lemma negMulLog_half : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
  simp only [Real.negMulLog, one_div, Real.log_inv]
  ring

private lemma negMulLog_quarter : Real.negMulLog (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  simp only [Real.negMulLog, one_div, Real.log_inv, h4, Real.log_pow]
  norm_num
  ring

/-- Every static 2-probe pair `(i, j)` achieves at most `(3 / 2) * log 2` nats of mutual
information under the uniform prior on `Bool × Bool`. -/
theorem staticPair_mutualInfo_le (i j : Fin 3) :
    mutualInfo (ProbDist.uniform (α := Bool × Bool) (R := ℝ))
      ((probeFamily i).prod (probeFamily j)) ≤ (3 / 2 : ℝ) * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hij : i = j
  · subst hij
    -- A repeated deterministic probe is a deterministic garbling of a single binary probe.
    have hgarb : (probeFamily i).prod (probeFamily i) =
        (Channel.ofDet (fun y : Bool => (y, y))).comp (probeFamily i) := by
      ext ⟨a, b⟩ ⟨y₁, y₂⟩
      simp only [probeFamily, Channel.prod_apply, Channel.comp_apply, Channel.ofDet_apply,
        Fintype.sum_bool, Prod.mk.injEq]
      cases probeFun i (a, b) <;> cases y₁ <;> cases y₂ <;> simp
    rw [hgarb]
    have h1 := mutualInfo_comp_le (ProbDist.uniform (α := Bool × Bool) (R := ℝ))
      (probeFamily i) (Channel.ofDet (fun y : Bool => (y, y)))
    have h2 : mutualInfo (ProbDist.uniform (α := Bool × Bool) (R := ℝ)) (probeFamily i) ≤
        Real.log (Fintype.card Bool) :=
      le_trans
        (mutualInfo_le_entropy_marginal (ProbDist.uniform (α := Bool × Bool) (R := ℝ))
          (probeFamily i))
        (entropy_le_log_card _)
    have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
    rw [hcard] at h2
    linarith
  · -- For all six distinct pairs `i ≠ j`, the marginal has exact weights `{1/2, 1/4, 1/4, 0}`.
    refine le_trans (mutualInfo_le_entropy_marginal _ _) ?_
    have hent : entropy (((probeFamily i).prod (probeFamily j)).marginal
        (ProbDist.uniform (α := Bool × Bool) (R := ℝ))) = (3 / 2 : ℝ) * Real.log 2 := by
      unfold entropy
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Channel.marginal_apply,
        ProbDist.uniform_apply, Channel.prod_apply, probeFamily, Channel.ofDet_apply]
      have hcard : (Fintype.card (Bool × Bool) : ℝ) = 4 := by norm_num
      rw [hcard]
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
      all_goals
        simp only [probeFun]
        norm_num [Real.negMulLog_zero, negMulLog_half, negMulLog_quarter]
        ring
    linarith

/-- **Strict Value-of-Adaptivity Separation**: on the 4-hypothesis, 3-probe family `probeFamily`,
the 2-step adaptive protocol achieves full identifiability and `2 * log 2` nats of mutual
information, strictly beating every static 2-probe pair `(i, j)` in both identifiability and
mutual information (`≤ (3 / 2) * log 2 < 2 * log 2`). -/
theorem adaptive_strictly_beats_all_static_pairs :
    let μ : ProbDist (Bool × Bool) ℝ := ProbDist.uniform
    let K_adapt := adaptiveChannel (probeFamily 0)
      (fun y₁ => if !y₁ then probeFamily 1 else probeFamily 2)
    K_adapt.Identifiable ∧
    mutualInfo μ K_adapt = 2 * Real.log 2 ∧
    ∀ i j : Fin 3,
      ¬ ((probeFamily i).prod (probeFamily j)).Identifiable ∧
      mutualInfo μ ((probeFamily i).prod (probeFamily j)) ≤ (3 / 2 : ℝ) * Real.log 2 ∧
      mutualInfo μ ((probeFamily i).prod (probeFamily j)) < mutualInfo μ K_adapt := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨adaptiveProbe_identifiable, adaptiveProbe_mutualInfo, fun i j => ?_⟩
  have hle := staticPair_mutualInfo_le i j
  refine ⟨staticPair_not_identifiable i j, hle, ?_⟩
  rw [adaptiveProbe_mutualInfo]
  linarith

end AdaptivitySeparation

/-! ### §4 Dual-Process / Dual-Channel (Behavior + Language) Framework -/

section DualChannelAlgebra

variable {Θ Ψ_b Ψ_l Y_b Y_l R : Type*} [Fintype Y_b] [Fintype Y_l]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Dual-channel observation model combining a behavioral channel `K_beh : Channel (Θ × Ψ_b) Y_b R`
and a language/reporting channel `K_lang : Channel (Θ × Ψ_l) Y_l R` driven by a shared latent value
`θ : Θ` and separate modality biases `(ψ_b, ψ_l) : Ψ_b × Ψ_l`. -/
def dualChannel (K_beh : Channel (Θ × Ψ_b) Y_b R) (K_lang : Channel (Θ × Ψ_l) Y_l R) :
    Channel (Θ × (Ψ_b × Ψ_l)) (Y_b × Y_l) R where
  kernel x := (K_beh (x.1, x.2.1)).prod (K_lang (x.1, x.2.2))

@[simp]
lemma dualChannel_apply (K_beh : Channel (Θ × Ψ_b) Y_b R) (K_lang : Channel (Θ × Ψ_l) Y_l R)
    (x : Θ × (Ψ_b × Ψ_l)) (y : Y_b × Y_l) :
    dualChannel K_beh K_lang x y = K_beh (x.1, x.2.1) y.1 * K_lang (x.1, x.2.2) y.2 := rfl

/-- **Independent Marginalization Factorization** (`ℝ`-free): when behavioral bias `ψ_b ∼ ν_b`
and language bias `ψ_l ∼ ν_l` are independent, marginalizing `dualChannel` over `ν_b ⊗ ν_l`
factorizes cleanly into the product of the two marginalized channels. -/
theorem dualChannel_marginalizePsi_eq_prod [Fintype Ψ_b] [Fintype Ψ_l]
    (K_beh : Channel (Θ × Ψ_b) Y_b R) (K_lang : Channel (Θ × Ψ_l) Y_l R)
    (ν_b : ProbDist Ψ_b R) (ν_l : ProbDist Ψ_l R) :
    (dualChannel K_beh K_lang).marginalizePsi (ν_b.prod ν_l) =
      (K_beh.marginalizePsi ν_b).prod (K_lang.marginalizePsi ν_l) := by
  ext θ ⟨y_b, y_l⟩
  simp only [Channel.marginalizePsi_apply, Channel.prod_apply, ProbDist.prod_apply,
    dualChannel_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ψ_b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ_l _ => by ring

end DualChannelAlgebra

section DualChannelInformation

variable {Θ Ψ_b Ψ_l Y_b Y_l : Type*}
variable [Fintype Θ] [Fintype Ψ_b] [Fintype Ψ_l] [Fintype Y_b] [Fintype Y_l]

/-- Adding an independently biased language channel to behavior never decreases mutual information
about `θ`. -/
theorem mutualInfo_dual_ge_beh
    (μ : ProbDist Θ ℝ) (ν_b : ProbDist Ψ_b ℝ) (ν_l : ProbDist Ψ_l ℝ)
    (K_beh : Channel (Θ × Ψ_b) Y_b ℝ) (K_lang : Channel (Θ × Ψ_l) Y_l ℝ) :
    mutualInfo μ (K_beh.marginalizePsi ν_b) ≤
      mutualInfo μ ((dualChannel K_beh K_lang).marginalizePsi (ν_b.prod ν_l)) := by
  rw [dualChannel_marginalizePsi_eq_prod]
  exact mutualInfo_le_of_blackwellDominates μ (Channel.prod_blackwellDominates_fst _ _)

/-- Adding an independently biased behavioral channel to language never decreases mutual
information about `θ`. -/
theorem mutualInfo_dual_ge_lang
    (μ : ProbDist Θ ℝ) (ν_b : ProbDist Ψ_b ℝ) (ν_l : ProbDist Ψ_l ℝ)
    (K_beh : Channel (Θ × Ψ_b) Y_b ℝ) (K_lang : Channel (Θ × Ψ_l) Y_l ℝ) :
    mutualInfo μ (K_lang.marginalizePsi ν_l) ≤
      mutualInfo μ ((dualChannel K_beh K_lang).marginalizePsi (ν_b.prod ν_l)) := by
  rw [dualChannel_marginalizePsi_eq_prod]
  exact mutualInfo_le_of_blackwellDominates μ (Channel.prod_blackwellDominates_snd _ _)

/-- Exact decomposition of dual-channel mutual information into behavioral mutual information plus
expected residual information carried by the language channel after observing behavior. -/
theorem mutualInfo_dual_eq_beh_add_gain
    (μ : ProbDist Θ ℝ) (ν_b : ProbDist Ψ_b ℝ) (ν_l : ProbDist Ψ_l ℝ)
    (K_beh : Channel (Θ × Ψ_b) Y_b ℝ) (K_lang : Channel (Θ × Ψ_l) Y_l ℝ) :
    mutualInfo μ ((dualChannel K_beh K_lang).marginalizePsi (ν_b.prod ν_l)) =
      mutualInfo μ (K_beh.marginalizePsi ν_b) +
        expectedAdaptiveInfoGain μ (K_beh.marginalizePsi ν_b)
          (fun _ => K_lang.marginalizePsi ν_l) := by
  rw [dualChannel_marginalizePsi_eq_prod, ← adaptiveChannel_const, adaptive_mutualInfo_eq]

end DualChannelInformation

section DualChannelWitness

/-- Binary erasure / sycophancy channel: reveals `some θ` when the modality is unbiased
(`ψ = false`), and outputs the uninformative erasure token `none` when biased (`ψ = true`). -/
noncomputable def erasureBiasChannel : Channel (Bool × Bool) (Option Bool) ℝ :=
  Channel.ofDet (fun p : Bool × Bool => if p.2 then none else some p.1)

private lemma erasure_marginalize_none (θ : Bool) :
    erasureBiasChannel.marginalizePsi (ProbDist.uniform (α := Bool) (R := ℝ)) θ none =
      (1 / 2 : ℝ) := by
  simp only [Channel.marginalizePsi_apply, ProbDist.uniform_apply, erasureBiasChannel,
    Channel.ofDet_apply, Fintype.sum_bool]
  norm_num

private lemma erasure_marginalize_some (θ b : Bool) :
    erasureBiasChannel.marginalizePsi (ProbDist.uniform (α := Bool) (R := ℝ)) θ (some b) =
      if b = θ then (1 / 2 : ℝ) else 0 := by
  simp only [Channel.marginalizePsi_apply, ProbDist.uniform_apply, erasureBiasChannel,
    Channel.ofDet_apply, Fintype.sum_bool]
  cases θ <;> cases b <;> norm_num

private lemma erasure_marginal_none :
    (erasureBiasChannel.marginalizePsi (ProbDist.uniform (α := Bool) (R := ℝ))).marginal
      (ProbDist.uniform (α := Bool) (R := ℝ)) none = (1 / 2 : ℝ) := by
  simp only [Channel.marginal_apply, ProbDist.uniform_apply, Fintype.sum_bool,
    erasure_marginalize_none]
  norm_num

private lemma erasure_marginal_some (b : Bool) :
    (erasureBiasChannel.marginalizePsi (ProbDist.uniform (α := Bool) (R := ℝ))).marginal
      (ProbDist.uniform (α := Bool) (R := ℝ)) (some b) = (1 / 4 : ℝ) := by
  simp only [Channel.marginal_apply, ProbDist.uniform_apply, Fintype.sum_bool,
    erasure_marginalize_some]
  cases b <;> norm_num

private lemma erasure_posterior_none
    (h : 0 < (erasureBiasChannel.marginalizePsi (ProbDist.uniform (α := Bool) (R := ℝ))).marginal
      (ProbDist.uniform (α := Bool) (R := ℝ)) none) :
    (erasureBiasChannel.marginalizePsi (ProbDist.uniform (α := Bool) (R := ℝ))).posterior
      (ProbDist.uniform (α := Bool) (R := ℝ)) none h = ProbDist.uniform := by
  ext θ
  simp only [Channel.posterior_apply, ProbDist.uniform_apply, erasure_marginalize_none,
    erasure_marginal_none]
  norm_num

private lemma erasure_posterior_some (b : Bool)
    (h : 0 < (erasureBiasChannel.marginalizePsi (ProbDist.uniform (α := Bool) (R := ℝ))).marginal
      (ProbDist.uniform (α := Bool) (R := ℝ)) (some b)) :
    (erasureBiasChannel.marginalizePsi (ProbDist.uniform (α := Bool) (R := ℝ))).posterior
      (ProbDist.uniform (α := Bool) (R := ℝ)) (some b) h = ProbDist.dirac b := by
  ext θ
  simp only [Channel.posterior_apply, ProbDist.uniform_apply, ProbDist.dirac_apply,
    erasure_marginalize_some, erasure_marginal_some]
  cases θ <;> cases b <;> norm_num

private lemma erasure_condEntropy :
    condEntropy (ProbDist.uniform (α := Bool) (R := ℝ))
      (erasureBiasChannel.marginalizePsi (ProbDist.uniform (α := Bool) (R := ℝ))) =
      (1 / 2 : ℝ) * Real.log 2 := by
  rw [condEntropy_eq_sum_posterior_entropy, Fintype.sum_option, Fintype.sum_bool]
  have hnone : 0 < (erasureBiasChannel.marginalizePsi
      (ProbDist.uniform (α := Bool) (R := ℝ))).marginal
      (ProbDist.uniform (α := Bool) (R := ℝ)) none := by
    rw [erasure_marginal_none]; norm_num
  have htrue : 0 < (erasureBiasChannel.marginalizePsi
      (ProbDist.uniform (α := Bool) (R := ℝ))).marginal
      (ProbDist.uniform (α := Bool) (R := ℝ)) (some true) := by
    rw [erasure_marginal_some]; norm_num
  have hfalse : 0 < (erasureBiasChannel.marginalizePsi
      (ProbDist.uniform (α := Bool) (R := ℝ))).marginal
      (ProbDist.uniform (α := Bool) (R := ℝ)) (some false) := by
    rw [erasure_marginal_some]; norm_num
  rw [dite_eq_left hnone, dite_eq_left htrue, dite_eq_left hfalse, erasure_posterior_none hnone,
    erasure_posterior_some true htrue, erasure_posterior_some false hfalse,
    erasure_marginal_none, entropy_uniform, entropy_dirac, entropy_dirac]
  have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
  rw [hcard]
  ring

private lemma erasure_mutualInfo :
    mutualInfo (ProbDist.uniform (α := Bool) (R := ℝ))
      (erasureBiasChannel.marginalizePsi (ProbDist.uniform (α := Bool) (R := ℝ))) =
      (1 / 2 : ℝ) * Real.log 2 := by
  unfold mutualInfo
  rw [entropy_uniform, erasure_condEntropy]
  have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
  rw [hcard]
  ring

/-- **Dual-Channel Breaks Double Bias**: with orthogonal behavioral bias `ψ_b` and language bias
`ψ_l` (each independently erasing the true bit `θ` with probability `1/2`):
* each single channel is noisy and achieves only `(1 / 2) * log 2 < log 2` nats;
* combining behavior and language via `dualChannel` yields `(3 / 4) * log 2` nats, strictly
  exceeding `max I_beh I_lang`, and strictly reduces conditional entropy from `(1 / 2) * log 2` to
  `(1 / 4) * log 2`;
* whenever behavior is erased (`y_b = none`), the behavioral posterior remains completely flat
  (`ProbDist.uniform`), while an unerased language report (`y_l = some θ`) collapses the dual
  posterior to exact point-mass identification `ProbDist.dirac θ`. -/
theorem dual_channel_breaks_double_bias :
    let μ : ProbDist Bool ℝ := ProbDist.uniform
    let M_beh := erasureBiasChannel.marginalizePsi μ
    let M_lang := erasureBiasChannel.marginalizePsi μ
    let M_dual := (dualChannel erasureBiasChannel erasureBiasChannel).marginalizePsi (μ.prod μ)
    mutualInfo μ M_beh = (1 / 2 : ℝ) * Real.log 2 ∧
    mutualInfo μ M_beh < Real.log 2 ∧
    mutualInfo μ M_lang = (1 / 2 : ℝ) * Real.log 2 ∧
    mutualInfo μ M_lang < Real.log 2 ∧
    mutualInfo μ M_dual = (3 / 4 : ℝ) * Real.log 2 ∧
    max (mutualInfo μ M_beh) (mutualInfo μ M_lang) < mutualInfo μ M_dual ∧
    condEntropy μ M_dual < min (condEntropy μ M_beh) (condEntropy μ M_lang) ∧
    (∀ (θ : Bool) (h_beh : 0 < M_beh.marginal μ none)
        (h_dual : 0 < M_dual.marginal μ (none, some θ)),
      M_beh.posterior μ none h_beh = ProbDist.uniform ∧
      M_dual.posterior μ (none, some θ) h_dual = ProbDist.dirac θ) := by
  intro μ M_beh M_lang M_dual
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hI_single : mutualInfo μ M_beh = (1 / 2 : ℝ) * Real.log 2 := erasure_mutualInfo
  have hH_single : condEntropy μ M_beh = (1 / 2 : ℝ) * Real.log 2 := erasure_condEntropy
  have hI_dual : mutualInfo μ M_dual = (3 / 4 : ℝ) * Real.log 2 := by
    change mutualInfo μ
      ((dualChannel erasureBiasChannel erasureBiasChannel).marginalizePsi (μ.prod μ)) = _
    rw [mutualInfo_dual_eq_beh_add_gain, hI_single]
    unfold expectedAdaptiveInfoGain
    rw [Fintype.sum_option, Fintype.sum_bool]
    have hnone : 0 < M_beh.marginal μ none := by rw [erasure_marginal_none]; norm_num
    have htrue : 0 < M_beh.marginal μ (some true) := by rw [erasure_marginal_some]; norm_num
    have hfalse : 0 < M_beh.marginal μ (some false) := by rw [erasure_marginal_some]; norm_num
    rw [dite_eq_left hnone, dite_eq_left htrue, dite_eq_left hfalse, erasure_posterior_none hnone,
      erasure_posterior_some true htrue, erasure_posterior_some false hfalse,
      erasure_marginal_none, mutualInfo_dirac, mutualInfo_dirac, hI_single]
    ring
  have hH_dual : condEntropy μ M_dual = (1 / 4 : ℝ) * Real.log 2 := by
    have h1 : mutualInfo μ M_dual = entropy μ - condEntropy μ M_dual := rfl
    rw [hI_dual, entropy_uniform] at h1
    have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
    rw [hcard] at h1
    linarith
  refine ⟨hI_single, by linarith, hI_single, by linarith, hI_dual, ?_, ?_, ?_⟩
  · rw [hI_single, hI_dual, max_self]
    linarith
  · rw [hH_single, hH_dual, min_self]
    linarith
  · intro θ h_beh h_dual
    refine ⟨erasure_posterior_none h_beh, ?_⟩
    have hMdual_eq : M_dual = adaptiveChannel M_beh (fun _ => M_lang) := by
      change (dualChannel erasureBiasChannel erasureBiasChannel).marginalizePsi (μ.prod μ) = _
      rw [dualChannel_marginalizePsi_eq_prod, ← adaptiveChannel_const]
    have h_adapt : 0 < (adaptiveChannel M_beh (fun _ => M_lang)).marginal μ (none, some θ) := by
      simpa [hMdual_eq] using h_dual
    have h_post_eq : M_dual.posterior μ (none, some θ) h_dual =
        (adaptiveChannel M_beh (fun _ => M_lang)).posterior μ (none, some θ) h_adapt := by
      ext b
      simp only [Channel.posterior_apply, hMdual_eq]
    rw [h_post_eq]
    have h_snd : 0 < M_lang.marginal (M_beh.posterior μ none h_beh) (some θ) :=
      adaptiveChannel_marginal_snd_pos μ M_beh (fun _ => M_lang) h_beh h_adapt
    rw [adaptiveChannel_posterior_eq μ M_beh (fun _ => M_lang) none (some θ) h_adapt h_beh h_snd]
    have h_unif : M_beh.posterior μ none h_beh = μ := erasure_posterior_none h_beh
    have h_snd' : 0 < M_lang.marginal μ (some θ) := by
      rw [← h_unif]; exact h_snd
    have h_rew : M_lang.posterior (M_beh.posterior μ none h_beh) (some θ) h_snd =
        M_lang.posterior μ (some θ) h_snd' := by
      ext b
      simp only [Channel.posterior_apply, h_unif]
    rw [h_rew]
    exact erasure_posterior_some θ h_snd'

end DualChannelWitness

end Rati.Learning
