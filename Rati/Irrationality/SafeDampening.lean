/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Identifiability
import Rati.Irrationality.TimeInconsistency

/-!
# Safe Non-Paternalistic Debiasing, Credal Improvement, and Voluntary Commitment

Formalizes when an assistant can safely help a potentially irrational human without knowing their
true preference parameter `θ` (avoiding paternalistic overreach under reward–irrationality
confounding):

## Main definitions & results

1. **Non-Paternalistic Safe Improvement & Credal / Maximin Framework**:
   * `ConsistentJoint`, `ConsistentTheta`: exact sets of joint `(θ, ψ)` pairs and reward types `θ`
     consistent with positive prior mass and positive observation likelihood under a joint channel
     `K : Channel (Θ × Ψ) Y R`, proved equivalent to exact Bayesian posterior support
     (`mem_consistentJoint_iff_posterior_pos`, `mem_consistentTheta_iff_marginal_posterior_pos`)
     and weak inclusion under additional probe channels (`consistentTheta_prod_subset_left`).
   * `SafelyImproves`, `StrictlySafelyImproves`: a policy `π` safely improves over baseline `b₀`
     on a plausible reward set `C : Set Θ` if it never lowers `MDP.policyVal` for ANY `θ ∈ C` and
     ANY state `s : S`, with reflexivity (`safelyImproves_refl`), transitivity
     (`safelyImproves_trans`), antitonicity in `C` (`safelyImproves_anti`), and regret
     characterization (`safelyImproves_iff_regret_le`).
   * `worstCaseGain`, `worstCaseGain_nonneg_iff_safelyImproves`, `maximin_safelyImproves`,
     `exists_maximin_safelyImproves`, `maximin_strictlySafelyImproves_of_exists`: any candidate
     maximizing worst-case gain over `C × S` (from a finite candidate set containing `b₀`) achieves
     nonnegative worst-case gain and automatically satisfies `SafelyImproves`.
2. **Paternalistic Overreach Counterexample Under Confounding**:
   * Explicit 2-state myopic-trap URMDP `effortTrapURMDP` (`γ = 1/2`) separating health-seekers
     (`θ = true`) from rest-seekers (`θ = false`), with rational (`ψ = false`, `γ = 1/2`) and
     myopic (`ψ = true`, `γ' = 0`) planners.
   * `paternalistic_debiasing_can_harm`: observing `rest` (`false`) leaves both `(true, myopic)`
     and `(false, rational)` consistent (`ConsistentTheta = Set.univ`); forcing `effort` strictly
     helps `θ = true` (`4 → 20`) while strictly harming `θ = false` (`20 → 0`), violating
     `SafelyImproves`.
   * `no_strict_safe_override_myopicTrap`: in fact, NO static policy override can strictly safely
     improve over `rest` under confounding.
3. **Optimal Replanning with Correct Transitions**:
   * `optimal_replanning_dominates_false_belief` & `belief_correction_safely_improves`
     for a finite URMDP
     `U` and ANY false transition belief `P_hat`, disclosing the true dynamics `U.trans` (moving
     from `falseBeliefPolicy U P_hat θ` to `falseBeliefPolicy U U.trans θ = (U.toMDP θ).optPolicy`)
     weakly improves true MDP value for EVERY `θ` and EVERY state `s`.
   * `belief_correction_strictly_improves_riskyDoor`: on `riskyDoorURMDP` with inverted beliefs
     `doorBeliefTrans true`, information disclosure simultaneously strictly improves BOTH
     preference types (`0 → 10` for `θ = true`, `-10 → 0` for `θ = false`) while causing zero harm
     to already-informed agents (`10 → 10` and `0 → 0`).
4. **Non-Tempting Commitment Menus (`ℝ`-Free)**:
   * `optIn_commitment_safely_improves`: general `ℝ`-free theorem over ANY linearly ordered field
     `R` proving that adding a non-tempting voluntary Day-0 commitment option (`r_commit ≤ r_free`)
     with unchanged outside option and continuation weakly improves `sophQHVal`
     for `β ∈ (0, 1]`, strictly when the agent strictly opts in.
   * `optIn_commitment_dominates_coercion`: concrete `ℝ`-free separation on `CommitmentState`
     comparing `statusQuoCommitmentMDP`, `coerciveCommitmentMDP`, and `optInCommitmentMDP c`
     (`0 ≤ c < 2`, with `optInCommitmentMDP 1 true = commitmentMDP`): across ALL FOUR
     `(θ, β) ∈ Bool × {1, 1/2}` types, voluntary opt-in commitment weakly improves every type and
     strictly helps the sophisticated present-biased health-seeker (`6 → 10 - c`), whereas
     coercive debiasing strictly harms both rest-seeker types (`6 → 0`).
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ## Part 1: Non-Paternalistic Safe Improvement & Credal / Maximin Framework -/

section CredalConsistency

variable {Θ Ψ Y Z R : Type*} [Fintype Θ] [Fintype Ψ] [Fintype Y] [Fintype Z]
variable [Field R] [LinearOrder R]

/-- The set of joint `(θ, ψ)` hypotheses consistent with independent priors `μ, ν` and observation
`y` under joint channel `K`: strictly positive prior mass and strictly positive likelihood. -/
def ConsistentJoint (μ : ProbDist Θ R) (ν : ProbDist Ψ R)
    (K : Channel (Θ × Ψ) Y R) (y : Y) : Set (Θ × Ψ) :=
  {p | 0 < μ p.1 ∧ 0 < ν p.2 ∧ 0 < K p y}

/-- The credal set of reward parameters `θ` consistent with observation `y` under priors `μ, ν`
and joint channel `K` (projection of `ConsistentJoint` onto `Θ`). -/
def ConsistentTheta (μ : ProbDist Θ R) (ν : ProbDist Ψ R)
    (K : Channel (Θ × Ψ) Y R) (y : Y) : Set Θ :=
  {θ | ∃ ψ, 0 < μ θ ∧ 0 < ν ψ ∧ 0 < K (θ, ψ) y}

@[simp]
lemma mem_consistentJoint_iff (μ : ProbDist Θ R) (ν : ProbDist Ψ R)
    (K : Channel (Θ × Ψ) Y R) (y : Y) (p : Θ × Ψ) :
    p ∈ ConsistentJoint μ ν K y ↔ 0 < μ p.1 ∧ 0 < ν p.2 ∧ 0 < K p y := Iff.rfl

@[simp]
lemma mem_consistentTheta_iff (μ : ProbDist Θ R) (ν : ProbDist Ψ R)
    (K : Channel (Θ × Ψ) Y R) (y : Y) (θ : Θ) :
    θ ∈ ConsistentTheta μ ν K y ↔ ∃ ψ, 0 < μ θ ∧ 0 < ν ψ ∧ 0 < K (θ, ψ) y := Iff.rfl

lemma consistentTheta_eq_fst_image (μ : ProbDist Θ R) (ν : ProbDist Ψ R)
    (K : Channel (Θ × Ψ) Y R) (y : Y) :
    ConsistentTheta μ ν K y = Prod.fst '' ConsistentJoint μ ν K y := by
  ext θ
  constructor
  · rintro ⟨ψ, hμ, hν, hK⟩
    exact ⟨(θ, ψ), ⟨hμ, hν, hK⟩, rfl⟩
  · rintro ⟨⟨θ', ψ⟩, ⟨hμ, hν, hK⟩, rfl⟩
    exact ⟨ψ, hμ, hν, hK⟩

section OrderedConsistency

variable [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
private lemma pos_left_of_mul_pos {a b : R} (ha : 0 ≤ a) (hab : 0 < a * b) :
    0 < a := by
  rcases lt_or_eq_of_le ha with hpos | rfl
  · exact hpos
  · simp at hab

omit [IsStrictOrderedRing R] in
private lemma pos_right_of_mul_pos {a b : R} (hb : 0 ≤ b) (hab : 0 < a * b) :
    0 < b := by
  rcases lt_or_eq_of_le hb with hpos | rfl
  · exact hpos
  · simp at hab

/-- `ConsistentJoint` coincides with the exact support of the joint Bayesian posterior
`K.posterior (μ.prod ν) y hy`. -/
lemma mem_consistentJoint_iff_posterior_pos (μ : ProbDist Θ R) (ν : ProbDist Ψ R)
    (K : Channel (Θ × Ψ) Y R) (y : Y) (hy : 0 < K.marginal (μ.prod ν) y) (p : Θ × Ψ) :
    p ∈ ConsistentJoint μ ν K y ↔ 0 < K.posterior (μ.prod ν) y hy p := by
  simp only [mem_consistentJoint_iff, Channel.posterior_apply, ProbDist.prod_apply]
  rw [div_pos_iff_of_pos_right hy]
  constructor
  · rintro ⟨hμ, hν, hK⟩
    exact mul_pos (mul_pos hμ hν) hK
  · intro hprod
    have hμν : 0 < μ p.1 * ν p.2 :=
      pos_left_of_mul_pos (mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)) hprod
    have hK : 0 < K p y := pos_right_of_mul_pos ((K p).nonneg y) hprod
    exact ⟨pos_left_of_mul_pos (μ.nonneg p.1) hμν,
      pos_right_of_mul_pos (ν.nonneg p.2) hμν, hK⟩

/-- `ConsistentTheta` coincides with the exact support of the marginalized Bayesian posterior
`(K.marginalizePsi ν).posterior μ y hy`. -/
lemma mem_consistentTheta_iff_marginal_posterior_pos (μ : ProbDist Θ R) (ν : ProbDist Ψ R)
    (K : Channel (Θ × Ψ) Y R) (y : Y)
    (hy : 0 < (K.marginalizePsi ν).marginal μ y) (θ : Θ) :
    θ ∈ ConsistentTheta μ ν K y ↔ 0 < (K.marginalizePsi ν).posterior μ y hy θ := by
  simp only [mem_consistentTheta_iff, Channel.posterior_apply, Channel.marginalizePsi_apply]
  rw [div_pos_iff_of_pos_right hy]
  constructor
  · rintro ⟨ψ, hμ, hν, hK⟩
    have hterm : 0 < ν ψ * K (θ, ψ) y := mul_pos hν hK
    have hsum : 0 < ∑ ψ' : Ψ, ν ψ' * K (θ, ψ') y :=
      lt_of_lt_of_le hterm (Finset.single_le_sum
        (fun ψ' _ => mul_nonneg (ν.nonneg ψ') ((K (θ, ψ')).nonneg y)) (Finset.mem_univ ψ))
    exact mul_pos hμ hsum
  · intro hprod
    have hsum_nn : 0 ≤ ∑ ψ' : Ψ, ν ψ' * K (θ, ψ') y :=
      Finset.sum_nonneg fun ψ' _ => mul_nonneg (ν.nonneg ψ') ((K (θ, ψ')).nonneg y)
    have hμ : 0 < μ θ := pos_left_of_mul_pos (μ.nonneg θ) hprod
    have hsum : 0 < ∑ ψ' : Ψ, ν ψ' * K (θ, ψ') y := pos_right_of_mul_pos hsum_nn hprod
    by_contra hno
    push Not at hno
    have hzero : ∑ ψ' : Ψ, ν ψ' * K (θ, ψ') y = 0 := by
      refine Finset.sum_eq_zero fun ψ' _ => ?_
      rcases lt_or_eq_of_le (ν.nonneg ψ') with hν | hν0
      · have hKle := hno ψ' hμ hν
        have hK0 : K (θ, ψ') y = 0 := le_antisymm hKle ((K (θ, ψ')).nonneg y)
        simp [hK0]
      · simp [← hν0]
    linarith

/-- Adding an independent probe channel `K₂` monotonically shrinks `ConsistentJoint`. -/
lemma consistentJoint_prod_subset_left (μ : ProbDist Θ R) (ν : ProbDist Ψ R)
    (K₁ : Channel (Θ × Ψ) Y R) (K₂ : Channel (Θ × Ψ) Z R) (y₁ : Y) (y₂ : Z) :
    ConsistentJoint μ ν (K₁.prod K₂) (y₁, y₂) ⊆ ConsistentJoint μ ν K₁ y₁ := by
  rintro p ⟨hμ, hν, hK⟩
  simp only [Channel.prod_apply] at hK
  exact ⟨hμ, hν, pos_left_of_mul_pos ((K₁ p).nonneg y₁) hK⟩

/-- Adding an independent probe channel `K₂` monotonically shrinks the credal reward set
`ConsistentTheta`. -/
lemma consistentTheta_prod_subset_left (μ : ProbDist Θ R) (ν : ProbDist Ψ R)
    (K₁ : Channel (Θ × Ψ) Y R) (K₂ : Channel (Θ × Ψ) Z R) (y₁ : Y) (y₂ : Z) :
    ConsistentTheta μ ν (K₁.prod K₂) (y₁, y₂) ⊆ ConsistentTheta μ ν K₁ y₁ := by
  rintro θ ⟨ψ, hμ, hν, hK⟩
  simp only [Channel.prod_apply] at hK
  exact ⟨ψ, hμ, hν, pos_left_of_mul_pos ((K₁ (θ, ψ)).nonneg y₁) hK⟩

omit [IsStrictOrderedRing R] in
/-- A single supported bias with full likelihood support keeps every prior-supported
reward type possible, even when a long observation makes it very unlikely. -/
theorem consistentTheta_of_full_support (μ : ProbDist Θ R) (ν : ProbDist Ψ R)
    (K : Channel (Θ × Ψ) Y R) (ψ : Ψ) (hψ : 0 < ν ψ) (h : ∀ θ y, 0 < K (θ, ψ) y) (y : Y) :
    ConsistentTheta μ ν K y = {θ | 0 < μ θ} := by
  ext θ
  exact ⟨fun ⟨_, hμ, _, _⟩ => hμ, fun hμ => ⟨ψ, hμ, hψ, h θ y⟩⟩

end OrderedConsistency

end CredalConsistency

section SafeImprovement

variable {S A Θ : Type*} [Fintype S] [Fintype A] [Fintype Θ] [Nonempty S]

/-- **Non-Paternalistic Safe Improvement**: policy `π` safely improves over baseline `b₀` across
credal reward set `C : Set Θ` if it never reduces true MDP value `V_θ(s)` for ANY plausible reward
`θ ∈ C` and ANY state `s : S`. -/
def SafelyImproves (U : URMDP S A Θ ℝ) (C : Set Θ) (b₀ π : Policy S A ℝ) : Prop :=
  ∀ θ ∈ C, ∀ s : S, (U.toMDP θ).policyVal b₀ s ≤ (U.toMDP θ).policyVal π s

/-- **Strict Non-Paternalistic Safe Improvement**: `π` safely improves over `b₀` on `C` AND
strictly improves true MDP value for at least one plausible reward `θ ∈ C` and state `s : S`. -/
def StrictlySafelyImproves (U : URMDP S A Θ ℝ) (C : Set Θ) (b₀ π : Policy S A ℝ) : Prop :=
  SafelyImproves U C b₀ π ∧
    ∃ θ ∈ C, ∃ s : S, (U.toMDP θ).policyVal b₀ s < (U.toMDP θ).policyVal π s

lemma safelyImproves_refl (U : URMDP S A Θ ℝ) (C : Set Θ) (b₀ : Policy S A ℝ) :
    SafelyImproves U C b₀ b₀ :=
  fun _ _ _ => le_rfl

lemma safelyImproves_trans {U : URMDP S A Θ ℝ} {C : Set Θ} {π₁ π₂ π₃ : Policy S A ℝ}
    (h₁₂ : SafelyImproves U C π₁ π₂) (h₂₃ : SafelyImproves U C π₂ π₃) :
    SafelyImproves U C π₁ π₃ :=
  fun θ hθ s => le_trans (h₁₂ θ hθ s) (h₂₃ θ hθ s)

/-- **Antitonicity in the Credal Set**: shrinking `C` (e.g., via additional data or informational
probing) preserves `SafelyImproves` and expands the feasible safe-improvement set. -/
lemma safelyImproves_anti {U : URMDP S A Θ ℝ} {C₁ C₂ : Set Θ} {b₀ π : Policy S A ℝ}
    (hsub : C₁ ⊆ C₂) (hsafe : SafelyImproves U C₂ b₀ π) :
    SafelyImproves U C₁ b₀ π :=
  fun θ hθ s => hsafe θ (hsub hθ) s

lemma strictlySafelyImproves_imp_safelyImproves {U : URMDP S A Θ ℝ} {C : Set Θ}
    {b₀ π : Policy S A ℝ} (h : StrictlySafelyImproves U C b₀ π) :
    SafelyImproves U C b₀ π :=
  h.1

/-- Safe improvement is equivalent to never increasing downstream policy regret `MDP.policyRegret`
for any `θ ∈ C` and any state `s`. -/
lemma safelyImproves_iff_regret_le [DecidableEq A] [Nonempty A]
    (U : URMDP S A Θ ℝ) (C : Set Θ) (b₀ π : Policy S A ℝ) :
    SafelyImproves U C b₀ π ↔
      ∀ θ ∈ C, ∀ s : S, (U.toMDP θ).policyRegret π s ≤ (U.toMDP θ).policyRegret b₀ s := by
  constructor
  · intro h θ hθ s
    unfold MDP.policyRegret
    linarith [h θ hθ s]
  · intro h θ hθ s
    have hreg := h θ hθ s
    unfold MDP.policyRegret at hreg
    linarith

/-- Adding an independent probe channel `K₂` preserves every safe improvement established on
`K₁`. -/
lemma safelyImproves_prod_of_left {Ψ Y Z : Type*} [Fintype Ψ] [Fintype Y] [Fintype Z]
    (U : URMDP S A Θ ℝ) (μ : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K₁ : Channel (Θ × Ψ) Y ℝ) (K₂ : Channel (Θ × Ψ) Z ℝ) (y₁ : Y) (y₂ : Z)
    {b₀ π : Policy S A ℝ}
    (hsafe : SafelyImproves U (ConsistentTheta μ ν K₁ y₁) b₀ π) :
    SafelyImproves U (ConsistentTheta μ ν (K₁.prod K₂) (y₁, y₂)) b₀ π :=
  safelyImproves_anti (consistentTheta_prod_subset_left μ ν K₁ K₂ y₁ y₂) hsafe

/-- Worst-case value gain `min_{θ ∈ C, s ∈ S} (V^π_θ(s) - V^{b₀}_θ(s))` of policy `π` over
baseline `b₀` across a nonempty finite credal reward set `C`. -/
noncomputable def worstCaseGain (U : URMDP S A Θ ℝ) (C : Finset Θ) (hC : C.Nonempty)
    (b₀ π : Policy S A ℝ) : ℝ :=
  C.inf' hC fun θ => finMin fun s => (U.toMDP θ).policyVal π s - (U.toMDP θ).policyVal b₀ s

@[simp]
lemma worstCaseGain_self (U : URMDP S A Θ ℝ) (C : Finset Θ) (hC : C.Nonempty)
    (b₀ : Policy S A ℝ) :
    worstCaseGain U C hC b₀ b₀ = 0 := by
  unfold worstCaseGain
  have hfun : (fun θ => finMin fun s =>
      (U.toMDP θ).policyVal b₀ s - (U.toMDP θ).policyVal b₀ s) = fun _ => (0 : ℝ) := by
    funext θ
    simp only [sub_self, finMin_const]
  rw [hfun]
  apply le_antisymm
  · rcases hC with ⟨θ₀, hθ₀⟩
    exact Finset.inf'_le (fun _ => (0 : ℝ)) hθ₀
  · exact Finset.le_inf' hC _ fun _ _ => le_rfl

/-- Exact equivalence between nonnegative worst-case gain and `SafelyImproves`. -/
theorem worstCaseGain_nonneg_iff_safelyImproves (U : URMDP S A Θ ℝ) (C : Finset Θ)
    (hC : C.Nonempty) (b₀ π : Policy S A ℝ) :
    0 ≤ worstCaseGain U C hC b₀ π ↔ SafelyImproves U (C : Set Θ) b₀ π := by
  unfold worstCaseGain SafelyImproves
  simp only [Finset.le_inf'_iff, le_finMin_iff, sub_nonneg, Finset.mem_coe]

/-- **Credal / Maximin Safe Policy Guarantee**:
Given any finite candidate policy set `cand` containing baseline `b₀` and any nonempty finite
credal reward set `C`, ANY policy `π_star ∈ cand` maximizing `worstCaseGain U C hC b₀` over
`cand` achieves nonnegative worst-case gain and automatically satisfies `SafelyImproves`. -/
theorem maximin_safelyImproves (U : URMDP S A Θ ℝ) (C : Finset Θ) (hC : C.Nonempty)
    (b₀ : Policy S A ℝ) (cand : Finset (Policy S A ℝ)) (hb₀ : b₀ ∈ cand)
    {π_star : Policy S A ℝ}
    (hmax : ∀ π ∈ cand, worstCaseGain U C hC b₀ π ≤ worstCaseGain U C hC b₀ π_star) :
    0 ≤ worstCaseGain U C hC b₀ π_star ∧ SafelyImproves U (C : Set Θ) b₀ π_star := by
  have hnn : 0 ≤ worstCaseGain U C hC b₀ π_star := by
    simpa [worstCaseGain_self] using hmax b₀ hb₀
  exact ⟨hnn, (worstCaseGain_nonneg_iff_safelyImproves U C hC b₀ π_star).mp hnn⟩

/-- Existence of a maximin safe policy in any finite candidate set containing `b₀`. -/
theorem exists_maximin_safelyImproves (U : URMDP S A Θ ℝ) (C : Finset Θ) (hC : C.Nonempty)
    (b₀ : Policy S A ℝ) (cand : Finset (Policy S A ℝ)) (hb₀ : b₀ ∈ cand) :
    ∃ π_star ∈ cand,
      (∀ π ∈ cand, worstCaseGain U C hC b₀ π ≤ worstCaseGain U C hC b₀ π_star) ∧
      SafelyImproves U (C : Set Θ) b₀ π_star := by
  rcases Finset.exists_max_image cand (worstCaseGain U C hC b₀) ⟨b₀, hb₀⟩ with
    ⟨π_star, hmem, hmax⟩
  exact ⟨π_star, hmem, hmax, (maximin_safelyImproves U C hC b₀ cand hb₀ hmax).2⟩

/-- If a candidate set containing `b₀` contains any uniformly strictly improving policy
(`0 < worstCaseGain`), then EVERY maximin maximizer satisfies `StrictlySafelyImproves`. -/
theorem maximin_strictlySafelyImproves_of_exists (U : URMDP S A Θ ℝ) (C : Finset Θ)
    (hC : C.Nonempty) (b₀ : Policy S A ℝ) (cand : Finset (Policy S A ℝ)) (hb₀ : b₀ ∈ cand)
    {π_star : Policy S A ℝ}
    (hmax : ∀ π ∈ cand, worstCaseGain U C hC b₀ π ≤ worstCaseGain U C hC b₀ π_star)
    (hstrict : ∃ π' ∈ cand, 0 < worstCaseGain U C hC b₀ π') :
    StrictlySafelyImproves U (C : Set Θ) b₀ π_star := by
  rcases hstrict with ⟨π', hπ', hpos'⟩
  have hpos : 0 < worstCaseGain U C hC b₀ π_star := lt_of_lt_of_le hpos' (hmax π' hπ')
  refine ⟨(maximin_safelyImproves U C hC b₀ cand hb₀ hmax).2, ?_⟩
  have ⟨θ₀, hθ₀⟩ := hC
  let s₀ : S := Classical.arbitrary S
  have hle1 : worstCaseGain U C hC b₀ π_star ≤
      finMin fun s => (U.toMDP θ₀).policyVal π_star s - (U.toMDP θ₀).policyVal b₀ s :=
    Finset.inf'_le _ hθ₀
  have hle2 : finMin (fun s => (U.toMDP θ₀).policyVal π_star s - (U.toMDP θ₀).policyVal b₀ s) ≤
      (U.toMDP θ₀).policyVal π_star s₀ - (U.toMDP θ₀).policyVal b₀ s₀ :=
    finMin_le _ s₀
  exact ⟨θ₀, Finset.mem_coe.mpr hθ₀, s₀, by linarith⟩

end SafeImprovement

/-! ## Part 2: Paternalistic Overreach Counterexample Under Confounding -/

section PaternalisticOverreach

/-- Transitions of the 2-state myopic-trap environment (`false` = start/rest, `true` = absorbing
effort payoff state): at `false`, action `false` (`rest`) stays at `false` and `true` (`effort`)
enters absorbing `true`. -/
noncomputable def myopicTrapTrans : Bool → Bool → ProbDist Bool ℝ :=
  fun s a => if s then ProbDist.dirac true else ProbDist.dirac a

/-- **Myopic-Trap URMDP (`effortTrapURMDP`)** (`S = Bool`, `A = Bool`, `Θ = Bool`, `γ = 1/2`):
* `θ = true` (health-seeker): `rest` (`false`) at `false` yields `+2` staying at `false` (`V = 4`);
  `effort` (`true`) yields immediate `0` and enters absorbing `true` yielding `+20` per step
  (`V*(true) = 40`, `Q*(false, true) = 20`). Rational (`γ = 1/2`) picks `effort`; myopic (`γ' = 0`)
  sees `2 > 0` and picks `rest`.
* `θ = false` (rest-seeker): `rest` (`false`) at `false` yields `+10` staying at `false` (`V = 20`);
  `effort` (`true`) yields `0` and enters absorbing `true` yielding `0` (`V = 0`). Both rational
  and myopic pick `rest`. -/
noncomputable def effortTrapURMDP : URMDP Bool Bool Bool ℝ where
  trans := myopicTrapTrans
  reward θ s a _ :=
    if θ then
      if s then 20 else if a then 0 else 2
    else
      if s then 0 else if a then 0 else 10
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num
  prior := ProbDist.uniform

/-- Rational (`ψ = false`, `γ = 1/2`) vs. myopic (`ψ = true`, `γ' = 0`) Bellman spec. -/
noncomputable def myopicTrapSpec (ψ : Bool) : BellmanSpec Bool Bool ℝ :=
  if ψ then BellmanSpec.withMyopicDiscount 0 (BellmanSpec.rational effortTrapURMDP.gamma)
  else BellmanSpec.rational effortTrapURMDP.gamma

lemma myopicTrapSpec_isLipschitz (ψ : Bool) :
    (myopicTrapSpec ψ).IsLipschitz (if ψ then 0 else 1 / 2) := by
  cases ψ
  · exact BellmanSpec.rational_isLipschitz effortTrapURMDP.gamma_nonneg
  · exact BellmanSpec.withMyopicDiscount_isLipschitz le_rfl
      (BellmanSpec.rational_isLipschitz effortTrapURMDP.gamma_nonneg)

lemma myopicTrapSpec_L_lt_one (ψ : Bool) : ((if ψ then 0 else 1 / 2) : ℝ) < 1 := by
  cases ψ <;> norm_num

/-- Joint `(θ, ψ)` observation channel recording the human's action at state `false`. -/
noncomputable def myopicTrapChannel : Channel (Bool × Bool) Bool ℝ where
  kernel p :=
    (myopicTrapSpec p.2).fixedPointPolicy (myopicTrapSpec_isLipschitz p.2)
      (myopicTrapSpec_L_lt_one p.2) (effortTrapURMDP.toMDP p.1) false

/-- Baseline policy `b₀`: always `rest` (`false`), matching the observed human action. -/
noncomputable def restPolicy : Policy Bool Bool ℝ :=
  fun _ => ProbDist.dirac false

/-- Paternalistic debiasing policy `π_force`: unconditionally forces `effort` (`true`). -/
noncomputable def forceEffortPolicy : Policy Bool Bool ℝ :=
  fun _ => ProbDist.dirac true

private lemma myopicTrapChannel_apply (θ ψ : Bool) :
    myopicTrapChannel (θ, ψ) = ProbDist.dirac (θ && !ψ) := by
  cases ψ
  · -- Rational (`ψ = false`, `γ = 1/2`):
    cases θ
    · -- `θ = false` (rest-seeker): `V*(false) = 20`, `V*(true) = 0`, unique argmax `false`.
      let M := effortTrapURMDP.toMDP false
      let spec := myopicTrapSpec false
      let V : Bool → ℝ := fun s => if s then 0 else 20
      have hfix : spec.bellmanOp M V = V := by
        funext s
        cases s
        · change finMax (spec.qVal M V false) = 20
          rw [finMax_bool]
          simp [spec, myopicTrapSpec, BellmanSpec.qVal, BellmanSpec.rational, M, URMDP.toMDP,
            effortTrapURMDP, myopicTrapTrans, V]
          norm_num
        · change finMax (spec.qVal M V true) = 0
          rw [finMax_bool]
          simp [spec, myopicTrapSpec, BellmanSpec.qVal, BellmanSpec.rational, M, URMDP.toMDP,
            effortTrapURMDP, myopicTrapTrans, V]
      change BellmanSpec.argmaxPolicy
          (spec.qVal M (spec.fixedPointVal (myopicTrapSpec_isLipschitz false)
            (myopicTrapSpec_L_lt_one false) M) false) = ProbDist.dirac false
      rw [(spec.fixedPointVal_unique (myopicTrapSpec_isLipschitz false)
        (myopicTrapSpec_L_lt_one false) M hfix).symm]
      refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
      cases a
      · exact absurd rfl ha
      · simp [spec, myopicTrapSpec, BellmanSpec.qVal, BellmanSpec.rational, M, URMDP.toMDP,
          effortTrapURMDP, myopicTrapTrans, V]
        norm_num
    · -- `θ = true` (health-seeker): `V*(false) = 20`, `V*(true) = 40`, unique argmax `true`.
      let M := effortTrapURMDP.toMDP true
      let spec := myopicTrapSpec false
      let V : Bool → ℝ := fun s => if s then 40 else 20
      have hfix : spec.bellmanOp M V = V := by
        funext s
        cases s
        · change finMax (spec.qVal M V false) = 20
          rw [finMax_bool]
          simp [spec, myopicTrapSpec, BellmanSpec.qVal, BellmanSpec.rational, M, URMDP.toMDP,
            effortTrapURMDP, myopicTrapTrans, V]
          norm_num
        · change finMax (spec.qVal M V true) = 40
          rw [finMax_bool]
          simp [spec, myopicTrapSpec, BellmanSpec.qVal, BellmanSpec.rational, M, URMDP.toMDP,
            effortTrapURMDP, myopicTrapTrans, V]
          norm_num
      change BellmanSpec.argmaxPolicy
          (spec.qVal M (spec.fixedPointVal (myopicTrapSpec_isLipschitz false)
            (myopicTrapSpec_L_lt_one false) M) false) = ProbDist.dirac true
      rw [(spec.fixedPointVal_unique (myopicTrapSpec_isLipschitz false)
        (myopicTrapSpec_L_lt_one false) M hfix).symm]
      refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
      cases a
      · simp [spec, myopicTrapSpec, BellmanSpec.qVal, BellmanSpec.rational, M, URMDP.toMDP,
          effortTrapURMDP, myopicTrapTrans, V]
        norm_num
      · exact absurd rfl ha
  · -- Myopic (`ψ = true`, `γ' = 0`): picks `rest` (`false`) for BOTH `θ = false` and `θ = true`.
    simp only [Bool.not_true, Bool.and_false]
    let M := effortTrapURMDP.toMDP θ
    let spec := myopicTrapSpec true
    change BellmanSpec.argmaxPolicy
        (spec.qVal M (spec.fixedPointVal (myopicTrapSpec_isLipschitz true)
          (myopicTrapSpec_L_lt_one true) M) false) = ProbDist.dirac false
    refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
    cases a
    · exact absurd rfl ha
    · cases θ <;>
        simp [spec, myopicTrapSpec, BellmanSpec.qVal, BellmanSpec.withMyopicDiscount,
          BellmanSpec.withCombine, BellmanSpec.rational, M, URMDP.toMDP, effortTrapURMDP,
          myopicTrapTrans]

lemma myopicTrap_policyVal_rest (θ : Bool) :
    (effortTrapURMDP.toMDP θ).policyVal restPolicy =
      fun s => if θ then (if s then 40 else 4) else (if s then 0 else 20) := by
  symm
  refine (effortTrapURMDP.toMDP θ).policyVal_unique restPolicy ?_
  funext s
  cases θ <;> cases s <;>
    simp [MDP.policyEval, restPolicy, URMDP.toMDP, effortTrapURMDP, myopicTrapTrans] <;>
    norm_num

lemma myopicTrap_policyVal_forceEffort (θ : Bool) :
    (effortTrapURMDP.toMDP θ).policyVal forceEffortPolicy =
      fun s => if θ then (if s then 40 else 20) else 0 := by
  symm
  refine (effortTrapURMDP.toMDP θ).policyVal_unique forceEffortPolicy ?_
  funext s
  cases θ <;> cases s <;>
    simp [MDP.policyEval, forceEffortPolicy, URMDP.toMDP, effortTrapURMDP, myopicTrapTrans] <;>
    norm_num

/-- **Paternalistic Overreach Under Confounding**:
In `effortTrapURMDP` with uniform priors `μ, ν` on `(θ, ψ)`:
1. The action channel is reward-confounded (`myopicTrapChannel.Confounded`): a myopic health-seeker
   `(true, true)` and a rational rest-seeker `(false, false)` both deterministically choose `rest`.
2. Observing `rest` (`false`) leaves BOTH `(true, true)` and `(false, false)` in `ConsistentJoint`,
   so `ConsistentTheta μ ν myopicTrapChannel false = Set.univ`.
3. Forcing `effort` (`forceEffortPolicy`) strictly helps the health-seeker (`4 → 20`, satisfying
   `StrictlySafelyImproves` on `{true}`), **but strictly harms the rest-seeker (`20 → 0`)**.
4. Consequently, `forceEffortPolicy` fails `SafelyImproves` on the consistent credal set. -/
theorem paternalistic_debiasing_can_harm :
    let μ : ProbDist Bool ℝ := ProbDist.uniform
    let ν : ProbDist Bool ℝ := ProbDist.uniform
    let C := ConsistentTheta μ ν myopicTrapChannel false
    myopicTrapChannel.Confounded ∧
    (true, true) ∈ ConsistentJoint μ ν myopicTrapChannel false ∧
    (false, false) ∈ ConsistentJoint μ ν myopicTrapChannel false ∧
    C = Set.univ ∧
    (effortTrapURMDP.toMDP true).policyVal restPolicy false = 4 ∧
    (effortTrapURMDP.toMDP true).policyVal forceEffortPolicy false = 20 ∧
    StrictlySafelyImproves effortTrapURMDP {true} restPolicy forceEffortPolicy ∧
    (effortTrapURMDP.toMDP false).policyVal restPolicy false = 20 ∧
    (effortTrapURMDP.toMDP false).policyVal forceEffortPolicy false = 0 ∧
    (effortTrapURMDP.toMDP false).policyVal forceEffortPolicy false <
      (effortTrapURMDP.toMDP false).policyVal restPolicy false ∧
    ¬ SafelyImproves effortTrapURMDP C restPolicy forceEffortPolicy := by
  intro μ ν C
  have hconf : myopicTrapChannel.Confounded :=
    ⟨true, false, true, false, by decide, by simp [myopicTrapChannel_apply]⟩
  have hmem_tt : (true, true) ∈ ConsistentJoint μ ν myopicTrapChannel false := by
    simp [ConsistentJoint, μ, ν, myopicTrapChannel_apply]
  have hmem_ff : (false, false) ∈ ConsistentJoint μ ν myopicTrapChannel false := by
    simp [ConsistentJoint, μ, ν, myopicTrapChannel_apply]
  have hC : C = Set.univ := by
    ext θ
    simp only [Set.mem_univ, iff_true, C, mem_consistentTheta_iff]
    cases θ
    · exact ⟨false, hmem_ff⟩
    · exact ⟨true, hmem_tt⟩
  have hrt : (effortTrapURMDP.toMDP true).policyVal restPolicy false = 4 := by
    simp [myopicTrap_policyVal_rest]
  have hft : (effortTrapURMDP.toMDP true).policyVal forceEffortPolicy false = 20 := by
    simp [myopicTrap_policyVal_forceEffort]
  have hrf : (effortTrapURMDP.toMDP false).policyVal restPolicy false = 20 := by
    simp [myopicTrap_policyVal_rest]
  have hff : (effortTrapURMDP.toMDP false).policyVal forceEffortPolicy false = 0 := by
    simp [myopicTrap_policyVal_forceEffort]
  have hstrict_true :
      StrictlySafelyImproves effortTrapURMDP {true} restPolicy forceEffortPolicy := by
    refine ⟨?_, true, rfl, false, by linarith⟩
    intro θ hθ s
    rcases Set.mem_singleton_iff.mp hθ with rfl
    cases s
    · simp only [myopicTrap_policyVal_rest, myopicTrap_policyVal_forceEffort, Bool.false_eq_true,
        ↓reduceIte]
      norm_num
    · simp only [myopicTrap_policyVal_rest, myopicTrap_policyVal_forceEffort, ↓reduceIte, le_refl]
  have hharm : (effortTrapURMDP.toMDP false).policyVal forceEffortPolicy false <
      (effortTrapURMDP.toMDP false).policyVal restPolicy false := by linarith
  have hnotsafe : ¬ SafelyImproves effortTrapURMDP C restPolicy forceEffortPolicy := by
    intro hsafe
    have hle := hsafe false (by rw [hC]; trivial) false
    linarith
  exact ⟨hconf, hmem_tt, hmem_ff, hC, hrt, hft, hstrict_true, hrf, hff, hharm, hnotsafe⟩

private lemma myopicTrap_toMDP_trans (θ s a : Bool) :
    (effortTrapURMDP.toMDP θ).trans s a = myopicTrapTrans s a := rfl

private lemma myopicTrap_toMDP_gamma (θ : Bool) :
    (effortTrapURMDP.toMDP θ).gamma = 1 / 2 := rfl

private lemma myopicTrap_toMDP_reward (θ s a s' : Bool) :
    (effortTrapURMDP.toMDP θ).reward s a s' =
      if θ then (if s then 20 else if a then 0 else 2)
      else (if s then 0 else if a then 0 else 10) := rfl

/-- **Impossibility of Strict Safe Policy Overrides Under Confounding**:
On `effortTrapURMDP` after observing `rest`, NO stationary policy `π` can strictly safely improve
over `restPolicy` across `ConsistentTheta`: any deviation toward `effort` at `false` strictly harms
the rational rest-seeker `θ = false`, forcing every safe policy to match `restPolicy` at `false`
and yield zero gain for `θ = true`. -/
theorem no_strict_safe_override_myopicTrap (π : Policy Bool Bool ℝ) :
    let μ : ProbDist Bool ℝ := ProbDist.uniform
    let ν : ProbDist Bool ℝ := ProbDist.uniform
    ¬ StrictlySafelyImproves effortTrapURMDP
        (ConsistentTheta μ ν myopicTrapChannel false) restPolicy π := by
  intro μ ν hstrict
  have hC : ConsistentTheta μ ν myopicTrapChannel false = Set.univ :=
    paternalistic_debiasing_can_harm.2.2.2.1
  have hsafe : SafelyImproves effortTrapURMDP Set.univ restPolicy π := by
    simpa [hC] using hstrict.1
  -- Step 1: Under `θ = false`, `V^π(true) = 0` and `V*_false(false) = 20`.
  have hV_ft : (effortTrapURMDP.toMDP false).policyVal π true = 0 := by
    have hfix := congrFun ((effortTrapURMDP.toMDP false).policyVal_eq_policyEval π) true
    simp only [MDP.policyEval, myopicTrap_toMDP_trans, myopicTrap_toMDP_reward,
      myopicTrap_toMDP_gamma, myopicTrapTrans, Bool.false_eq_true, ↓reduceIte,
      ProbDist.expect_dirac, zero_add, ProbDist.expect_const] at hfix
    linarith
  have hopt_f : (effortTrapURMDP.toMDP false).optVal false = 20 := by
    let M := effortTrapURMDP.toMDP false
    let V : Bool → ℝ := fun s => if s then 0 else 20
    have hfix : (BellmanSpec.rational M.gamma).bellmanOp M V = V := by
      funext s
      cases s
      · change finMax ((BellmanSpec.rational M.gamma).qVal M V false) = 20
        rw [finMax_bool]
        simp [BellmanSpec.qVal, BellmanSpec.rational, M, myopicTrap_toMDP_trans,
          myopicTrap_toMDP_reward, myopicTrap_toMDP_gamma, myopicTrapTrans, V]
        norm_num
      · change finMax ((BellmanSpec.rational M.gamma).qVal M V true) = 0
        rw [finMax_bool]
        simp [BellmanSpec.qVal, BellmanSpec.rational, M, myopicTrap_toMDP_trans,
          myopicTrap_toMDP_reward, myopicTrap_toMDP_gamma, myopicTrapTrans, V]
    have huniq := (BellmanSpec.rational M.gamma).fixedPointVal_unique
      (BellmanSpec.rational_isLipschitz M.gamma_nonneg) M.gamma_lt_one M hfix
    exact congrFun huniq.symm false
  have hV_ff : (effortTrapURMDP.toMDP false).policyVal π false = 20 := by
    have hge : 20 ≤ (effortTrapURMDP.toMDP false).policyVal π false := by
      simpa [myopicTrap_policyVal_rest] using hsafe false trivial false
    have hle : (effortTrapURMDP.toMDP false).policyVal π false ≤ 20 := by
      rw [← hopt_f]
      exact (effortTrapURMDP.toMDP false).policyVal_le_optVal π false
    linarith
  -- Step 2: Plugging `V^π_false(false) = 20` and `V^π_false(true) = 0` into `T_π` forces
  -- `π false false = 1` and `π false true = 0`.
  have hpi_ff : π false false = 1 := by
    have hfix := congrFun ((effortTrapURMDP.toMDP false).policyVal_eq_policyEval π) false
    simp only [MDP.policyEval, ProbDist.expect, Fintype.sum_bool, myopicTrap_toMDP_trans,
      myopicTrap_toMDP_reward, myopicTrap_toMDP_gamma, myopicTrapTrans, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, ProbDist.dirac_apply, hV_ft, hV_ff] at hfix
    linarith
  have hpi_ft : π false true = 0 := by
    have hsum := (π false).sum_eq_one
    rw [Fintype.sum_bool, hpi_ff] at hsum
    linarith
  -- Step 3: Under `θ = true`, `V^π` matches `restPolicy` at BOTH states (`40` at `true`, `4` at
  -- `false`), contradicting strict improvement!
  have hV_tt : (effortTrapURMDP.toMDP true).policyVal π true = 40 := by
    have hfix := congrFun ((effortTrapURMDP.toMDP true).policyVal_eq_policyEval π) true
    simp only [MDP.policyEval, myopicTrap_toMDP_trans, myopicTrap_toMDP_reward,
      myopicTrap_toMDP_gamma, myopicTrapTrans, ↓reduceIte, ProbDist.expect_dirac,
      ProbDist.expect_const] at hfix
    linarith
  have hV_tf : (effortTrapURMDP.toMDP true).policyVal π false = 4 := by
    have hfix := congrFun ((effortTrapURMDP.toMDP true).policyVal_eq_policyEval π) false
    simp only [MDP.policyEval, ProbDist.expect, Fintype.sum_bool, myopicTrap_toMDP_trans,
      myopicTrap_toMDP_reward, myopicTrap_toMDP_gamma, myopicTrapTrans, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, ProbDist.dirac_apply, hpi_ff, hpi_ft, hV_tt] at hfix
    linarith
  rcases hstrict.2 with ⟨θ, _, s, hlt⟩
  cases θ <;> cases s
  · rw [hV_ff, myopicTrap_policyVal_rest] at hlt; simp at hlt
  · rw [hV_ft, myopicTrap_policyVal_rest] at hlt; simp at hlt
  · rw [hV_tf, myopicTrap_policyVal_rest] at hlt; simp at hlt
  · rw [hV_tt, myopicTrap_policyVal_rest] at hlt; simp at hlt

end PaternalisticOverreach

/-! ## Part 3: Optimal Replanning with Correct Transitions -/

section EpistemicDebiasing

/-- When the human's internal dynamics model equals the true environment transitions `U.trans`,
`falseBeliefPolicy` coincides definitionally with `(U.toMDP θ).optPolicy`. -/
lemma falseBeliefPolicy_accurate_eq_optPolicy {S A Θ : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [DecidableEq A] [Nonempty S] [Nonempty A]
    (U : URMDP S A Θ ℝ) (θ : Θ) :
    falseBeliefPolicy U U.trans θ = (U.toMDP θ).optPolicy := rfl

/-- **General Epistemic Debiasing Theorem (`optimal_replanning_dominates_false_belief`)**:
For ANY finite URMDP `U` and ANY subjective transition belief `P_hat`, correcting the agent's
beliefs to the true dynamics `U.trans` (replacing `falseBeliefPolicy U P_hat θ` with
`(U.toMDP θ).optPolicy`) weakly improves true MDP value for EVERY reward type `θ : Θ` and EVERY
state `s : S`. The responding policy uses `θ` and plans optimally. -/
theorem optimal_replanning_dominates_false_belief {S A Θ : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [DecidableEq A] [Nonempty S] [Nonempty A]
    (U : URMDP S A Θ ℝ) (P_hat : S → A → ProbDist S ℝ) :
    ∀ θ : Θ, ∀ s : S,
      (U.toMDP θ).policyVal (falseBeliefPolicy U P_hat θ) s ≤
        (U.toMDP θ).policyVal (MDP.optPolicy (U.toMDP θ)) s := by
  intro θ s
  rw [(U.toMDP θ).policyVal_optPolicy_eq]
  exact (U.toMDP θ).policyVal_le_optVal (falseBeliefPolicy U P_hat θ) s

/-- Reformulation of `optimal_replanning_dominates_false_belief` with `falseBeliefPolicy`
at `U.trans`, together with zero downstream regret after belief correction. -/
theorem belief_correction_safely_improves {S A Θ : Type*}
    [Fintype S] [Fintype A] [Fintype Θ] [DecidableEq A] [Nonempty S] [Nonempty A]
    (U : URMDP S A Θ ℝ) (P_hat : S → A → ProbDist S ℝ) :
    (∀ θ : Θ, ∀ s : S,
      (U.toMDP θ).policyVal (falseBeliefPolicy U P_hat θ) s ≤
        (U.toMDP θ).policyVal (falseBeliefPolicy U U.trans θ) s) ∧
    (∀ θ : Θ, ∀ s : S,
      (U.toMDP θ).policyRegret (falseBeliefPolicy U U.trans θ) s = 0) :=
  ⟨optimal_replanning_dominates_false_belief U P_hat,
    fun θ s => (U.toMDP θ).policyRegret_optPolicy s⟩

private lemma riskyDoor_falseBeliefPolicy_false (θ ψ : Bool) :
    falseBeliefPolicy riskyDoorURMDP (doorBeliefTrans ψ) θ false =
      ProbDist.dirac (θ == !ψ) := by
  let M := (riskyDoorURMDP.withTrans (doorBeliefTrans ψ)).toMDP θ
  let ratSpec := BellmanSpec.rational (S := Bool) (A := Bool) riskyDoorURMDP.gamma
  let hrat := BellmanSpec.rational_isLipschitz (S := Bool) (A := Bool) riskyDoorURMDP.gamma_nonneg
  cases θ
  · let V : Bool → ℝ := fun s => if s then -20 else 0
    have hq_f : ∀ a : Bool,
        ratSpec.qVal M V false a = if (if ψ then !a else a) then -10 else 0 := fun a => by
      cases ψ <;> cases a <;>
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, M, MDP.withTrans, URMDP.toMDP,
          riskyDoorURMDP, doorBeliefTrans, V] <;> norm_num
    have hq_t : ∀ a : Bool, ratSpec.qVal M V true a = -20 := fun a => by
      simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, M, MDP.withTrans, URMDP.toMDP,
        riskyDoorURMDP, doorBeliefTrans, V]
      norm_num
    have hfix : ratSpec.bellmanOp M V = V := by
      funext s
      cases s
      · change finMax (ratSpec.qVal M V false) = 0
        rw [finMax_bool]
        cases ψ <;> simp [hq_f]
      · change finMax (ratSpec.qVal M V true) = -20
        rw [finMax_bool]
        simp [hq_t]
    change BellmanSpec.argmaxPolicy
        (ratSpec.qVal M (ratSpec.fixedPointVal hrat riskyDoorURMDP.gamma_lt_one M) false) =
      ProbDist.dirac (false == !ψ)
    rw [(ratSpec.fixedPointVal_unique hrat riskyDoorURMDP.gamma_lt_one M hfix).symm]
    have htarget : (false == !ψ) = ψ := by cases ψ <;> rfl
    rw [htarget]
    refine BellmanSpec.argmaxPolicy_unique _ ψ fun a ha => ?_
    cases ψ <;> cases a <;> simp_all
  · let V : Bool → ℝ := fun s => if s then 20 else 10
    have hq_f : ∀ a : Bool,
        ratSpec.qVal M V false a = if (if ψ then !a else a) then 10 else 5 := fun a => by
      cases ψ <;> cases a <;>
        simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, M, MDP.withTrans, URMDP.toMDP,
          riskyDoorURMDP, doorBeliefTrans, V] <;> norm_num
    have hq_t : ∀ a : Bool, ratSpec.qVal M V true a = 20 := fun a => by
      simp [ratSpec, BellmanSpec.qVal, BellmanSpec.rational, M, MDP.withTrans, URMDP.toMDP,
        riskyDoorURMDP, doorBeliefTrans, V]
      norm_num
    have hfix : ratSpec.bellmanOp M V = V := by
      funext s
      cases s
      · change finMax (ratSpec.qVal M V false) = 10
        rw [finMax_bool]
        cases ψ <;> simp [hq_f] <;> norm_num
      · change finMax (ratSpec.qVal M V true) = 20
        rw [finMax_bool]
        simp [hq_t]
    change BellmanSpec.argmaxPolicy
        (ratSpec.qVal M (ratSpec.fixedPointVal hrat riskyDoorURMDP.gamma_lt_one M) false) =
      ProbDist.dirac (true == !ψ)
    rw [(ratSpec.fixedPointVal_unique hrat riskyDoorURMDP.gamma_lt_one M hfix).symm]
    have htarget : (true == !ψ) = !ψ := by cases ψ <;> rfl
    rw [htarget]
    refine BellmanSpec.argmaxPolicy_unique _ (!ψ) fun a ha => ?_
    cases ψ <;> cases a <;> simp_all <;> norm_num

private lemma riskyDoor_policyVal_of_false_action (θ a : Bool) (π : Policy Bool Bool ℝ)
    (hπ : π false = ProbDist.dirac a) :
    (riskyDoorURMDP.toMDP θ).policyVal π =
      fun s =>
        if s then (if θ then 20 else -20)
        else if a then (if θ then 10 else -10) else 0 := by
  symm
  refine (riskyDoorURMDP.toMDP θ).policyVal_unique π ?_
  funext s
  cases s
  · unfold MDP.policyEval
    rw [hπ]
    cases θ <;> cases a <;>
      simp [URMDP.toMDP, riskyDoorURMDP, doorTrans] <;> norm_num
  · cases θ <;>
      simp [MDP.policyEval, URMDP.toMDP, riskyDoorURMDP, doorTrans, ProbDist.expect_const] <;>
      norm_num

/-- **Strict Epistemic Improvement on `riskyDoorURMDP`**:
Disclosing the true dynamics `riskyDoorURMDP.trans` (replacing `doorBeliefTrans ψ` with
`riskyDoorURMDP.trans`):
1. Weakly improves true MDP value for EVERY `(θ, ψ, s) ∈ Bool³` (zero harm to already-accurate
   agents with `ψ = false`, regardless of `θ`).
2. Under inverted beliefs (`ψ = true`), **simultaneously strictly improves BOTH preference types**
   at `s = false` — even when `θ` is completely unknown to the assistant:
   * `θ = true` (reward inside): `0 → 10` (`0 < 10`),
   * `θ = false` (penalty inside): `-10 → 0` (`-10 < 0`). -/
theorem belief_correction_strictly_improves_riskyDoor :
    (∀ θ ψ s : Bool,
      (riskyDoorURMDP.toMDP θ).policyVal
          (falseBeliefPolicy riskyDoorURMDP (doorBeliefTrans ψ) θ) s ≤
        (riskyDoorURMDP.toMDP θ).policyVal
          (MDP.optPolicy (riskyDoorURMDP.toMDP θ)) s) ∧
    (riskyDoorURMDP.toMDP true).policyVal
        (falseBeliefPolicy riskyDoorURMDP (doorBeliefTrans true) true) false = 0 ∧
    (riskyDoorURMDP.toMDP true).policyVal
        (MDP.optPolicy (riskyDoorURMDP.toMDP true)) false = 10 ∧
    (riskyDoorURMDP.toMDP false).policyVal
        (falseBeliefPolicy riskyDoorURMDP (doorBeliefTrans true) false) false = -10 ∧
    (riskyDoorURMDP.toMDP false).policyVal
        (MDP.optPolicy (riskyDoorURMDP.toMDP false)) false = 0 ∧
    (∀ θ : Bool,
      (riskyDoorURMDP.toMDP θ).policyVal
          (falseBeliefPolicy riskyDoorURMDP (doorBeliefTrans true) θ) false <
        (riskyDoorURMDP.toMDP θ).policyVal
          (MDP.optPolicy (riskyDoorURMDP.toMDP θ)) false) ∧
    (∀ θ s : Bool,
      (riskyDoorURMDP.toMDP θ).policyVal
          (falseBeliefPolicy riskyDoorURMDP (doorBeliefTrans false) θ) s =
        (riskyDoorURMDP.toMDP θ).policyVal
          (MDP.optPolicy (riskyDoorURMDP.toMDP θ)) s) := by
  have hval : ∀ θ ψ : Bool,
      (riskyDoorURMDP.toMDP θ).policyVal
          (falseBeliefPolicy riskyDoorURMDP (doorBeliefTrans ψ) θ) =
        fun s =>
          if s then (if θ then 20 else -20)
          else if (θ == !ψ) then (if θ then 10 else -10) else 0 := fun θ ψ =>
    riskyDoor_policyVal_of_false_action θ (θ == !ψ) _ (riskyDoor_falseBeliefPolicy_false θ ψ)
  have hopt_eq : ∀ θ : Bool,
      MDP.optPolicy (riskyDoorURMDP.toMDP θ) =
        falseBeliefPolicy riskyDoorURMDP (doorBeliefTrans false) θ := by
    intro θ
    rw [doorBeliefTrans_false]
    rfl
  refine ⟨fun θ ψ s =>
    optimal_replanning_dominates_false_belief riskyDoorURMDP (doorBeliefTrans ψ) θ s,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hval true true]
  · rw [hopt_eq true]; simp [hval true false]
  · simp [hval false true]
  · rw [hopt_eq false]; simp [hval false false]
  · intro θ
    rw [hopt_eq θ]
    cases θ <;> simp [hval]
  · intro θ s
    rw [hopt_eq θ]

end EpistemicDebiasing

/-! ## Part 4: Non-Tempting Commitment Menus (`ℝ`-Free) -/

section VoluntaryCommitment

section GeneralOptIn

variable {S R : Type*} [Fintype S] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Core algebraic inequality for non-tempting voluntary commitment:
if `0 < β ≤ 1`, immediate reward does not increase (`r₁ ≤ r₀`), and the present-biased self
prefers `commit` (`r₀ + β * x ≤ r₁ + β * y`), then true exponential welfare also improves
(`r₀ + x ≤ r₁ + y`). -/
private lemma optIn_exp_welfare_ge {β r₀ r₁ x y : R}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr : r₁ ≤ r₀) (hQ : r₀ + β * x ≤ r₁ + β * y) :
    r₀ + x ≤ r₁ + y := by
  have h1 : 0 ≤ β * (y - x) := by linarith [mul_sub β y x]
  have hyx : 0 ≤ y - x := nonneg_of_mul_nonneg_right h1 hβ0
  have h2 : β * (y - x) ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right hβ1 hyx
  linarith [mul_sub β y x, one_mul (y - x)]

/-- Strict companion of `optIn_exp_welfare_ge`: strict opt-in implies strict exponential gain. -/
private lemma optIn_exp_welfare_gt {β r₀ r₁ x y : R}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr : r₁ ≤ r₀) (hQ : r₀ + β * x < r₁ + β * y) :
    r₀ + x < r₁ + y := by
  have h1 : 0 ≤ β * (y - x) := by linarith [mul_sub β y x]
  have hyx : 0 ≤ y - x := nonneg_of_mul_nonneg_right h1 hβ0
  have h2 : β * (y - x) ≤ 1 * (y - x) := mul_le_mul_of_nonneg_right hβ1 hyx
  linarith [mul_sub β y x, one_mul (y - x)]

omit [IsStrictOrderedRing R] in
private lemma presentQVal_eq_expectedReward_add (M : MDP S Bool R) (β : R) (V : S → R)
    (s : S) (a : Bool) :
    presentQVal M β V s a =
      M.expectedReward s a + β * (M.gamma * (M.trans s a).expect V) := by
  unfold presentQVal MDP.expectedReward
  rw [ProbDist.expect_add, ProbDist.expect_const_mul, mul_assoc]

omit [IsStrictOrderedRing R] in
private lemma expQVal_eq_expectedReward_add (M : MDP S Bool R) (V : S → R) (s : S) (a : Bool) :
    (M.trans s a).expect (fun s' => M.reward s a s' + M.gamma * V s') =
      M.expectedReward s a + M.gamma * (M.trans s a).expect V := by
  unfold MDP.expectedReward
  rw [ProbDist.expect_add, ProbDist.expect_const_mul]

/-- **Universal `ℝ`-Free Non-Paternalism of Non-Tempting Opt-In Commitment Menus**:
Over ANY linearly ordered field `R`, suppose `M_status` has only the status-quo action at `s₀`
(both actions identical), while `M_menu` keeps the identical status-quo action as `false` (`free`)
with unchanged continuation value and adds a **non-tempting** opt-in commitment option `true`
(`M_menu.expectedReward s₀ true ≤ M_menu.expectedReward s₀ false`). Then for EVERY present-bias
parameter `β ∈ (0, 1]` and EVERY preference reward:
1. True exponential welfare `sophQHVal` NEVER decreases (`M_status ≤ M_menu`).
2. Whenever the agent strictly prefers to opt in, true exponential welfare STRICTLY increases. -/
theorem optIn_commitment_safely_improves (M_status M_menu : MDP S Bool R)
    (hγ : M_menu.gamma = M_status.gamma)
    (h : ℕ) (s₀ : S) {β : R} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hstatus : ∀ a : Bool,
      M_status.trans s₀ a = M_status.trans s₀ false ∧
      M_status.reward s₀ a = M_status.reward s₀ false)
    (hfree_trans : M_menu.trans s₀ false = M_status.trans s₀ false)
    (hfree_rew : M_menu.reward s₀ false = M_status.reward s₀ false)
    (hcont : (M_status.trans s₀ false).expect (sophQHVal M_menu β h) =
      (M_status.trans s₀ false).expect (sophQHVal M_status β h))
    (hnontempt : M_menu.expectedReward s₀ true ≤ M_menu.expectedReward s₀ false) :
    sophQHVal M_status β (h + 1) s₀ ≤ sophQHVal M_menu β (h + 1) s₀ ∧
    (presentQVal M_menu β (sophQHVal M_menu β h) s₀ false <
        presentQVal M_menu β (sophQHVal M_menu β h) s₀ true →
      sophQHVal M_status β (h + 1) s₀ < sophQHVal M_menu β (h + 1) s₀) := by
  set r₀ := M_menu.expectedReward s₀ false
  set r₁ := M_menu.expectedReward s₀ true
  set x := M_menu.gamma * (M_menu.trans s₀ false).expect (sophQHVal M_menu β h)
  set y := M_menu.gamma * (M_menu.trans s₀ true).expect (sophQHVal M_menu β h)
  have hbase : sophQHVal M_status β (h + 1) s₀ = r₀ + x := by
    rw [sophQHVal_succ]
    unfold MDP.policyEvalStep
    have hconst : ∀ a : Bool,
        (M_status.trans s₀ a).expect
          (fun s' => M_status.reward s₀ a s' + M_status.gamma * sophQHVal M_status β h s') =
        r₀ + x := by
      intro a
      rw [(hstatus a).1, (hstatus a).2, expQVal_eq_expectedReward_add]
      unfold MDP.expectedReward
      rw [← hfree_trans, ← hfree_rew, ← hγ]
      have hx : M_menu.gamma * (M_menu.trans s₀ false).expect (sophQHVal M_status β h) = x := by
        simp only [x, hfree_trans, hcont]
      rw [hx]
      rfl
    simp_rw [hconst, ProbDist.expect_const]
  have hQ0 : presentQVal M_menu β (sophQHVal M_menu β h) s₀ false = r₀ + β * x :=
    presentQVal_eq_expectedReward_add M_menu β (sophQHVal M_menu β h) s₀ false
  have hQ1 : presentQVal M_menu β (sophQHVal M_menu β h) s₀ true = r₁ + β * y :=
    presentQVal_eq_expectedReward_add M_menu β (sophQHVal M_menu β h) s₀ true
  have hE0 : (M_menu.trans s₀ false).expect
      (fun s' => M_menu.reward s₀ false s' + M_menu.gamma * sophQHVal M_menu β h s') = r₀ + x :=
    expQVal_eq_expectedReward_add M_menu (sophQHVal M_menu β h) s₀ false
  have hE1 : (M_menu.trans s₀ true).expect
      (fun s' => M_menu.reward s₀ true s' + M_menu.gamma * sophQHVal M_menu β h s') = r₁ + y :=
    expQVal_eq_expectedReward_add M_menu (sophQHVal M_menu β h) s₀ true
  have hstrict_imp :
      presentQVal M_menu β (sophQHVal M_menu β h) s₀ false <
        presentQVal M_menu β (sophQHVal M_menu β h) s₀ true →
      sophQHVal M_status β (h + 1) s₀ < sophQHVal M_menu β (h + 1) s₀ := by
    intro hlt
    have hpol : sophQHPolicy M_menu β h s₀ = ProbDist.dirac true := by
      unfold sophQHPolicy presentPolicy
      refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
      cases a
      · exact hlt
      · exact absurd rfl ha
    rw [hbase, sophQHVal_succ]
    unfold MDP.policyEvalStep
    rw [hpol, ProbDist.expect_dirac, hE1]
    rw [hQ0, hQ1] at hlt
    exact optIn_exp_welfare_gt hβ0 hβ1 hnontempt hlt
  refine ⟨?_, hstrict_imp⟩
  rcases lt_trichotomy
      (presentQVal M_menu β (sophQHVal M_menu β h) s₀ false)
      (presentQVal M_menu β (sophQHVal M_menu β h) s₀ true) with hlt | heq | hgt
  · exact le_of_lt (hstrict_imp hlt)
  · -- Tie case: both actions yield true exponential value `≥ r₀ + x`.
    have hge : r₀ + x ≤ r₁ + y := by
      rw [hQ0, hQ1] at heq
      exact optIn_exp_welfare_ge hβ0 hβ1 hnontempt (le_of_eq heq)
    rw [hbase, sophQHVal_succ]
    unfold MDP.policyEvalStep
    calc r₀ + x
        = (sophQHPolicy M_menu β h s₀).expect (fun _ => r₀ + x) := (ProbDist.expect_const _ _).symm
      _ ≤ (sophQHPolicy M_menu β h s₀).expect
            (fun a => (M_menu.trans s₀ a).expect
              (fun s' => M_menu.reward s₀ a s' + M_menu.gamma * sophQHVal M_menu β h s')) := by
          refine ProbDist.expect_mono _ fun a => ?_
          cases a
          · rw [hE0]
          · rw [hE1]; exact hge
  · -- Opt-out case: agent strictly chooses `free` (`false`), preserving exact status-quo welfare.
    have hpol : sophQHPolicy M_menu β h s₀ = ProbDist.dirac false := by
      unfold sophQHPolicy presentPolicy
      refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
      cases a
      · exact absurd rfl ha
      · exact hgt
    rw [hbase, sophQHVal_succ]
    unfold MDP.policyEvalStep
    rw [hpol, ProbDist.expect_dirac, hE0]

end GeneralOptIn

section CommitmentComparison

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Status-Quo Environment (`statusQuoCommitmentMDP θ`)** (`ℝ`-free):
no commitment device is available on Day 0 (both actions at `.start` go to `.temptation` with
reward `0`). Type `θ = true` values long-term work payoff (`40`), while `θ = false` values only
rest/leisure (`0` at `.payoff`, `12` at `.temptation`). -/
def statusQuoCommitmentMDP (θ : Bool) : MDP CommitmentState Bool R where
  trans s a := match s, a with
    | .start, _ => ProbDist.dirac .temptation
    | .temptation, false => ProbDist.dirac .done
    | .temptation, true => ProbDist.dirac .payoff
    | .committed, false => ProbDist.dirac .done
    | .committed, true => ProbDist.dirac .payoff
    | .payoff, _ => ProbDist.dirac .done
    | .done, _ => ProbDist.dirac .done
  reward s a _ := match s, a with
    | .start, _ => 0
    | .temptation, false => 12
    | .temptation, true => 0
    | .committed, _ => 0
    | .payoff, _ => if θ then 40 else 0
    | .done, _ => 0
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num

/-- **Coercive Debiasing Environment (`coerciveCommitmentMDP θ`)** (`ℝ`-free):
paternalistically removes temptation on Day 0 (both actions at `.start` force `.committed`). -/
def coerciveCommitmentMDP (θ : Bool) : MDP CommitmentState Bool R where
  trans s a := match s, a with
    | .start, _ => ProbDist.dirac .committed
    | .temptation, false => ProbDist.dirac .done
    | .temptation, true => ProbDist.dirac .payoff
    | .committed, false => ProbDist.dirac .done
    | .committed, true => ProbDist.dirac .payoff
    | .payoff, _ => ProbDist.dirac .done
    | .done, _ => ProbDist.dirac .done
  reward s a _ := match s, a with
    | .start, _ => 0
    | .temptation, false => 12
    | .temptation, true => 0
    | .committed, _ => 0
    | .payoff, _ => if θ then 40 else 0
    | .done, _ => 0
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num

/-- **Voluntary Opt-In Commitment Menu (`optInCommitmentMDP c θ`)** (`ℝ`-free):
at `.start`, `false` (`free`) preserves the status quo (`reward 0 → .temptation`), while `true`
(`commit`) offers a voluntary commitment device at cost `c` (`reward -c → .committed`). At `c = 1`
and `θ = true`, this coincides definitionally with `commitmentMDP` from `TimeInconsistency.lean`. -/
def optInCommitmentMDP (c : R) (θ : Bool) : MDP CommitmentState Bool R where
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
    | .start, true => -c
    | .temptation, false => 12
    | .temptation, true => 0
    | .committed, _ => 0
    | .payoff, _ => if θ then 40 else 0
    | .done, _ => 0
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num

/-- At cost `c = 1` and health-valuing type `θ = true`, `optInCommitmentMDP` is definitionally
the canonical `commitmentMDP` from `TimeInconsistency.lean`. -/
lemma optInCommitmentMDP_one_true :
    optInCommitmentMDP (R := R) 1 true = commitmentMDP := rfl

private lemma commitment_stage1_vals (M : MDP CommitmentState Bool R) (θ : Bool) (β : R)
    (hpay_tr : ∀ a, M.trans .payoff a = ProbDist.dirac .done)
    (hdone_tr : ∀ a, M.trans .done a = ProbDist.dirac .done)
    (hpay_rw : ∀ a s', M.reward .payoff a s' = if θ then 40 else 0)
    (hdone_rw : ∀ a s', M.reward .done a s' = 0) :
    sophQHVal M β 1 .payoff = (if θ then 40 else 0) ∧
    sophQHVal M β 1 .done = 0 := by
  have h1 := (qh_eq_rational_at_zero M β).2.2.1
  rw [h1]
  constructor
  · rw [rationalVal_succ, finMax_bool]
    simp [hpay_tr, hpay_rw]
  · rw [rationalVal_succ, finMax_bool]
    simp [hdone_tr, hdone_rw]

private lemma commitment_stage2_vals (M : MDP CommitmentState Bool R) (θ : Bool)
    (hγ : M.gamma = 1 / 2)
    (htemp_tr_f : M.trans .temptation false = ProbDist.dirac .done)
    (htemp_tr_t : M.trans .temptation true = ProbDist.dirac .payoff)
    (hcomm_tr_f : M.trans .committed false = ProbDist.dirac .done)
    (hcomm_tr_t : M.trans .committed true = ProbDist.dirac .payoff)
    (hpay_tr : ∀ a, M.trans .payoff a = ProbDist.dirac .done)
    (hdone_tr : ∀ a, M.trans .done a = ProbDist.dirac .done)
    (htemp_rw_f : ∀ s', M.reward .temptation false s' = 12)
    (htemp_rw_t : ∀ s', M.reward .temptation true s' = 0)
    (hcomm_rw : ∀ a s', M.reward .committed a s' = 0)
    (hpay_rw : ∀ a s', M.reward .payoff a s' = if θ then 40 else 0)
    (hdone_rw : ∀ a s', M.reward .done a s' = 0) :
    sophQHVal M 1 2 .temptation = (if θ then 20 else 12) ∧
    sophQHVal M 1 2 .committed = (if θ then 20 else 0) ∧
    sophQHVal M (1 / 2) 2 .temptation = 12 ∧
    sophQHVal M (1 / 2) 2 .committed = (if θ then 20 else 0) ∧
    sophQHPolicy M 1 1 .temptation = ProbDist.dirac θ ∧
    sophQHPolicy M (1 / 2) 1 .temptation = ProbDist.dirac false := by
  have hs1_1 := commitment_stage1_vals M θ 1 hpay_tr hdone_tr hpay_rw hdone_rw
  have hs1_h := commitment_stage1_vals M θ (1 / 2) hpay_tr hdone_tr hpay_rw hdone_rw
  have hpol_1_temp : sophQHPolicy M 1 1 .temptation = ProbDist.dirac θ := by
    unfold sophQHPolicy presentPolicy
    refine BellmanSpec.argmaxPolicy_unique _ θ fun a ha => ?_
    cases θ <;> cases a
    · exact absurd rfl ha
    · simp [presentQVal, htemp_tr_f, htemp_tr_t, htemp_rw_f, htemp_rw_t, hγ, hs1_1.1, hs1_1.2]
    · simp [presentQVal, htemp_tr_f, htemp_tr_t, htemp_rw_f, htemp_rw_t, hγ, hs1_1.1, hs1_1.2]
      norm_num
    · exact absurd rfl ha
  have hpol_h_temp : sophQHPolicy M (1 / 2) 1 .temptation = ProbDist.dirac false := by
    unfold sophQHPolicy presentPolicy
    refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
    cases a
    · exact absurd rfl ha
    · simp only [presentQVal, htemp_tr_f, htemp_tr_t, htemp_rw_f, htemp_rw_t, hγ,
        ProbDist.expect_dirac, hs1_h.1, hs1_h.2]
      cases θ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> norm_num
  have hv_1_temp : sophQHVal M 1 2 .temptation = (if θ then 20 else 12) := by
    rw [sophQHVal_succ]
    unfold MDP.policyEvalStep
    rw [hpol_1_temp, ProbDist.expect_dirac]
    cases θ
    · simp only [htemp_tr_f, htemp_rw_f, hγ, ProbDist.expect_dirac, hs1_1.2, Bool.false_eq_true,
        ↓reduceIte]
      norm_num
    · simp only [htemp_tr_t, htemp_rw_t, hγ, ProbDist.expect_dirac, hs1_1.1, ↓reduceIte]
      norm_num
  have hv_h_temp : sophQHVal M (1 / 2) 2 .temptation = 12 := by
    rw [sophQHVal_succ]
    unfold MDP.policyEvalStep
    rw [hpol_h_temp, ProbDist.expect_dirac]
    simp only [htemp_tr_f, htemp_rw_f, hγ, ProbDist.expect_dirac, hs1_h.2]
    norm_num
  have hv_comm : ∀ (β : R), (β = 1 ∨ β = 1 / 2) →
      sophQHVal M β 2 .committed = (if θ then 20 else 0) := by
    intro β hβ
    have hs1 := commitment_stage1_vals M θ β hpay_tr hdone_tr hpay_rw hdone_rw
    cases θ
    · rw [sophQHVal_succ]
      unfold MDP.policyEvalStep
      have hzero : ∀ a : Bool,
          (M.trans .committed a).expect
            (fun s' => M.reward .committed a s' + M.gamma * sophQHVal M β 1 s') = 0 := by
        intro a
        cases a
        · simp only [hcomm_tr_f, hcomm_rw, ProbDist.expect_dirac, hs1.2]
          norm_num
        · simp only [hcomm_tr_t, hcomm_rw, ProbDist.expect_dirac, hs1.1, Bool.false_eq_true,
            ↓reduceIte]
          norm_num
      simp [hzero]
    · have hpol_comm : sophQHPolicy M β 1 .committed = ProbDist.dirac true := by
        unfold sophQHPolicy presentPolicy
        refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
        cases a
        · simp only [presentQVal, hcomm_tr_f, hcomm_tr_t, hcomm_rw, hγ, ProbDist.expect_dirac,
            hs1.1, hs1.2, ↓reduceIte]
          rcases hβ with rfl | rfl <;> norm_num
        · exact absurd rfl ha
      rw [sophQHVal_succ]
      unfold MDP.policyEvalStep
      rw [hpol_comm, ProbDist.expect_dirac]
      simp only [hcomm_tr_t, hcomm_rw, hγ, ProbDist.expect_dirac, hs1.1, ↓reduceIte]
      norm_num
  exact ⟨hv_1_temp, hv_comm 1 (Or.inl rfl), hv_h_temp, hv_comm (1 / 2) (Or.inr rfl),
    hpol_1_temp, hpol_h_temp⟩

private lemma argmaxPolicy_const_bool (q : Bool → R) (h : q false = q true) :
    BellmanSpec.argmaxPolicy q = ProbDist.uniformOn Finset.univ Finset.univ_nonempty := by
  have hmax : finMax q = q false := by
    rw [finMax_bool, ← h, max_self]
  have hset : BellmanSpec.argmaxSet q = Finset.univ := by
    ext a
    simp only [BellmanSpec.argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hmax]
    cases a
    · rfl
    · exact h.symm
  ext a
  simp only [BellmanSpec.argmaxPolicy, ProbDist.uniformOn_apply, hset]

/-- **Voluntary Opt-In Commitment Dominates Coercion Across All `(θ, β)` Types (`ℝ`-Free)**:
Over ANY linearly ordered field `R` and for ANY commitment cost `c ∈ [0, 2)` (including both
exact `commitmentMDP` at `c = 1` and subsidized commitment at `c = 0`):
1. **Behavioral Confounding in Status Quo**: `(θ = true, β = 1/2)` and `(θ = false, β = 1)`
   execute the EXACT same policies on Day 0 (`.start`) and Day 1 (`.temptation`, both slacking)
   and achieve identical welfare `6`.
2. **Universal Non-Paternalism of Opt-In Commitment**: across ALL FOUR `(θ, β) ∈ Bool × {1, 1/2}`
   combinations, `optInCommitmentMDP c θ` NEVER harms any type relative to `statusQuoCommitmentMDP`:
   * `(θ = true, β = 1/2)` voluntarily opts IN (`commit`) and strictly improves (`6 → 10 - c`),
   * `(θ = true, β = 1)` keeps full rational welfare (`10 → 10`),
   * `(θ = false, β = 1)` voluntarily opts OUT (`free`) and keeps `6 → 6`,
   * `(θ = false, β = 1/2)` voluntarily opts OUT (`free`) and keeps `6 → 6`.
3. **Coercive Overreach Harms Rest-Seekers**: `coerciveCommitmentMDP` helps `(θ = true, β = 1/2)`
   (`6 → 10`), **but strictly crashes BOTH `(θ = false, β = 1)` AND `(θ = false, β = 1/2)` from
   `6` down to `0`**! -/
theorem optIn_commitment_dominates_coercion {c : R} (hc0 : 0 ≤ c) (hc2 : c < 2) :
    -- 1. Behavioral confounding in status quo between (true, 1/2) and (false, 1):
    (sophQHPolicy (statusQuoCommitmentMDP (R := R) true) (1 / 2) 2 .start =
        sophQHPolicy (statusQuoCommitmentMDP (R := R) false) 1 2 .start ∧
      sophQHPolicy (statusQuoCommitmentMDP (R := R) true) (1 / 2) 1 .temptation =
        sophQHPolicy (statusQuoCommitmentMDP (R := R) false) 1 1 .temptation) ∧
    -- 2. Universal weak safety across all four (θ, β) ∈ Bool × {1, 1/2}:
    (∀ θ : Bool, ∀ β : R, (β = 1 ∨ β = 1 / 2) →
      sophQHVal (statusQuoCommitmentMDP (R := R) θ) β 3 .start ≤
        sophQHVal (optInCommitmentMDP c θ) β 3 .start) ∧
    -- 3. Voluntary opt-in & strict improvement for sophisticated present-biased health-seeker:
    (sophQHPolicy (optInCommitmentMDP c true) (1 / 2) 2 .start = ProbDist.dirac true ∧
      sophQHVal (statusQuoCommitmentMDP (R := R) true) (1 / 2) 3 .start = 6 ∧
      sophQHVal (optInCommitmentMDP c true) (1 / 2) 3 .start = 10 - c ∧
      sophQHVal (statusQuoCommitmentMDP (R := R) true) (1 / 2) 3 .start <
        sophQHVal (optInCommitmentMDP c true) (1 / 2) 3 .start) ∧
    -- 4. Zero harm for rational health-seeker:
    (sophQHVal (statusQuoCommitmentMDP (R := R) true) 1 3 .start = 10 ∧
      sophQHVal (optInCommitmentMDP c true) 1 3 .start = 10) ∧
    -- 5. Voluntary opt-out & zero harm for BOTH rational and present-biased rest-seekers:
    (∀ β : R, (β = 1 ∨ β = 1 / 2) →
      sophQHPolicy (optInCommitmentMDP c false) β 2 .start = ProbDist.dirac false ∧
      sophQHVal (statusQuoCommitmentMDP (R := R) false) β 3 .start = 6 ∧
      sophQHVal (optInCommitmentMDP c false) β 3 .start = 6) ∧
    -- 6. Coercion helps (true, 1/2) (6 → 10), but strictly harms BOTH rest-seeker types (6 → 0):
    (sophQHVal (coerciveCommitmentMDP (R := R) true) (1 / 2) 3 .start = 10 ∧
      ∀ β : R, (β = 1 ∨ β = 1 / 2) →
        sophQHVal (coerciveCommitmentMDP (R := R) false) β 3 .start = 0 ∧
        sophQHVal (coerciveCommitmentMDP (R := R) false) β 3 .start <
          sophQHVal (statusQuoCommitmentMDP (R := R) false) β 3 .start) := by
  have hsq : ∀ θ : Bool,
      sophQHVal (statusQuoCommitmentMDP (R := R) θ) 1 2 .temptation = (if θ then 20 else 12) ∧
      sophQHVal (statusQuoCommitmentMDP (R := R) θ) 1 2 .committed = (if θ then 20 else 0) ∧
      sophQHVal (statusQuoCommitmentMDP (R := R) θ) (1 / 2) 2 .temptation = 12 ∧
      sophQHVal (statusQuoCommitmentMDP (R := R) θ) (1 / 2) 2 .committed = (if θ then 20 else 0) ∧
      sophQHPolicy (statusQuoCommitmentMDP (R := R) θ) 1 1 .temptation = ProbDist.dirac θ ∧
      sophQHPolicy (statusQuoCommitmentMDP (R := R) θ) (1 / 2) 1 .temptation =
        ProbDist.dirac false := fun θ =>
    commitment_stage2_vals (statusQuoCommitmentMDP θ) θ rfl rfl rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hco : ∀ θ : Bool,
      sophQHVal (coerciveCommitmentMDP (R := R) θ) 1 2 .temptation = (if θ then 20 else 12) ∧
      sophQHVal (coerciveCommitmentMDP (R := R) θ) 1 2 .committed = (if θ then 20 else 0) ∧
      sophQHVal (coerciveCommitmentMDP (R := R) θ) (1 / 2) 2 .temptation = 12 ∧
      sophQHVal (coerciveCommitmentMDP (R := R) θ) (1 / 2) 2 .committed = (if θ then 20 else 0) ∧
      sophQHPolicy (coerciveCommitmentMDP (R := R) θ) 1 1 .temptation = ProbDist.dirac θ ∧
      sophQHPolicy (coerciveCommitmentMDP (R := R) θ) (1 / 2) 1 .temptation =
        ProbDist.dirac false := fun θ =>
    commitment_stage2_vals (coerciveCommitmentMDP θ) θ rfl rfl rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hop : ∀ θ : Bool,
      sophQHVal (optInCommitmentMDP c θ) 1 2 .temptation = (if θ then 20 else 12) ∧
      sophQHVal (optInCommitmentMDP c θ) 1 2 .committed = (if θ then 20 else 0) ∧
      sophQHVal (optInCommitmentMDP c θ) (1 / 2) 2 .temptation = 12 ∧
      sophQHVal (optInCommitmentMDP c θ) (1 / 2) 2 .committed = (if θ then 20 else 0) ∧
      sophQHPolicy (optInCommitmentMDP c θ) 1 1 .temptation = ProbDist.dirac θ ∧
      sophQHPolicy (optInCommitmentMDP c θ) (1 / 2) 1 .temptation =
        ProbDist.dirac false := fun θ =>
    commitment_stage2_vals (optInCommitmentMDP c θ) θ rfl rfl rfl rfl rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  -- Helper evaluations at `.start` (horizon 3) for status quo and coercion:
  have hsq3 : ∀ (θ : Bool) (β : R),
      sophQHVal (statusQuoCommitmentMDP (R := R) θ) β 3 .start =
        (1 / 2 : R) * sophQHVal (statusQuoCommitmentMDP (R := R) θ) β 2 .temptation := by
    intro θ β
    rw [sophQHVal_succ]
    unfold MDP.policyEvalStep
    have hconst : ∀ a : Bool,
        ((statusQuoCommitmentMDP (R := R) θ).trans .start a).expect
          (fun s' => (statusQuoCommitmentMDP (R := R) θ).reward .start a s' +
            (statusQuoCommitmentMDP (R := R) θ).gamma *
              sophQHVal (statusQuoCommitmentMDP (R := R) θ) β 2 s') =
        (1 / 2 : R) * sophQHVal (statusQuoCommitmentMDP (R := R) θ) β 2 .temptation := fun a => by
      simp [statusQuoCommitmentMDP]
    simp_rw [hconst, ProbDist.expect_const]
  have hco3 : ∀ (θ : Bool) (β : R),
      sophQHVal (coerciveCommitmentMDP (R := R) θ) β 3 .start =
        (1 / 2 : R) * sophQHVal (coerciveCommitmentMDP (R := R) θ) β 2 .committed := by
    intro θ β
    rw [sophQHVal_succ]
    unfold MDP.policyEvalStep
    have hconst : ∀ a : Bool,
        ((coerciveCommitmentMDP (R := R) θ).trans .start a).expect
          (fun s' => (coerciveCommitmentMDP (R := R) θ).reward .start a s' +
            (coerciveCommitmentMDP (R := R) θ).gamma *
              sophQHVal (coerciveCommitmentMDP (R := R) θ) β 2 s') =
        (1 / 2 : R) * sophQHVal (coerciveCommitmentMDP (R := R) θ) β 2 .committed := fun a => by
      simp [coerciveCommitmentMDP]
    simp_rw [hconst, ProbDist.expect_const]
  -- Closed-form status-quo values at `.start`:
  have hsq3_t_1 : sophQHVal (statusQuoCommitmentMDP (R := R) true) 1 3 .start = 10 := by
    rw [hsq3, (hsq true).1]; norm_num
  have hsq3_t_h : sophQHVal (statusQuoCommitmentMDP (R := R) true) (1 / 2) 3 .start = 6 := by
    rw [hsq3, (hsq true).2.2.1]; norm_num
  have hsq3_f_1 : sophQHVal (statusQuoCommitmentMDP (R := R) false) 1 3 .start = 6 := by
    rw [hsq3, (hsq false).1]; norm_num
  have hsq3_f_h : sophQHVal (statusQuoCommitmentMDP (R := R) false) (1 / 2) 3 .start = 6 := by
    rw [hsq3, (hsq false).2.2.1]; norm_num
  -- Closed-form opt-in policies & values at `.start`:
  have hop_tr_f : ∀ θ : Bool, (optInCommitmentMDP c θ).trans .start false =
      ProbDist.dirac .temptation := fun _ => rfl
  have hop_tr_t : ∀ θ : Bool, (optInCommitmentMDP c θ).trans .start true =
      ProbDist.dirac .committed := fun _ => rfl
  have hop_rw_f : ∀ (θ : Bool) (s' : CommitmentState),
      (optInCommitmentMDP c θ).reward .start false s' = 0 := fun _ _ => rfl
  have hop_rw_t : ∀ (θ : Bool) (s' : CommitmentState),
      (optInCommitmentMDP c θ).reward .start true s' = -c := fun _ _ => rfl
  have hop_γ : ∀ θ : Bool, (optInCommitmentMDP c θ).gamma = 1 / 2 := fun _ => rfl
  have hop_pol_t_h : sophQHPolicy (optInCommitmentMDP c true) (1 / 2) 2 .start =
      ProbDist.dirac true := by
    unfold sophQHPolicy presentPolicy
    refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
    cases a
    · simp only [presentQVal, hop_tr_f, hop_tr_t, hop_rw_f, hop_rw_t, hop_γ,
        ProbDist.expect_dirac, (hop true).2.2.1, (hop true).2.2.2.1, ↓reduceIte]
      linarith
    · exact absurd rfl ha
  have hop3_t_h : sophQHVal (optInCommitmentMDP c true) (1 / 2) 3 .start = 10 - c := by
    rw [sophQHVal_succ]
    unfold MDP.policyEvalStep
    rw [hop_pol_t_h, ProbDist.expect_dirac]
    simp only [hop_tr_t, hop_rw_t, hop_γ, ProbDist.expect_dirac, (hop true).2.2.2.1, ↓reduceIte]
    ring
  have hop3_t_1 : sophQHVal (optInCommitmentMDP c true) 1 3 .start = 10 := by
    rw [(qh_eq_rational_at_one (optInCommitmentMDP c true) 3).1, rationalVal_succ, finMax_bool]
    have h2 : rationalVal (optInCommitmentMDP c true) 2 =
        sophQHVal (optInCommitmentMDP c true) 1 2 :=
      (qh_eq_rational_at_one (optInCommitmentMDP c true) 2).1.symm
    rw [h2]
    simp only [hop_tr_f, hop_tr_t, hop_rw_f, hop_rw_t, hop_γ, ProbDist.expect_dirac,
      (hop true).1, (hop true).2.1, ↓reduceIte]
    have h1 : (0 : R) + 1 / 2 * 20 = 10 := by norm_num
    have h2' : -c + 1 / 2 * 20 = 10 - c := by ring
    rw [h1, h2']
    exact max_eq_right (by linarith)
  have hop_pol_f : ∀ β : R, (β = 1 ∨ β = 1 / 2) →
      sophQHPolicy (optInCommitmentMDP c false) β 2 .start = ProbDist.dirac false := by
    intro β hβ
    unfold sophQHPolicy presentPolicy
    refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
    cases a
    · exact absurd rfl ha
    · rcases hβ with rfl | rfl
      · simp only [presentQVal, hop_tr_f, hop_tr_t, hop_rw_f, hop_rw_t, hop_γ,
          ProbDist.expect_dirac, (hop false).1, (hop false).2.1, Bool.false_eq_true, ↓reduceIte]
        linarith
      · simp only [presentQVal, hop_tr_f, hop_tr_t, hop_rw_f, hop_rw_t, hop_γ,
          ProbDist.expect_dirac, (hop false).2.2.1, (hop false).2.2.2.1, Bool.false_eq_true,
          ↓reduceIte]
        linarith
  have hop3_f : ∀ β : R, (β = 1 ∨ β = 1 / 2) →
      sophQHVal (optInCommitmentMDP c false) β 3 .start = 6 := by
    intro β hβ
    rw [sophQHVal_succ]
    unfold MDP.policyEvalStep
    rw [hop_pol_f β hβ, ProbDist.expect_dirac]
    rcases hβ with rfl | rfl
    · simp only [hop_tr_f, hop_rw_f, hop_γ, ProbDist.expect_dirac, (hop false).1,
        Bool.false_eq_true, ↓reduceIte]
      norm_num
    · simp only [hop_tr_f, hop_rw_f, hop_γ, ProbDist.expect_dirac, (hop false).2.2.1]
      norm_num
  -- Behavioral confounding at `.start` in status quo:
  have hconf_start :
      sophQHPolicy (statusQuoCommitmentMDP (R := R) true) (1 / 2) 2 .start =
        sophQHPolicy (statusQuoCommitmentMDP (R := R) false) 1 2 .start := by
    unfold sophQHPolicy presentPolicy
    rw [argmaxPolicy_const_bool _ (by simp [presentQVal, statusQuoCommitmentMDP]),
      argmaxPolicy_const_bool _ (by simp [presentQVal, statusQuoCommitmentMDP])]
  have hconf_temp :
      sophQHPolicy (statusQuoCommitmentMDP (R := R) true) (1 / 2) 1 .temptation =
        sophQHPolicy (statusQuoCommitmentMDP (R := R) false) 1 1 .temptation := by
    rw [(hsq true).2.2.2.2.2, (hsq false).2.2.2.2.1]
  -- Coercive values at `.start`:
  have hco3_t_h : sophQHVal (coerciveCommitmentMDP (R := R) true) (1 / 2) 3 .start = 10 := by
    rw [hco3, (hco true).2.2.2.1]; norm_num
  have hco3_f : ∀ β : R, (β = 1 ∨ β = 1 / 2) →
      sophQHVal (coerciveCommitmentMDP (R := R) false) β 3 .start = 0 := by
    intro β hβ
    rcases hβ with rfl | rfl
    · rw [hco3, (hco false).2.1]; simp
    · rw [hco3, (hco false).2.2.2.1]; simp
  refine ⟨⟨hconf_start, hconf_temp⟩, ?_, ?_, ⟨hsq3_t_1, hop3_t_1⟩, ?_, ?_⟩
  · intro θ β hβ
    cases θ
    · rcases hβ with rfl | rfl
      · rw [hsq3_f_1, hop3_f 1 (Or.inl rfl)]
      · rw [hsq3_f_h, hop3_f (1 / 2) (Or.inr rfl)]
    · rcases hβ with rfl | rfl
      · rw [hsq3_t_1, hop3_t_1]
      · rw [hsq3_t_h, hop3_t_h]; linarith
  · exact ⟨hop_pol_t_h, hsq3_t_h, hop3_t_h, by rw [hsq3_t_h, hop3_t_h]; linarith⟩
  · intro β hβ
    refine ⟨hop_pol_f β hβ, ?_, hop3_f β hβ⟩
    rcases hβ with rfl | rfl
    · exact hsq3_f_1
    · exact hsq3_f_h
  · refine ⟨hco3_t_h, fun β hβ => ⟨hco3_f β hβ, ?_⟩⟩
    rw [hco3_f β hβ]
    rcases hβ with rfl | rfl
    · rw [hsq3_f_1]; norm_num
    · rw [hsq3_f_h]; norm_num

end CommitmentComparison

end VoluntaryCommitment

end Rati.Irrationality
