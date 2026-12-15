/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Channel
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite Information Theory, Misspecified Log-Loss, and Parameter Confounding

Information-theoretic layer over `R := ℝ` built on `Rati.Learning.Channel`:

## Main definitions & results

* **Entropy & KL divergence**: `entropy`, `klDiv`, `AbsCont`, `entropy_nonneg`, `entropy_dirac`,
  `entropy_uniform`, `klDiv_nonneg` (Gibbs' inequality), `klDiv_eq_zero_iff`, `entropy_le_log_card`,
  and the elementary `log_sum_ineq`.
* **Conditional entropy & mutual information**: `condEntropy`, `mutualInfo`,
  `condEntropy_eq_sum_posterior_entropy`, `mutualInfo_eq_klDiv_joint_prod`, `mutualInfo_nonneg`,
  `mutualInfo_le_entropy_prior`, `mutualInfo_le_entropy_marginal`, `mutualInfo_le_min_log_card`,
  `mutualInfo_const_eq_zero`, `mutualInfo_ofDet_injective`, and the **Data Processing Inequality**
  (`mutualInfo_comp_le`).
* **Exact Misspecification Decomposition**: `expectedLogLoss`, `ModelCovers`,
  `expectedLogLoss_self`, `expectedLogLoss_eq_condEntropy_add_kl`, `expectedLogLoss_ge_condEntropy`,
  and **`expectedLogLoss_gt_prior_iff`** (exact characterization of when misspecified inference
  performs strictly worse than sticking to the prior).
* **Joint `(θ, ψ)` Parameter Extraction**: `condMutualInfoGivenPsi` and
  `mutualInfo_marginalizePsi_le_condMutualInfoGivenPsi` (knowing the irrationality parameter `ψ`
  weakly increases mutual information about `θ`, with the gap measuring confounding).
-/

namespace Rati.Learning

open Real

section EntropyAndKL

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Shannon entropy (in nats) of a finite real probability distribution. -/
noncomputable def entropy (p : ProbDist α ℝ) : ℝ :=
  ∑ a : α, Real.negMulLog (p a)

/-- Absolute continuity / support containment `supp(p) ⊆ supp(q)` for finite distributions. -/
def AbsCont (p q : ProbDist α ℝ) : Prop :=
  ∀ a, p a ≠ 0 → q a ≠ 0

lemma AbsCont.refl (p : ProbDist α ℝ) : AbsCont p p := fun _ h => h

lemma AbsCont.pos_of_pos {p q : ProbDist α ℝ} (h : AbsCont p q) {a : α} (hp : 0 < p a) :
    0 < q a :=
  lt_of_le_of_ne (q.nonneg a) (Ne.symm (h a (ne_of_gt hp)))

/-- Kullback-Leibler divergence `D_KL(p ‖ q)` (meaningful under `AbsCont p q`). -/
noncomputable def klDiv (p q : ProbDist α ℝ) : ℝ :=
  ∑ a : α, p a * Real.log (p a / q a)

lemma entropy_nonneg (p : ProbDist α ℝ) : 0 ≤ entropy p :=
  Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg (p.nonneg a) (p.le_one a)

@[simp]
lemma entropy_dirac [DecidableEq α] (a : α) :
    entropy (ProbDist.dirac (R := ℝ) a) = 0 := by
  unfold entropy
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x = a
  · simp [hx]
  · simp [hx]

lemma entropy_uniform [Nonempty α] :
    entropy (ProbDist.uniform (α := α) (R := ℝ)) = Real.log (Fintype.card α) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold entropy
  simp only [ProbDist.uniform_apply, Real.negMulLog, Real.log_inv, mul_neg,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- Pointwise Gibbs bound: for `a ≥ 0`, `b ≥ 0` with `b = 0 → a = 0`,
`a - b ≤ a * log (a / b)`. -/
lemma sub_le_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 → b ≠ 0) :
    a - b ≤ a * Real.log (a / b) := by
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := by
      by_contra h
      exact hab h hb0
    simp [ha0, hb0]
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hr : 0 ≤ a / b := div_nonneg ha (le_of_lt hb_pos)
    have h1 := Real.self_sub_one_le_mul_log hr
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hb_pos)
    have hEq1 : b * (a / b - 1) = a - b := by field_simp
    have hEq2 : b * (a / b * Real.log (a / b)) = a * Real.log (a / b) := by field_simp
    linarith

/-- Strict pointwise Gibbs bound when `a ≠ b`. -/
lemma sub_lt_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 → b ≠ 0)
    (hne : a ≠ b) : a - b < a * Real.log (a / b) := by
  by_cases hb0 : b = 0
  · have ha0 : a = 0 := by
      by_contra h
      exact hab h hb0
    exact absurd (ha0.trans hb0.symm) hne
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hr : 0 ≤ a / b := div_nonneg ha (le_of_lt hb_pos)
    have hr_ne : a / b ≠ 1 := by
      intro h
      exact hne ((div_eq_one_iff_eq hb0).mp h)
    have h1 := Real.self_sub_one_lt_mul_log hr hr_ne
    have h2 := mul_lt_mul_of_pos_left h1 hb_pos
    have hEq1 : b * (a / b - 1) = a - b := by field_simp
    have hEq2 : b * (a / b * Real.log (a / b)) = a * Real.log (a / b) := by field_simp
    linarith

/-- **Gibbs' inequality**: `0 ≤ D_KL(p ‖ q)` whenever `supp(p) ⊆ supp(q)`. -/
theorem klDiv_nonneg {p q : ProbDist α ℝ} (h : AbsCont p q) : 0 ≤ klDiv p q := by
  have hsum : ∑ a : α, (p a - q a) ≤ ∑ a : α, p a * Real.log (p a / q a) :=
    Finset.sum_le_sum fun a _ => sub_le_mul_log_div (p.nonneg a) (q.nonneg a) (h a)
  rw [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self] at hsum
  exact hsum

/-- `D_KL(p ‖ q) = 0` iff `p = q` (under `AbsCont p q`). -/
theorem klDiv_eq_zero_iff {p q : ProbDist α ℝ} (h : AbsCont p q) :
    klDiv p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    ext a
    by_contra hne
    have hlt : ∑ x : α, (p x - q x) < ∑ x : α, p x * Real.log (p x / q x) :=
      Finset.sum_lt_sum (fun x _ => sub_le_mul_log_div (p.nonneg x) (q.nonneg x) (h x))
        ⟨a, Finset.mem_univ a, sub_lt_mul_log_div (p.nonneg a) (q.nonneg a) (h a) hne⟩
    rw [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self] at hlt
    exact (ne_of_gt hlt) hzero
  · rintro rfl
    unfold klDiv
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : p a = 0
    · simp [ha]
    · simp [div_self ha]

/-- **Log-sum inequality** over any finset `s`. -/
theorem log_sum_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, a i ≠ 0 → b i ≠ 0) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA_nn : 0 ≤ A := Finset.sum_nonneg ha
  have hB_nn : 0 ≤ B := Finset.sum_nonneg hb
  by_cases hA0 : A = 0
  · have ha0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0
    have hR : ∑ i ∈ s, a i * Real.log (a i / b i) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [ha0 i hi]
    simp [hA0, hR]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hB_pos : 0 < B := by
      by_contra hle
      have hB0 : B = 0 := le_antisymm (not_lt.mp hle) hB_nn
      have hb0 : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hb).mp hB0
      have ha0 : ∀ i ∈ s, a i = 0 := fun i hi => by
        by_contra hne
        exact hab i hi hne (hb0 i hi)
      exact hA0 (Finset.sum_eq_zero ha0)
    -- Apply pointwise Gibbs bound to `p_i = a_i / A` and `q_i = b_i / B`
    have hterm : ∀ i ∈ s,
        (a i / A) - (b i / B) ≤ (a i / A) * Real.log ((a i / A) / (b i / B)) := by
      intro i hi
      apply sub_le_mul_log_div (div_nonneg (ha i hi) (le_of_lt hA_pos))
        (div_nonneg (hb i hi) (le_of_lt hB_pos))
      intro hne
      have hai : a i ≠ 0 := fun h => hne (by simp [h])
      exact div_ne_zero (hab i hi hai) (ne_of_gt hB_pos)
    have hsum := Finset.sum_le_sum hterm
    have hL : ∑ i ∈ s, (a i / A - b i / B) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
        div_self (ne_of_gt hA_pos), div_self (ne_of_gt hB_pos), sub_self]
    rw [hL] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hA_pos)
    rw [mul_zero, Finset.mul_sum] at hmul
    have hrewrite :
        ∑ i ∈ s, A * ((a i / A) * Real.log ((a i / A) / (b i / B))) =
        (∑ i ∈ s, a i * Real.log (a i / b i)) - A * Real.log (A / B) := by
      have h1 : ∀ i ∈ s,
          A * ((a i / A) * Real.log ((a i / A) / (b i / B))) =
            a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
        intro i hi
        by_cases hai : a i = 0
        · simp [hai]
        · have hai_pos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hai)
          have hbi_pos : 0 < b i := lt_of_le_of_ne (hb i hi) (Ne.symm (hab i hi hai))
          have hdiv : (a i / A) / (b i / B) = (a i / b i) / (A / B) := by field_simp
          rw [hdiv, Real.log_div (ne_of_gt (div_pos hai_pos hbi_pos))
            (ne_of_gt (div_pos hA_pos hB_pos))]
          field_simp [ne_of_gt hA_pos]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith

/-- Maximum-entropy bound: `H(p) ≤ log |α|`. -/
theorem entropy_le_log_card [Nonempty α] (p : ProbDist α ℝ) :
    entropy p ≤ Real.log (Fintype.card α) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hac : AbsCont p (ProbDist.uniform (α := α) (R := ℝ)) := fun a _ =>
    inv_ne_zero (ne_of_gt hcard_pos)
  have hkl : 0 ≤ klDiv p (ProbDist.uniform (α := α) (R := ℝ)) := klDiv_nonneg hac
  have hEq : klDiv p (ProbDist.uniform (α := α) (R := ℝ)) =
      Real.log (Fintype.card α) - entropy p := by
    unfold klDiv entropy
    have hterm : ∀ a : α,
        p a * Real.log (p a / (ProbDist.uniform (α := α) (R := ℝ)) a) =
          p a * Real.log (Fintype.card α) - Real.negMulLog (p a) := by
      intro a
      simp only [ProbDist.uniform_apply, div_inv_eq_mul, Real.negMulLog]
      by_cases hp : p a = 0
      · simp [hp]
      · rw [Real.log_mul hp (ne_of_gt hcard_pos)]
        ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_eq_one, one_mul]
  linarith

end EntropyAndKL

section ChannelInformation

variable {Θ Ψ Y Z : Type*} [Fintype Θ] [Fintype Ψ] [Fintype Y] [Fintype Z]

/-- Conditional entropy `H(Θ | Y_K)` of `Θ ∼ prior` given `Y ∼ K(· | Θ)`. -/
noncomputable def condEntropy (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) : ℝ :=
  - ∑ θ : Θ, ∑ y : Y,
      (prior θ * K θ y) * Real.log ((prior θ * K θ y) / K.marginal prior y)

/-- Mutual information `I(Θ; Y_K) = H(Θ) - H(Θ | Y_K)`. -/
noncomputable def mutualInfo (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) : ℝ :=
  entropy prior - condEntropy prior K

lemma joint_absCont_marginal (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (θ : Θ) (y : Y)
    (h : prior θ * K θ y ≠ 0) : K.marginal prior y ≠ 0 := by
  have hpos : 0 < prior θ * K θ y :=
    lt_of_le_of_ne (mul_nonneg (prior.nonneg θ) ((K θ).nonneg y)) (Ne.symm h)
  have hle : prior θ * K θ y ≤ K.marginal prior y :=
    Finset.single_le_sum
      (fun θ' _ => mul_nonneg (prior.nonneg θ') ((K θ').nonneg y)) (Finset.mem_univ θ)
  exact ne_of_gt (lt_of_lt_of_le hpos hle)

/-- `H(Θ | Y_K)` equals the marginal expectation of the posterior entropy `H(P_K(· | y))`. -/
theorem condEntropy_eq_sum_posterior_entropy (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    condEntropy prior K =
      ∑ y : Y, if hy : 0 < K.marginal prior y then
        K.marginal prior y * entropy (K.posterior prior y hy)
      else 0 := by
  unfold condEntropy
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · unfold entropy
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [Real.negMulLog, Channel.posterior_apply]
    have hmy : K.marginal prior y ≠ 0 := ne_of_gt hy
    field_simp [hmy]
  · have hmy0 : K.marginal prior y = 0 :=
      le_antisymm (not_lt.mp hy) ((K.marginal prior).nonneg y)
    have hall : ∀ θ : Θ, prior θ * K θ y = 0 := by
      intro θ
      by_contra hne
      exact joint_absCont_marginal prior K θ y hne hmy0
    simp [hall]

lemma condEntropy_nonneg (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    0 ≤ condEntropy prior K := by
  rw [condEntropy_eq_sum_posterior_entropy]
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs with hy
  · exact mul_nonneg (le_of_lt hy) (entropy_nonneg _)
  · exact le_rfl

/-- `I(Θ; Y_K) = D_KL(P_{Θ, Y} ‖ P_Θ ⊗ P_Y)`. -/
theorem mutualInfo_eq_klDiv_joint_prod (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    mutualInfo prior K = klDiv (K.joint prior) (prior.prod (K.marginal prior)) := by
  unfold mutualInfo entropy condEntropy klDiv
  rw [sub_neg_eq_add, Fintype.sum_prod_type]
  have h1 : ∀ θ : Θ, Real.negMulLog (prior θ) =
      ∑ y : Y, -(prior θ * K θ y) * Real.log (prior θ) := by
    intro θ
    simp only [Real.negMulLog, neg_mul]
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (K θ).sum_eq_one, mul_one]
  simp_rw [h1]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Channel.joint_apply, ProbDist.prod_apply]
  by_cases h0 : prior θ * K θ y = 0
  · simp [h0]
  · have hp : prior θ ≠ 0 := left_ne_zero_of_mul h0
    have hk : K θ y ≠ 0 := right_ne_zero_of_mul h0
    have hm : K.marginal prior y ≠ 0 := joint_absCont_marginal prior K θ y h0
    have hdiv1 : (prior θ * K θ y) / (prior θ * K.marginal prior y) =
        K θ y / K.marginal prior y := mul_div_mul_left _ _ hp
    rw [hdiv1, Real.log_div h0 hm, Real.log_mul hp hk, Real.log_div hk hm]
    ring

lemma joint_absCont_prod (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    AbsCont (K.joint prior) (prior.prod (K.marginal prior)) := by
  intro x hx
  simp only [Channel.joint_apply] at hx
  simp only [ProbDist.prod_apply]
  exact mul_ne_zero (left_ne_zero_of_mul hx) (joint_absCont_marginal prior K x.1 x.2 hx)

theorem mutualInfo_nonneg (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    0 ≤ mutualInfo prior K := by
  rw [mutualInfo_eq_klDiv_joint_prod]
  exact klDiv_nonneg (joint_absCont_prod prior K)

theorem mutualInfo_le_entropy_prior (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    mutualInfo prior K ≤ entropy prior := by
  unfold mutualInfo
  linarith [condEntropy_nonneg prior K]

/-- Symmetry form: `I(Θ; Y_K) ≤ H(Y_K)` via `H(Y_K | Θ) ≥ 0`. -/
theorem mutualInfo_le_entropy_marginal (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    mutualInfo prior K ≤ entropy (K.marginal prior) := by
  rw [mutualInfo_eq_klDiv_joint_prod]
  have hdiff : entropy (K.marginal prior) -
      klDiv (K.joint prior) (prior.prod (K.marginal prior)) =
      ∑ θ : Θ, prior θ * entropy (K θ) := by
    unfold entropy klDiv
    rw [Fintype.sum_prod_type]
    have hmarg : ∑ y : Y, Real.negMulLog (K.marginal prior y) =
        ∑ θ : Θ, ∑ y : Y, -(prior θ * K θ y) * Real.log (K.marginal prior y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul,
        Channel.marginal_apply]
    rw [hmarg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Channel.joint_apply, ProbDist.prod_apply, Real.negMulLog]
    by_cases h0 : prior θ * K θ y = 0
    · rcases mul_eq_zero.mp h0 with hp | hk
      · simp [hp]
      · simp [hk]
    · have hp : prior θ ≠ 0 := left_ne_zero_of_mul h0
      have hk : K θ y ≠ 0 := right_ne_zero_of_mul h0
      have hm : K.marginal prior y ≠ 0 := joint_absCont_marginal prior K θ y h0
      have hdiv : (prior θ * K θ y) / (prior θ * K.marginal prior y) =
          K θ y / K.marginal prior y := mul_div_mul_left _ _ hp
      rw [hdiv, Real.log_div hk hm]
      ring
  have hnn : 0 ≤ ∑ θ : Θ, prior θ * entropy (K θ) :=
    Finset.sum_nonneg fun θ _ => mul_nonneg (prior.nonneg θ) (entropy_nonneg (K θ))
  linarith

theorem mutualInfo_le_min_log_card [Nonempty Θ] [Nonempty Y]
    (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    mutualInfo prior K ≤ min (Real.log (Fintype.card Θ)) (Real.log (Fintype.card Y)) :=
  le_min (le_trans (mutualInfo_le_entropy_prior prior K) (entropy_le_log_card prior))
    (le_trans (mutualInfo_le_entropy_marginal prior K) (entropy_le_log_card _))

/-- A constant channel carries zero mutual information. -/
theorem mutualInfo_const_eq_zero (prior : ProbDist Θ ℝ) (q : ProbDist Y ℝ) :
    mutualInfo prior ⟨fun _ => q⟩ = 0 := by
  rw [mutualInfo_eq_klDiv_joint_prod, klDiv_eq_zero_iff (joint_absCont_prod prior _)]
  ext x
  simp [Channel.joint_apply, ProbDist.prod_apply, Channel.marginal_apply, ← Finset.sum_mul,
    prior.sum_eq_one]

/-- Any injective deterministic channel achieves zero conditional entropy and full mutual
information `I(Θ; f(Θ)) = H(Θ)`. -/
theorem condEntropy_ofDet_injective [DecidableEq Y] (prior : ProbDist Θ ℝ) {f : Θ → Y}
    (hf : Function.Injective f) :
    condEntropy prior (Channel.ofDet (R := ℝ) f) = 0 := by
  unfold condEntropy
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero fun θ _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = f θ
  · subst hy
    have hmarg : (Channel.ofDet (R := ℝ) f).marginal prior (f θ) = prior θ := by
      simp only [Channel.marginal_apply, Channel.ofDet_apply]
      rw [Finset.sum_eq_single θ]
      · simp
      · intro θ' _ hne
        have : f θ ≠ f θ' := fun h => hne (hf h).symm
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ θ) h
    rw [hmarg]
    simp only [Channel.ofDet_apply, ↓reduceIte, mul_one]
    by_cases hp : prior θ = 0
    · simp [hp]
    · simp [div_self hp]
  · simp [Channel.ofDet_apply, hy]

theorem mutualInfo_ofDet_injective [DecidableEq Y] (prior : ProbDist Θ ℝ) {f : Θ → Y}
    (hf : Function.Injective f) :
    mutualInfo prior (Channel.ofDet (R := ℝ) f) = entropy prior := by
  unfold mutualInfo
  rw [condEntropy_ofDet_injective prior hf, sub_zero]

/-- **Data Processing Inequality**: post-processing (Blackwell garbling) cannot increase
mutual information: `I(Θ; Z) ≤ I(Θ; Y)` for `Z ∼ G(· | Y)`. -/
theorem mutualInfo_comp_le (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) :
    mutualInfo prior (G.comp K) ≤ mutualInfo prior K := by
  rw [mutualInfo_eq_klDiv_joint_prod, mutualInfo_eq_klDiv_joint_prod]
  unfold klDiv
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun θ _ => ?_
  have hstep : ∀ z : Z,
      (G.comp K).joint prior (θ, z) *
        Real.log ((G.comp K).joint prior (θ, z) / (prior.prod ((G.comp K).marginal prior)) (θ, z)) ≤
      ∑ y : Y, (K.joint prior (θ, y) * G y z) *
        Real.log ((K.joint prior (θ, y) * G y z) /
          ((prior.prod (K.marginal prior)) (θ, y) * G y z)) := by
    intro z
    have hA : (G.comp K).joint prior (θ, z) = ∑ y : Y, K.joint prior (θ, y) * G y z := by
      simp only [Channel.joint_apply, Channel.comp_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hB : (prior.prod ((G.comp K).marginal prior)) (θ, z) =
        ∑ y : Y, (prior.prod (K.marginal prior)) (θ, y) * G y z := by
      simp only [ProbDist.prod_apply, Channel.marginal_apply, Channel.comp_apply]
      calc prior θ * ∑ θ' : Θ, prior θ' * ∑ y : Y, K θ' y * G y z
          = prior θ * ∑ y : Y, (∑ θ' : Θ, prior θ' * K θ' y) * G y z := by
            congr 1
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun θ' _ => by ring
        _ = ∑ y : Y, (prior θ * ∑ θ' : Θ, prior θ' * K θ' y) * G y z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
    rw [hA, hB]
    refine log_sum_ineq Finset.univ
      (fun y => K.joint prior (θ, y) * G y z)
      (fun y => (prior.prod (K.marginal prior)) (θ, y) * G y z)
      (fun y _ => mul_nonneg ((K.joint prior).nonneg (θ, y)) ((G y).nonneg z))
      (fun y _ => mul_nonneg ((prior.prod (K.marginal prior)).nonneg (θ, y)) ((G y).nonneg z))
      (fun y _ hne => ?_)
    exact mul_ne_zero (joint_absCont_prod prior K (θ, y) (left_ne_zero_of_mul hne))
      (right_ne_zero_of_mul hne)
  calc ∑ z : Z, (G.comp K).joint prior (θ, z) *
          Real.log ((G.comp K).joint prior (θ, z) /
            (prior.prod ((G.comp K).marginal prior)) (θ, z))
      ≤ ∑ z : Z, ∑ y : Y, (K.joint prior (θ, y) * G y z) *
          Real.log ((K.joint prior (θ, y) * G y z) /
            ((prior.prod (K.marginal prior)) (θ, y) * G y z)) :=
        Finset.sum_le_sum fun z _ => hstep z
    _ = ∑ y : Y, ∑ z : Z, (K.joint prior (θ, y) * G y z) *
          Real.log ((K.joint prior (θ, y) * G y z) /
            ((prior.prod (K.marginal prior)) (θ, y) * G y z)) := Finset.sum_comm
    _ = ∑ y : Y, K.joint prior (θ, y) *
          Real.log (K.joint prior (θ, y) / (prior.prod (K.marginal prior)) (θ, y)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hinner : ∀ z : Z,
            (K.joint prior (θ, y) * G y z) *
              Real.log ((K.joint prior (θ, y) * G y z) /
                ((prior.prod (K.marginal prior)) (θ, y) * G y z)) =
            G y z * (K.joint prior (θ, y) *
              Real.log (K.joint prior (θ, y) / (prior.prod (K.marginal prior)) (θ, y))) := by
          intro z
          by_cases hg : G y z = 0
          · simp [hg]
          · rw [mul_div_mul_right _ _ hg]
            ring
        simp_rw [hinner]
        rw [← Finset.sum_mul, (G y).sum_eq_one, one_mul]

/-- Blackwell dominance implies mutual-information dominance under every prior. -/
theorem mutualInfo_le_of_blackwellDominates (prior : ProbDist Θ ℝ)
    {K₁ : Channel Θ Y ℝ} {K₂ : Channel Θ Z ℝ} (hdom : K₁.BlackwellDominates K₂) :
    mutualInfo prior K₂ ≤ mutualInfo prior K₁ := by
  rcases hdom with ⟨G, rfl⟩
  exact mutualInfo_comp_le prior K₁ G

/-! ### Misspecified Bayesian Expected Log-Loss -/

/-- Support condition guaranteeing finite misspecified log-loss: every `(θ, y)` with positive
ground-truth probability has positive assumed likelihood. -/
def ModelCovers (prior : ProbDist Θ ℝ) (K_true K_assumed : Channel Θ Y ℝ) : Prop :=
  ∀ θ y, prior θ * K_true θ y ≠ 0 → K_assumed θ y ≠ 0

theorem ModelCovers.refl (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    ModelCovers prior K K := fun _ _ h => right_ne_zero_of_mul h

/-- Even when both observations have positive marginal mass, a reversed deterministic
model puts zero likelihood on the true parameter. A finite posterior log loss is undefined. -/
theorem reversed_model_not_covered :
    ¬ ModelCovers (ProbDist.uniform (α := Bool) (R := ℝ)) Channel.id
      (Channel.ofDet Bool.not) := by
  intro h
  have bad := h true true (by norm_num [Channel.id, ProbDist.uniform_apply])
  simp at bad

/-- Coverage is required at the definition to avoid interpreting Lean's real log at zero
as a finite loss for an impossible prediction. Expected posterior log-loss
of a Bayesian learner assuming `K_assumed` when data is generated
by `K_true`: `𝔼_{(θ, y) ∼ P_{K_true}} [-log P_{K_assumed}(θ | y)]`. -/
noncomputable def expectedLogLoss (prior : ProbDist Θ ℝ)
    (K_true K_assumed : Channel Θ Y ℝ) (_hcov : ModelCovers prior K_true K_assumed) : ℝ :=
  - ∑ θ : Θ, ∑ y : Y,
      (prior θ * K_true θ y) *
        Real.log ((prior θ * K_assumed θ y) / K_assumed.marginal prior y)

/-- Expected posterior KL divergence
`𝔼_{y ∼ P_{K_true}}[D_KL(P_{K_true}(·|y) ‖ P_{K_assumed}(·|y))]`. -/
noncomputable def expectedPosteriorKL (prior : ProbDist Θ ℝ)
    (K_true K_assumed : Channel Θ Y ℝ) (_hcov : ModelCovers prior K_true K_assumed) : ℝ :=
  ∑ y : Y, if hy : 0 < K_true.marginal prior y then
    if hy' : 0 < K_assumed.marginal prior y then
      K_true.marginal prior y *
        klDiv (K_true.posterior prior y hy) (K_assumed.posterior prior y hy')
    else 0
  else 0

lemma expectedLogLoss_self (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    expectedLogLoss prior K K (.refl _ _) = condEntropy prior K := rfl

lemma expectedPosteriorKL_nonneg (prior : ProbDist Θ ℝ)
    {K_true K_assumed : Channel Θ Y ℝ} (hcov : ModelCovers prior K_true K_assumed) :
    0 ≤ expectedPosteriorKL prior K_true K_assumed hcov := by
  unfold expectedPosteriorKL
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs with hy hy'
  · refine mul_nonneg (le_of_lt hy) (klDiv_nonneg fun θ hne => ?_)
    simp only [Channel.posterior_apply] at hne ⊢
    have hnum : prior θ * K_true θ y ≠ 0 := fun h => hne (by simp [h])
    exact div_ne_zero (mul_ne_zero (left_ne_zero_of_mul hnum) (hcov θ y hnum)) (ne_of_gt hy')
  · exact le_rfl
  · exact le_rfl

/-- **Exact Misspecification Decomposition**:
`LogLoss(K_assumed ‖ K_true) = H(Θ | Y_{K_true}) + 𝔼_y[D_KL(P_{K_true} ‖ P_{K_assumed})]`. -/
theorem expectedLogLoss_eq_condEntropy_add_kl (prior : ProbDist Θ ℝ)
    {K_true K_assumed : Channel Θ Y ℝ} (hcov : ModelCovers prior K_true K_assumed) :
    expectedLogLoss prior K_true K_assumed hcov =
      condEntropy prior K_true + expectedPosteriorKL prior K_true K_assumed hcov := by
  unfold expectedLogLoss condEntropy expectedPosteriorKL
  conv_lhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  conv_rhs =>
    arg 1
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy hy'
  · unfold klDiv
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [Channel.posterior_apply]
    by_cases h0 : prior θ * K_true θ y = 0
    · simp [h0]
    · have hp : prior θ ≠ 0 := left_ne_zero_of_mul h0
      have ha : K_assumed θ y ≠ 0 := hcov θ y h0
      have hmt : K_true.marginal prior y ≠ 0 := ne_of_gt hy
      have hma : K_assumed.marginal prior y ≠ 0 := ne_of_gt hy'
      have hnum_a : prior θ * K_assumed θ y ≠ 0 := mul_ne_zero hp ha
      have hratio : ((prior θ * K_true θ y) / K_true.marginal prior y) /
          ((prior θ * K_assumed θ y) / K_assumed.marginal prior y) ≠ 0 :=
        div_ne_zero (div_ne_zero h0 hmt) (div_ne_zero hnum_a hma)
      have _ := hratio
      rw [Real.log_div (div_ne_zero h0 hmt) (div_ne_zero hnum_a hma)]
      have hmul : K_true.marginal prior y * ((prior θ * K_true θ y) / K_true.marginal prior y) =
          prior θ * K_true θ y := mul_div_cancel₀ _ hmt
      calc -(prior θ * K_true θ y *
              Real.log (prior θ * K_assumed θ y / K_assumed.marginal prior y))
          = -(prior θ * K_true θ y *
              Real.log (prior θ * K_true θ y / K_true.marginal prior y)) +
            prior θ * K_true θ y *
              (Real.log (prior θ * K_true θ y / K_true.marginal prior y) -
                Real.log (prior θ * K_assumed θ y / K_assumed.marginal prior y)) := by ring
        _ = -(prior θ * K_true θ y *
              Real.log (prior θ * K_true θ y / K_true.marginal prior y)) +
            K_true.marginal prior y *
              ((prior θ * K_true θ y / K_true.marginal prior y) *
                (Real.log (prior θ * K_true θ y / K_true.marginal prior y) -
                  Real.log (prior θ * K_assumed θ y / K_assumed.marginal prior y))) := by
              rw [← mul_assoc, hmul]
  · -- Contradiction: `0 < K_true.marginal prior y` implies `0 < K_assumed.marginal prior y`.
    exfalso
    have hnot : ¬ ∀ θ : Θ, prior θ * K_true θ y = 0 := by
      intro hall
      have h0 : K_true.marginal prior y = 0 := by
        simp [Channel.marginal_apply, hall]
      linarith
    push Not at hnot
    rcases hnot with ⟨θ, hne⟩
    have ha_pos : 0 < prior θ * K_assumed θ y :=
      lt_of_le_of_ne (mul_nonneg (prior.nonneg θ) ((K_assumed θ).nonneg y))
        (Ne.symm (mul_ne_zero (left_ne_zero_of_mul hne) (hcov θ y hne)))
    have hle : prior θ * K_assumed θ y ≤ K_assumed.marginal prior y :=
      Finset.single_le_sum
        (fun θ' _ => mul_nonneg (prior.nonneg θ') ((K_assumed θ').nonneg y)) (Finset.mem_univ θ)
    exact hy' (lt_of_lt_of_le ha_pos hle)
  · have hmy0 : K_true.marginal prior y = 0 :=
      le_antisymm (not_lt.mp hy) ((K_true.marginal prior).nonneg y)
    have hall : ∀ θ : Θ, prior θ * K_true θ y = 0 := by
      intro θ
      by_contra hne
      exact joint_absCont_marginal prior K_true θ y hne hmy0
    simp [hall]

/-- Exact Bayes optimality: well-specified inference minimizes expected log-loss. -/
theorem expectedLogLoss_ge_condEntropy (prior : ProbDist Θ ℝ)
    {K_true K_assumed : Channel Θ Y ℝ} (hcov : ModelCovers prior K_true K_assumed) :
    condEntropy prior K_true ≤ expectedLogLoss prior K_true K_assumed hcov := by
  rw [expectedLogLoss_eq_condEntropy_add_kl prior hcov]
  linarith [expectedPosteriorKL_nonneg prior hcov]

/-- **Exact "Worse Than Sticking to the Prior" Characterization**:
Misspecified Bayesian inference has strictly higher expected log-loss than the prior entropy `H(Θ)`
if and only if the expected posterior KL penalty exceeds the true mutual information `I(Θ; Y)`. -/
theorem expectedLogLoss_gt_prior_iff (prior : ProbDist Θ ℝ)
    {K_true K_assumed : Channel Θ Y ℝ} (hcov : ModelCovers prior K_true K_assumed) :
    entropy prior < expectedLogLoss prior K_true K_assumed hcov ↔
      mutualInfo prior K_true < expectedPosteriorKL prior K_true K_assumed hcov := by
  rw [expectedLogLoss_eq_condEntropy_add_kl prior hcov]
  unfold mutualInfo
  constructor <;> intro h <;> linarith

/-! ### Joint `(θ, ψ)` Parameter Extraction & Confounding -/

/-- Expected mutual information about `θ` given known irrationality parameter `ψ ∼ ν`:
`I(Θ; Y | Ψ) = ∑ ψ, ν(ψ) * I(Θ; Y | Ψ = ψ)`. -/
noncomputable def condMutualInfoGivenPsi (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) : ℝ :=
  ∑ ψ : Ψ, ν ψ * mutualInfo prior (K.slicePsi ψ)

/-- Under independent `(Θ, Ψ) ∼ prior ⊗ ν`, marginalizing out an unknown irrationality parameter
`ψ` cannot increase mutual information about `θ`:
`I(Θ; Y) ≤ I(Θ; Y | Ψ)`. -/
theorem mutualInfo_marginalizePsi_le_condMutualInfoGivenPsi
    (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ) (K : Channel (Θ × Ψ) Y ℝ) :
    mutualInfo prior (K.marginalizePsi ν) ≤ condMutualInfoGivenPsi prior ν K := by
  unfold condMutualInfoGivenPsi
  rw [mutualInfo_eq_klDiv_joint_prod]
  simp_rw [mutualInfo_eq_klDiv_joint_prod]
  unfold klDiv
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun θ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  have hA : (K.marginalizePsi ν).joint prior (θ, y) =
      ∑ ψ : Ψ, ν ψ * (K.slicePsi ψ).joint prior (θ, y) := by
    simp only [Channel.joint_apply, Channel.marginalizePsi_apply, Channel.slicePsi_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => by ring
  have hB : (prior.prod ((K.marginalizePsi ν).marginal prior)) (θ, y) =
      ∑ ψ : Ψ, ν ψ * (prior.prod ((K.slicePsi ψ).marginal prior)) (θ, y) := by
    simp only [ProbDist.prod_apply, Channel.marginal_apply, Channel.marginalizePsi_apply,
      Channel.slicePsi_apply]
    calc prior θ * ∑ θ' : Θ, prior θ' * ∑ ψ : Ψ, ν ψ * K (θ', ψ) y
        = prior θ * ∑ ψ : Ψ, ν ψ * ∑ θ' : Θ, prior θ' * K (θ', ψ) y := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun θ' _ => by ring
      _ = ∑ ψ : Ψ, ν ψ * (prior θ * ∑ θ' : Θ, prior θ' * K (θ', ψ) y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ψ _ => by ring
  rw [hA, hB]
  calc (∑ ψ : Ψ, ν ψ * (K.slicePsi ψ).joint prior (θ, y)) *
        Real.log ((∑ ψ : Ψ, ν ψ * (K.slicePsi ψ).joint prior (θ, y)) /
          (∑ ψ : Ψ, ν ψ * (prior.prod ((K.slicePsi ψ).marginal prior)) (θ, y)))
      ≤ ∑ ψ : Ψ, (ν ψ * (K.slicePsi ψ).joint prior (θ, y)) *
          Real.log ((ν ψ * (K.slicePsi ψ).joint prior (θ, y)) /
            (ν ψ * (prior.prod ((K.slicePsi ψ).marginal prior)) (θ, y))) := by
        refine log_sum_ineq Finset.univ
          (fun ψ => ν ψ * (K.slicePsi ψ).joint prior (θ, y))
          (fun ψ => ν ψ * (prior.prod ((K.slicePsi ψ).marginal prior)) (θ, y))
          (fun ψ _ => mul_nonneg (ν.nonneg ψ) (((K.slicePsi ψ).joint prior).nonneg (θ, y)))
          (fun ψ _ => mul_nonneg (ν.nonneg ψ)
            ((prior.prod ((K.slicePsi ψ).marginal prior)).nonneg (θ, y)))
          (fun ψ _ hne => mul_ne_zero (left_ne_zero_of_mul hne)
            (joint_absCont_prod prior (K.slicePsi ψ) (θ, y) (right_ne_zero_of_mul hne)))
    _ = ∑ ψ : Ψ, ν ψ * ((K.slicePsi ψ).joint prior (θ, y) *
          Real.log ((K.slicePsi ψ).joint prior (θ, y) /
            (prior.prod ((K.slicePsi ψ).marginal prior)) (θ, y))) := by
        refine Finset.sum_congr rfl fun ψ _ => ?_
        by_cases hν : ν ψ = 0
        · simp [hν]
        · rw [mul_div_mul_left _ _ hν, mul_assoc]

end ChannelInformation

end Rati.Learning
