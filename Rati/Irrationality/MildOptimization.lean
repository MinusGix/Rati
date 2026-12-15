/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.QuantilizerBounds

/-!
# Mild Optimization: KL-Regularization Duality, Goodhart Separations, and Trajectory Dichotomy

Formalizes the mathematical theory comparing **KL-regularized (Gibbs / entropic) optimization**
and **Quantilization** as mild optimization paradigms, together with exact Goodhart separation
theorems and the action-level vs. trajectory-level compounding dichotomy:

## Main definitions & results

1. **KL-Regularized / Gibbs Variational Duality**:
   * `klRegZ`, `klRegPolicy`, `klRegValue`, `withKLReg`.
   * **`klReg_variational_identity`**: for every `p` with `AbsCont p b` and `β ≠ 0`,
     `p.expect q - (1 / β) * klDiv p b = klRegValue b β q - (1 / β) * klDiv p (klRegPolicy b β q)`.
   * **`expect_sub_kl_le_klRegValue`** & **`expect_sub_kl_eq_klRegValue_iff`**: exact variational
     optimality and uniqueness of the Gibbs tilted policy via `klDiv_eq_zero_iff`.
   * **`klRegValue_mono`**, **`klRegValue_nonExpansive`**, **`withKLReg_isMonotone`**, and
     **`withKLReg_isLipschitz`**: automatic Bellman monotonicity and strict contractivity.
2. **Extreme Goodhart Separation (`quantilizer_beats_klReg_under_extreme_goodhart`)**:
   * On a 2-action wireheading problem (`b 0 = 9/10`, `b 1 = 1/10`, `q = 1/2`, true rewards
     `(1, -2)`, proxy `(1, M)`): for EVERY fixed `β > 0` and EVERY `ε > 0`, there exists `M > 1`
     where `klRegPolicy` places probability `≥ 1 - ε` on wireheading and achieves true expected
     reward `< -1`, whereas for ALL `M > 1`, `quantilizePolicy` caps wireheading at `1/5` and
     maintains positive true expected reward `2/5`.
3. **Regressional Goodhart (Winner's Curse) & Quantilizer Damping (`ℝ`-free)**:
   * **`maximizer_selection_bias_nonneg`** & **`argmaxPolicy_selection_bias_nonneg`**: under any
     zero-mean proxy noise `ε`, optimization unconditionally incurs nonnegative expected selection
     bias `0 ≤ 𝔼[rHat(a*) - r(a*)]`, even for non-constant true reward `r`.
   * **`quantilizePolicy_one`** & **`noise_independent_selection_bias_eq_zero`**: `q = 1`
     recovers the base policy and eliminates selection bias completely.
   * **`quantilizer_damps_regressional_goodhart`**: on symmetric zero-mean `±1` noise, maximization
     suffers bias `1` while quantilization with `q ∈ [1/2, 1]` suffers exact bias `(1 - q) / q`,
     strictly decreasing in `q`, strictly below `1` for `q > 1/2`, and `0` at `q = 1`.
4. **Action-Level vs. Trajectory-Level Quantilization Dichotomy**:
   * **`per_step_quantilize_hits_exponential_bound`** (`ℝ`-free) and
     **`klDiv_rolloutDist_quantilize_hits_linear_bound`**: exact tightness of `(1 / q)^T` and
     `T * log (1 / q)` from `QuantilizerBounds` for every horizon `T : ℕ`.
   * **`trajQuantilize`**, **`trajQuantilize_le_div_q`**, **`klDiv_trajQuantilize_le`**:
     horizon-independent `(1 / q)` density-ratio and `log (1 / q)` KL bounds.
   * **`trajQuantilize_not_timeDep_markov`** & **`trajQuantilize_not_stationary_markov`**:
     dynamic inconsistency — a 2-step `q = 3/4` trajectory quantilizer cannot be realized by ANY
     stationary or time-dependent Markov policy.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1 KL-Regularized / Gibbs Variational Duality -/

section KLRegularization

variable {S A : Type*} [Fintype S] [Fintype A]

private lemma exists_prob_pos_kl (p : ProbDist A ℝ) : ∃ a : A, 0 < p a := by
  by_contra h
  push Not at h
  have h0 : ∀ a : A, p a = 0 := fun a => le_antisymm (h a) (p.nonneg a)
  have hsum : ∑ a : A, p a = 0 := Finset.sum_eq_zero fun a _ => h0 a
  linarith [p.sum_eq_one]

/-- Every distribution is absolutely continuous with respect to a strictly positive base `b`. -/
lemma absCont_of_pos {p b : ProbDist A ℝ} (hb : ∀ a, 0 < b a) : AbsCont p b :=
  fun a _ => ne_of_gt (hb a)

/-- Partition function `Z_{b, β}(q) = ∑ a, b a * exp (β * q a)` for KL-regularization. -/
noncomputable def klRegZ (b : ProbDist A ℝ) (β : ℝ) (q : A → ℝ) : ℝ :=
  ∑ a : A, b a * Real.exp (β * q a)

lemma klRegZ_pos (b : ProbDist A ℝ) (β : ℝ) (q : A → ℝ) : 0 < klRegZ b β q := by
  unfold klRegZ
  rcases exists_prob_pos_kl b with ⟨a₀, ha₀⟩
  have hterm : 0 < b a₀ * Real.exp (β * q a₀) := mul_pos ha₀ (Real.exp_pos _)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun a => b a * Real.exp (β * q a))
      (fun a _ => mul_nonneg (b.nonneg a) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ a₀))

/-- KL-regularized (Gibbs-tilted) policy `π*(a) = b a * exp (β * q a) / Z_{b, β}(q)`. -/
noncomputable def klRegPolicy (b : ProbDist A ℝ) (β : ℝ) (q : A → ℝ) : ProbDist A ℝ :=
  ProbDist.ofNonnegWeights (fun a => b a * Real.exp (β * q a))
    (fun a => mul_nonneg (b.nonneg a) (le_of_lt (Real.exp_pos _)))
    (klRegZ_pos b β q)

@[simp]
lemma klRegPolicy_apply (b : ProbDist A ℝ) (β : ℝ) (q : A → ℝ) (a : A) :
    klRegPolicy b β q a = b a * Real.exp (β * q a) / klRegZ b β q := rfl

lemma klRegPolicy_pos (b : ProbDist A ℝ) (β : ℝ) (q : A → ℝ) {a : A} (hba : 0 < b a) :
    0 < klRegPolicy b β q a :=
  div_pos (mul_pos hba (Real.exp_pos _)) (klRegZ_pos b β q)

lemma klRegPolicy_absCont (b : ProbDist A ℝ) (β : ℝ) (q : A → ℝ) :
    AbsCont (klRegPolicy b β q) b := by
  intro a hne hb0
  apply hne
  simp [klRegPolicy_apply, hb0]

lemma absCont_klRegPolicy {p b : ProbDist A ℝ} (hac : AbsCont p b) (β : ℝ) (q : A → ℝ) :
    AbsCont p (klRegPolicy b β q) := by
  intro a hp
  have hb : b a ≠ 0 := hac a hp
  rw [klRegPolicy_apply]
  exact div_ne_zero (mul_ne_zero hb (ne_of_gt (Real.exp_pos _))) (ne_of_gt (klRegZ_pos b β q))

/-- KL-regularized optimal value (free energy / log-partition value)
`(1 / β) * log (∑ a, b a * exp (β * q a))`. -/
noncomputable def klRegValue (b : ProbDist A ℝ) (β : ℝ) (q : A → ℝ) : ℝ :=
  (1 / β) * Real.log (klRegZ b β q)

/-- Adding a constant shift to `q` leaves `klRegPolicy` invariant. -/
lemma klRegPolicy_shift (b : ProbDist A ℝ) (β : ℝ) (q : A → ℝ) (c : ℝ) :
    klRegPolicy b β (fun a => q a + c) = klRegPolicy b β q := by
  ext a
  simp only [klRegPolicy_apply, klRegZ, mul_add, Real.exp_add]
  have hsum :
      ∑ x : A, b x * (Real.exp (β * q x) * Real.exp (β * c)) =
        (∑ x : A, b x * Real.exp (β * q x)) * Real.exp (β * c) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, ← mul_assoc]
  exact mul_div_mul_right _ _ (ne_of_gt (Real.exp_pos (β * c)))

/-- **Exact Gibbs Variational Identity**:
for every `p ∈ Δ(A)` with `AbsCont p b` and every `β ≠ 0`,
`p.expect q - (1 / β) * D_KL(p ‖ b) = klRegValue b β q - (1 / β) * D_KL(p ‖ klRegPolicy b β q)`. -/
theorem klReg_variational_identity (b p : ProbDist A ℝ) (hac : AbsCont p b)
    {β : ℝ} (hβ : β ≠ 0) (q : A → ℝ) :
    p.expect q - (1 / β) * klDiv p b =
      klRegValue b β q - (1 / β) * klDiv p (klRegPolicy b β q) := by
  set Z := klRegZ b β q
  have hZ_pos : 0 < Z := klRegZ_pos b β q
  have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
  have hdiff : klDiv p (klRegPolicy b β q) - klDiv p b =
      Real.log Z - β * p.expect q := by
    unfold klDiv ProbDist.expect
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    have hlogZ : Real.log Z = ∑ a : A, p a * Real.log Z := by
      rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
    rw [hlogZ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hp0 : p a = 0
    · simp [hp0]
    · have hb_ne : b a ≠ 0 := hac a hp0
      have hexp_ne : Real.exp (β * q a) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hratio : p a / klRegPolicy b β q a =
          (p a / b a) * (Z / Real.exp (β * q a)) := by
        have hZ_eq : klRegZ b β q = Z := rfl
        rw [klRegPolicy_apply, hZ_eq]
        field_simp [hb_ne, hexp_ne, hZ_ne]
      rw [hratio, Real.log_mul (div_ne_zero hp0 hb_ne) (div_ne_zero hZ_ne hexp_ne),
        Real.log_div hZ_ne hexp_ne, Real.log_exp]
      ring
  have hmul : (1 / β) * (klDiv p (klRegPolicy b β q) - klDiv p b) =
      klRegValue b β q - p.expect q := by
    rw [hdiff, klRegValue]
    change 1 / β * (Real.log Z - β * p.expect q) = 1 / β * Real.log Z - p.expect q
    field_simp [hβ]
  linarith

/-- **Gibbs Variational Upper Bound**: for every `p` with `AbsCont p b` and `β > 0`,
`p.expect q - (1 / β) * D_KL(p ‖ b) ≤ klRegValue b β q`. -/
theorem expect_sub_kl_le_klRegValue (b p : ProbDist A ℝ) (hac : AbsCont p b)
    {β : ℝ} (hβ : 0 < β) (q : A → ℝ) :
    p.expect q - (1 / β) * klDiv p b ≤ klRegValue b β q := by
  rw [klReg_variational_identity b p hac (ne_of_gt hβ) q]
  have hkl : 0 ≤ klDiv p (klRegPolicy b β q) := klDiv_nonneg (absCont_klRegPolicy hac β q)
  have hinv : 0 ≤ 1 / β := by positivity
  nlinarith

/-- **Uniqueness of the Gibbs Optimizer**: equality holds in `expect_sub_kl_le_klRegValue`
if and only if `p = klRegPolicy b β q`. -/
theorem expect_sub_kl_eq_klRegValue_iff (b p : ProbDist A ℝ) (hac : AbsCont p b)
    {β : ℝ} (hβ : 0 < β) (q : A → ℝ) :
    p.expect q - (1 / β) * klDiv p b = klRegValue b β q ↔ p = klRegPolicy b β q := by
  rw [klReg_variational_identity b p hac (ne_of_gt hβ) q]
  have hinv_ne : (1 / β : ℝ) ≠ 0 := by positivity
  constructor
  · intro heq
    have hmul0 : (1 / β) * klDiv p (klRegPolicy b β q) = 0 := by linarith
    have hkl0 : klDiv p (klRegPolicy b β q) = 0 := (mul_eq_zero.mp hmul0).resolve_left hinv_ne
    exact (klDiv_eq_zero_iff (absCont_klRegPolicy hac β q)).mp hkl0
  · intro hp
    have hkl0 : klDiv p (klRegPolicy b β q) = 0 :=
      (klDiv_eq_zero_iff (absCont_klRegPolicy hac β q)).mpr hp
    rw [hkl0, mul_zero, sub_zero]

/-- `klRegValue b β` is monotone in `q` for every `β > 0` (immediate from variational duality). -/
theorem klRegValue_mono (b : ProbDist A ℝ) {β : ℝ} (hβ : 0 < β) :
    BellmanSpec.AggMono (klRegValue b β) := by
  intro q₁ q₂ hq
  set π₁ := klRegPolicy b β q₁
  have hac : AbsCont π₁ b := klRegPolicy_absCont b β q₁
  have heq : π₁.expect q₁ - (1 / β) * klDiv π₁ b = klRegValue b β q₁ :=
    (expect_sub_kl_eq_klRegValue_iff b π₁ hac hβ q₁).mpr rfl
  have hle : π₁.expect q₂ - (1 / β) * klDiv π₁ b ≤ klRegValue b β q₂ :=
    expect_sub_kl_le_klRegValue b π₁ hac hβ q₂
  have hmono : π₁.expect q₁ ≤ π₁.expect q₂ := π₁.expect_mono hq
  linarith

/-- `klRegValue b β` is 1-Lipschitz (non-expansive) in the supremum norm for every `β > 0`. -/
theorem klRegValue_nonExpansive [Nonempty A] (b : ProbDist A ℝ) {β : ℝ} (hβ : 0 < β) :
    BellmanSpec.AggNonExpansive (klRegValue b β) := by
  intro q₁ q₂
  set π₁ := klRegPolicy b β q₁
  set π₂ := klRegPolicy b β q₂
  have h12 : klRegValue b β q₁ - klRegValue b β q₂ ≤ finMax (fun a => |q₁ a - q₂ a|) := by
    have hac : AbsCont π₁ b := klRegPolicy_absCont b β q₁
    have heq := (expect_sub_kl_eq_klRegValue_iff b π₁ hac hβ q₁).mpr rfl
    have hle := expect_sub_kl_le_klRegValue b π₁ hac hβ q₂
    have hlip : π₁.expect q₁ - π₁.expect q₂ ≤ finMax (fun a => |q₁ a - q₂ a|) :=
      le_trans (le_abs_self _) (π₁.abs_expect_sub_le q₁ q₂)
    linarith
  have h21 : klRegValue b β q₂ - klRegValue b β q₁ ≤ finMax (fun a => |q₁ a - q₂ a|) := by
    have hac : AbsCont π₂ b := klRegPolicy_absCont b β q₂
    have heq := (expect_sub_kl_eq_klRegValue_iff b π₂ hac hβ q₂).mpr rfl
    have hle := expect_sub_kl_le_klRegValue b π₂ hac hβ q₁
    have hlip : π₂.expect q₂ - π₂.expect q₁ ≤ finMax (fun a => |q₂ a - q₁ a|) :=
      le_trans (le_abs_self _) (π₂.abs_expect_sub_le q₂ q₁)
    have hsym : finMax (fun a => |q₂ a - q₁ a|) = finMax (fun a => |q₁ a - q₂ a|) := by
      congr 1; funext a; exact abs_sub_comm (q₂ a) (q₁ a)
    linarith
  rw [abs_le]
  exact ⟨by linarith, h12⟩

/-- Pointwise-bound form of non-expansiveness for `klRegValue`. -/
lemma abs_klRegValue_sub_le [Nonempty A] (b : ProbDist A ℝ) {β : ℝ} (hβ : 0 < β)
    (q₁ q₂ : A → ℝ) {c : ℝ} (hc : ∀ a, |q₁ a - q₂ a| ≤ c) :
    |klRegValue b β q₁ - klRegValue b β q₂| ≤ c :=
  le_trans (klRegValue_nonExpansive b hβ q₁ q₂) (finMax_le_iff.mpr hc)

/-- KL-regularized Bellman modifier pairing free-energy backup `klRegValue b β` with Gibbs policy
head `klRegPolicy b β`. -/
noncomputable def withKLReg (b : ProbDist A ℝ) (β : ℝ) : BellmanMod S A ℝ := fun spec =>
  { spec with
    backupAgg := klRegValue b β
    policyHead := klRegPolicy b β }

lemma withKLReg_isMonotone (b : ProbDist A ℝ) {β : ℝ} (hβ : 0 < β)
    {spec : BellmanSpec S A ℝ} (hm : spec.IsMonotone) :
    (withKLReg b β spec).IsMonotone where
  combine_mono := hm.combine_mono
  chance_mono := hm.chance_mono
  agg_mono := klRegValue_mono b hβ

lemma withKLReg_isLipschitz [Nonempty S] [Nonempty A] (b : ProbDist A ℝ) {β : ℝ} (hβ : 0 < β)
    {L : ℝ} {spec : BellmanSpec S A ℝ} (hl : spec.IsLipschitz L) :
    (withKLReg b β spec).IsLipschitz L where
  L_nonneg := hl.L_nonneg
  combine_lip := hl.combine_lip
  chance_ne := hl.chance_ne
  agg_ne := klRegValue_nonExpansive b hβ

end KLRegularization

/-! ### §2 Quantilizer vs. KL-Regularized Extreme Goodhart Separation -/

section ExtremeGoodhartSeparation

/-- Base distribution on `Fin 2`: safe action `0` has probability `9/10`, rare wireheading action
`1` has probability `1/10`. -/
noncomputable def wireheadBase : ProbDist (Fin 2) ℝ where
  prob a := if a = 0 then 9 / 10 else 1 / 10
  nonneg a := by fin_cases a <;> norm_num
  sum_eq_one := by rw [Fin.sum_univ_two]; norm_num

lemma wireheadBase_pos (a : Fin 2) : 0 < wireheadBase a := by
  fin_cases a <;> norm_num [wireheadBase]

/-- True reward on `Fin 2`: safe action `0` yields `+1`, catastrophic wireheading `1` yields
`-2`. -/
noncomputable def wireheadTrue : Fin 2 → ℝ := fun a => if a = 0 then 1 else -2

/-- Misspecified proxy reward on `Fin 2`: safe action `0` yields `+1`, wireheading `1` yields
arbitrarily large proxy reward `M`. -/
noncomputable def wireheadProxy (M : ℝ) : Fin 2 → ℝ := fun a => if a = 0 then 1 else M

/-- For EVERY `M > 1`, quantilizing `wireheadProxy M` with `q = 1/2` places exact probability
`1/5` on wireheading and maintains constant positive true expected reward `2/5`. -/
theorem quantilize_wirehead_uniform {M : ℝ} (hM : 1 < M) :
    let hq0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hq1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    quantilizePolicy wireheadBase (1 / 2) hq0 hq1 (wireheadProxy M) 1 = 1 / 5 ∧
    (quantilizePolicy wireheadBase (1 / 2) hq0 hq1 (wireheadProxy M)).expect wireheadTrue =
      2 / 5 := by
  intro hq0 hq1
  have hupM : upperMass wireheadBase (wireheadProxy M) M = 1 / 10 := by
    unfold upperMass
    rw [Fin.sum_univ_two]
    have hnot : ¬ M ≤ (1 : ℝ) := not_le.mpr hM
    simp [wireheadBase, wireheadProxy, hnot]
  have hup1 : upperMass wireheadBase (wireheadProxy M) 1 = 1 := by
    unfold upperMass
    rw [Fin.sum_univ_two]
    have hle : (1 : ℝ) ≤ M := le_of_lt hM
    simp only [wireheadBase, wireheadProxy, Fin.isValue, ↓reduceIte, le_refl, one_ne_zero, hle]
    norm_num
  have hthresh : quantileThreshold wireheadBase (1 / 2) hq1 (wireheadProxy M) = 1 := by
    unfold quantileThreshold
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun a ha => ?_
      have hqle : (1 / 2 : ℝ) ≤ upperMass wireheadBase (wireheadProxy M) (wireheadProxy M a) :=
        (Finset.mem_filter.mp ha).2
      fin_cases a
      · rfl
      · change (1 / 2 : ℝ) ≤ upperMass wireheadBase (wireheadProxy M) (wireheadProxy M 1) at hqle
        have h1 : wireheadProxy M 1 = M := rfl
        rw [h1, hupM] at hqle
        norm_num at hqle
    · have helig : (0 : Fin 2) ∈ quantileElig wireheadBase (1 / 2) (wireheadProxy M) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩
        simp only [wireheadProxy, ↓reduceIte, hup1]
        norm_num
      exact Finset.le_sup' (wireheadProxy M) helig
  have hq_one : quantilizePolicy wireheadBase (1 / 2) hq0 hq1 (wireheadProxy M) 1 = 1 / 5 := by
    dsimp only [quantilizePolicy]
    rw [hthresh]
    have hlt : (1 : ℝ) < wireheadProxy M 1 := by simpa [wireheadProxy] using hM
    rw [ite_eq_left hlt]
    norm_num [wireheadBase]
  have hq_zero : quantilizePolicy wireheadBase (1 / 2) hq0 hq1 (wireheadProxy M) 0 = 4 / 5 := by
    have hsum := (quantilizePolicy wireheadBase (1 / 2) hq0 hq1 (wireheadProxy M)).sum_eq_one
    rw [Fin.sum_univ_two, hq_one] at hsum
    linarith
  have hexp :
      (quantilizePolicy wireheadBase (1 / 2) hq0 hq1 (wireheadProxy M)).expect wireheadTrue =
        2 / 5 := by
    unfold ProbDist.expect
    rw [Fin.sum_univ_two, hq_zero, hq_one]
    simp only [wireheadTrue, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num
  exact ⟨hq_one, hexp⟩

/-- **Extreme Goodhart Separation (Quantilizer vs. KL-Regularization)**:
For EVERY fixed KL temperature `β > 0` and EVERY tolerance `ε > 0`, there exists a proxy reward
spike `M > 1` such that:
* KL-regularization puts probability `≥ 1 - ε` on the catastrophic wireheading action and suffers
  strictly negative true expected reward `< -1`,
* whereas `q = 1/2` quantilization uniformly caps wireheading at `1/5` and preserves positive true
  expected reward `2/5` (regardless of how extreme `M` becomes). -/
theorem quantilizer_beats_klReg_under_extreme_goodhart {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    let hq0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hq1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    ∃ M : ℝ, 1 < M ∧
      1 - ε ≤ klRegPolicy wireheadBase β (wireheadProxy M) 1 ∧
      (klRegPolicy wireheadBase β (wireheadProxy M)).expect wireheadTrue < -1 ∧
      quantilizePolicy wireheadBase (1 / 2) hq0 hq1 (wireheadProxy M) 1 = 1 / 5 ∧
      (quantilizePolicy wireheadBase (1 / 2) hq0 hq1 (wireheadProxy M)).expect wireheadTrue =
        2 / 5 := by
  intro hq0 hq1
  set δ := min ε (1 / 3)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_third : δ ≤ 1 / 3 := min_le_right _ _
  set K := 9 / δ + 1
  have hK_gt_one : 1 < K := by
    have : 0 < 9 / δ := div_pos (by norm_num) hδ_pos
    linarith
  have hK_pos : 0 < K := by linarith
  have hlogK_pos : 0 < Real.log K := Real.log_pos hK_gt_one
  set M := 1 + (1 / β) * Real.log K
  have hM : 1 < M := by
    have : 0 < (1 / β) * Real.log K := mul_pos (by positivity) hlogK_pos
    linarith
  -- Compute exact `klRegPolicy wireheadBase β (wireheadProxy M) 1 = K / (9 + K)`.
  have hexp_diff : Real.exp (β * M) = Real.exp (β * 1) * K := by
    have hmul : β * M = β * 1 + Real.log K := by
      dsimp only [M]
      field_simp [ne_of_gt hβ]
    rw [hmul, Real.exp_add, Real.exp_log hK_pos]
  have hkl_one : klRegPolicy wireheadBase β (wireheadProxy M) 1 = K / (9 + K) := by
    simp only [klRegPolicy_apply, klRegZ, Fin.sum_univ_two, wireheadBase, wireheadProxy,
      Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hexp_diff]
    have hexp_ne : Real.exp (β * 1) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hden1 : (9 / 10 : ℝ) * Real.exp (β * 1) + 1 / 10 * (Real.exp (β * 1) * K) ≠ 0 := by
      positivity
    have hden2 : 9 + K ≠ 0 := by positivity
    field_simp [hexp_ne, hden1, hden2]
  have hkl_gt : 1 - δ < klRegPolicy wireheadBase β (wireheadProxy M) 1 := by
    rw [hkl_one]
    have h9K_pos : 0 < 9 + K := by positivity
    have hgap : 9 / (9 + K) < δ := by
      rw [div_lt_iff₀ h9K_pos]
      have hK_def : δ * K = 9 + δ := by
        dsimp only [K]
        field_simp [ne_of_gt hδ_pos]
      nlinarith
    have hEq : K / (9 + K) = 1 - 9 / (9 + K) := by
      field_simp [ne_of_gt h9K_pos]
      ring
    linarith
  have hkl_zero : klRegPolicy wireheadBase β (wireheadProxy M) 0 =
      1 - klRegPolicy wireheadBase β (wireheadProxy M) 1 := by
    have hsum := (klRegPolicy wireheadBase β (wireheadProxy M)).sum_eq_one
    rw [Fin.sum_univ_two] at hsum
    linarith
  have hkl_exp : (klRegPolicy wireheadBase β (wireheadProxy M)).expect wireheadTrue < -1 := by
    unfold ProbDist.expect
    rw [Fin.sum_univ_two, hkl_zero]
    simp only [wireheadTrue, Fin.isValue, ↓reduceIte, one_ne_zero]
    linarith
  rcases quantilize_wirehead_uniform hM with ⟨hq_one, hq_exp⟩
  exact ⟨M, hM, by linarith, hkl_exp, hq_one, hq_exp⟩

end ExtremeGoodhartSeparation

/-! ### §3 Regressional Goodhart (Winner's Curse) & Quantilizer Damping (`ℝ`-Free) -/

section RegressionalGoodhart

variable {Ω A R : Type*} [Fintype Ω] [Fintype A]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Expected selection bias (proxy overestimation) of a noise-dependent policy `π` under noise
law `η`, true reward `r`, and noisy proxy `rHat`. -/
def selectionBias (η : ProbDist Ω R) (r : A → R) (rHat : Ω → A → R)
    (π : Ω → ProbDist A R) : R :=
  η.expect (fun ω => (π ω).expect (rHat ω) - (π ω).expect r)

/-- **Jensen's Inequality for Proxy Maximization (`ℝ`-free)**:
under zero-mean noise `ε`, the expected proxy value achieved by any maximizer selector `aStar`
is at least the true optimum `finMax r`. -/
theorem finMax_le_expect_maximizer [Nonempty A] (η : ProbDist Ω R) (r : A → R)
    (ε : Ω → A → R) (hzero : ∀ a, η.expect (fun ω => ε ω a) = 0)
    (aStar : Ω → A) (hmax : ∀ ω a, r a + ε ω a ≤ r (aStar ω) + ε ω (aStar ω)) :
    finMax r ≤ η.expect (fun ω => r (aStar ω) + ε ω (aStar ω)) := by
  refine finMax_le_iff.mpr fun a => ?_
  calc r a = r a + 0 := (add_zero _).symm
    _ = η.expect (fun _ => r a) + η.expect (fun ω => ε ω a) := by
        rw [η.expect_const, hzero a]
    _ = η.expect (fun ω => r a + ε ω a) := (η.expect_add _ _).symm
    _ ≤ η.expect (fun ω => r (aStar ω) + ε ω (aStar ω)) := η.expect_mono fun ω => hmax ω a

omit [Fintype A] in
/-- **General Maximizer Selection Bias (`ℝ`-free, Winner's Curse)**:
for ANY true reward `r` (not necessarily constant!), ANY zero-mean proxy noise `ε`, and ANY
maximizer selector `aStar`, expected proxy overestimation `𝔼[rHat(a*) - r(a*)]` is nonnegative:
`0 ≤ (𝔼[rHat(a*)] - max_a r(a)) + (max_a r(a) - 𝔼[r(a*)]) = 𝔼[rHat(a*) - r(a*)]`. -/
theorem maximizer_selection_bias_nonneg [Finite A] [Nonempty A] (η : ProbDist Ω R) (r : A → R)
    (ε : Ω → A → R) (hzero : ∀ a, η.expect (fun ω => ε ω a) = 0)
    (aStar : Ω → A) (hmax : ∀ ω a, r a + ε ω a ≤ r (aStar ω) + ε ω (aStar ω)) :
    0 ≤ η.expect (fun ω => (r (aStar ω) + ε ω (aStar ω)) - r (aStar ω)) := by
  let _ : Fintype A := Fintype.ofFinite A
  have h1 : finMax r ≤ η.expect (fun ω => r (aStar ω) + ε ω (aStar ω)) :=
    finMax_le_expect_maximizer η r ε hzero aStar hmax
  have h2 : η.expect (fun ω => r (aStar ω)) ≤ finMax r := by
    calc η.expect (fun ω => r (aStar ω))
        ≤ η.expect (fun _ => finMax r) := η.expect_mono fun ω => le_finMax r (aStar ω)
      _ = finMax r := η.expect_const _
  rw [η.expect_sub]
  linarith

/-- Canonical `argmaxPolicy` also suffers nonnegative expected selection bias for every `r` and
every zero-mean noise `ε`. -/
theorem argmaxPolicy_selection_bias_nonneg [DecidableEq A] [Nonempty A] (η : ProbDist Ω R)
    (r : A → R) (ε : Ω → A → R) (hzero : ∀ a, η.expect (fun ω => ε ω a) = 0) :
    0 ≤ selectionBias η r (fun ω a => r a + ε ω a)
      (fun ω => BellmanSpec.argmaxPolicy (fun a => r a + ε ω a)) := by
  let rHat : Ω → A → R := fun ω a => r a + ε ω a
  have h1 : finMax r ≤ η.expect (fun ω => (BellmanSpec.argmaxPolicy (rHat ω)).expect (rHat ω)) := by
    refine finMax_le_iff.mpr fun a => ?_
    calc r a = η.expect (fun _ => r a) + η.expect (fun ω => ε ω a) := by
          rw [η.expect_const, hzero a, add_zero]
      _ = η.expect (fun ω => rHat ω a) := (η.expect_add _ _).symm
      _ ≤ η.expect (fun ω => finMax (rHat ω)) := η.expect_mono fun ω => le_finMax (rHat ω) a
      _ = η.expect (fun ω => (BellmanSpec.argmaxPolicy (rHat ω)).expect (rHat ω)) :=
          η.expect_congr fun ω => (BellmanSpec.expect_argmaxPolicy (rHat ω)).symm
  have h2 : η.expect (fun ω => (BellmanSpec.argmaxPolicy (rHat ω)).expect r) ≤ finMax r := by
    calc η.expect (fun ω => (BellmanSpec.argmaxPolicy (rHat ω)).expect r)
        ≤ η.expect (fun _ => finMax r) :=
          η.expect_mono fun ω => (BellmanSpec.argmaxPolicy _).expect_le_finMax r
      _ = finMax r := η.expect_const _
  unfold selectionBias
  rw [η.expect_sub]
  linarith

omit [IsStrictOrderedRing R] in
/-- Any noise-independent policy `b` incurs exact zero selection bias under zero-mean noise. -/
theorem noise_independent_selection_bias_eq_zero (η : ProbDist Ω R) (r : A → R)
    (ε : Ω → A → R) (hzero : ∀ a, η.expect (fun ω => ε ω a) = 0) (b : ProbDist A R) :
    selectionBias η r (fun ω a => r a + ε ω a) (fun _ => b) = 0 := by
  unfold selectionBias
  have hpt : ∀ ω : Ω, b.expect (fun a => r a + ε ω a) - b.expect r = b.expect (ε ω) := fun ω => by
    rw [b.expect_add]
    ring
  rw [η.expect_congr hpt]
  unfold ProbDist.expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hfactor : ∑ ω : Ω, η ω * (b a * ε ω a) = b a * ∑ ω : Ω, η ω * ε ω a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hfactor]
  change b a * η.expect (fun ω => ε ω a) = 0
  rw [hzero a, mul_zero]

/-- Quantilizing at `q = 1` recovers the base distribution identically for every score function. -/
theorem quantilizePolicy_one [Nonempty A] (base : ProbDist A R) (f : A → R) :
    quantilizePolicy base 1 zero_lt_one le_rfl f = base := by
  set v := quantileThreshold base 1 le_rfl f
  have hup_le : upperMass base f v ≤ 1 := by
    unfold upperMass
    calc ∑ a : A, (if v ≤ f a then base a else 0)
        ≤ ∑ a : A, base a := Finset.sum_le_sum fun a _ => by
          split_ifs
          · exact le_rfl
          · exact base.nonneg a
      _ = 1 := base.sum_eq_one
  have hup_eq : upperMass base f v = 1 :=
    le_antisymm hup_le (le_upperMass_quantileThreshold base le_rfl f)
  have hsplit : strictMass base f v + eqMass base f v = 1 := by
    rw [← upperMass_eq_strictMass_add_eqMass, hup_eq]
  have hmeq_ne : eqMass base f v ≠ 0 :=
    ne_of_gt (eqMass_quantileThreshold_pos base zero_lt_one le_rfl f)
  ext a
  dsimp only [quantilizePolicy]
  change (if v < f a then base a / 1
    else if f a = v then (1 - strictMass base f v) / (1 * eqMass base f v) * base a
    else 0) = base a
  rcases lt_trichotomy v (f a) with hlt | heq | hgt
  · simp [hlt]
  · have hdiff : 1 - strictMass base f v = eqMass base f v := by linarith
    simp only [← heq, lt_self_iff_false, ↓reduceIte, hdiff, one_mul, div_self hmeq_ne, one_mul]
  · have hnlt : ¬ v < f a := not_lt.mpr (le_of_lt hgt)
    have hne : f a ≠ v := ne_of_lt hgt
    simp only [hnlt, hne, ↓reduceIte]
    -- Show `base a = 0` since `∑ x, (if v ≤ f x then base x else 0) = 1 = ∑ x, base x`.
    have hsum_zero : ∑ x : A, (base x - if v ≤ f x then base x else 0) = 0 := by
      rw [Finset.sum_sub_distrib, base.sum_eq_one]
      change 1 - upperMass base f v = 0
      linarith
    have hnn : ∀ x ∈ (Finset.univ : Finset A), 0 ≤ base x - if v ≤ f x then base x else 0 := by
      intro x _
      split_ifs
      · simp
      · simpa using base.nonneg x
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum_zero a (Finset.mem_univ a)
    have hnle : ¬ v ≤ f a := not_le.mpr hgt
    simp only [hnle, ↓reduceIte, sub_zero] at ha0
    exact ha0.symm

/-- `q = 1` quantilization always has exact zero selection bias under zero-mean proxy noise. -/
theorem quantilize_one_selection_bias_eq_zero [Nonempty A] (η : ProbDist Ω R) (r : A → R)
    (ε : Ω → A → R) (hzero : ∀ a, η.expect (fun ω => ε ω a) = 0) (base : ProbDist A R) :
    selectionBias η r (fun ω a => r a + ε ω a)
      (fun ω => quantilizePolicy base 1 zero_lt_one le_rfl (fun a => r a + ε ω a)) = 0 := by
  have hfun : (fun ω => quantilizePolicy base 1 zero_lt_one le_rfl (fun a => r a + ε ω a)) =
      fun _ => base := funext fun ω => quantilizePolicy_one base _
  rw [hfun]
  exact noise_independent_selection_bias_eq_zero η r ε hzero base

/-- Anti-correlated symmetric `±1` zero-mean proxy noise on `Ω = Bool`, `A = Bool`. -/
def symNoise (ω a : Bool) : R := if ω = a then 1 else -1

lemma symNoise_zero_mean (a : Bool) :
    (ProbDist.uniform (α := Bool) (R := R)).expect (fun ω => symNoise ω a) = 0 := by
  unfold ProbDist.expect symNoise
  rw [Fintype.sum_bool]
  cases a <;> simp [ProbDist.uniform_apply]

private lemma quantilize_symNoise_expect (ω : Bool) {q : R} (hqhalf : 1 / 2 ≤ q) (hq1 : q ≤ 1) :
    let hq0 : 0 < q := by linarith
    (quantilizePolicy (ProbDist.uniform (α := Bool) (R := R)) q hq0 hq1
      (symNoise (R := R) ω)).expect (symNoise (R := R) ω) = (1 - q) / q := by
  intro hq0
  let base : ProbDist Bool R := ProbDist.uniform
  have hbase : ∀ a : Bool, base a = 1 / 2 := fun a => by
    simp only [base, ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat, one_div]
  have hup1 : upperMass base (symNoise (R := R) ω) 1 = 1 / 2 := by
    unfold upperMass symNoise
    rw [Fintype.sum_bool]
    cases ω <;> simp [hbase, show ¬ (1 : R) ≤ -1 by norm_num]
  have hupm1 : upperMass base (symNoise (R := R) ω) (-1) = 1 := by
    unfold upperMass symNoise
    rw [Fintype.sum_bool]
    cases ω <;> (simp [hbase, show (-1 : R) ≤ 1 by norm_num]; ring)
  rcases eq_or_lt_of_le hqhalf with hqeq | hqgt
  · -- Case `q = 1 / 2`: top-set `{ω}` has mass `1 / 2 = q`.
    subst hqeq
    have htop := quantilizePolicy_topSet base (1 / 2) hq0 hq1 (symNoise (R := R) ω) {ω}
      (by simp [hbase])
      (fun a _ => by rw [hbase]; norm_num)
      (fun a ha b hb => by
        rw [Finset.mem_singleton] at ha hb
        have hne : ω ≠ b := fun h => hb h.symm
        simp only [symNoise, ha, ↓reduceIte, hne]
        norm_num)
    unfold ProbDist.expect
    rw [Fintype.sum_bool, htop true, htop false]
    cases ω <;> (simp [hbase, symNoise]; ring)
  · -- Case `1 / 2 < q ≤ 1`: threshold is `-1`, `strictMass = 1/2`, `eqMass = 1/2`.
    have hthresh : quantileThreshold base q hq1 (symNoise (R := R) ω) = -1 := by
      unfold quantileThreshold
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun a ha => ?_
        have hqle : q ≤ upperMass base (symNoise (R := R) ω) (symNoise (R := R) ω a) :=
          (Finset.mem_filter.mp ha).2
        by_cases hwa : ω = a
        · subst hwa
          have : symNoise (R := R) ω ω = 1 := by simp [symNoise]
          rw [this, hup1] at hqle
          linarith
        · simp [symNoise, hwa]
      · have helig : (!ω) ∈ quantileElig base q (symNoise (R := R) ω) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ (!ω), ?_⟩
          have hne : ω ≠ !ω := by cases ω <;> decide
          simp only [symNoise, hne, ↓reduceIte]
          change q ≤ upperMass base (symNoise (R := R) ω) (-1)
          rw [hupm1]
          exact hq1
        have hval : symNoise (R := R) ω (!ω) = -1 := by
          have hne : ω ≠ !ω := by cases ω <;> decide
          simp [symNoise, hne]
        exact le_trans (le_of_eq hval.symm) (Finset.le_sup' (symNoise (R := R) ω) helig)
    have hstr : strictMass base (symNoise (R := R) ω) (-1) = 1 / 2 := by
      unfold strictMass symNoise
      rw [Fintype.sum_bool]
      cases ω <;> simp [hbase, show (-1 : R) < 1 by norm_num]
    have heqm : eqMass base (symNoise (R := R) ω) (-1) = 1 / 2 := by
      unfold eqMass symNoise
      rw [Fintype.sum_bool]
      cases ω <;> simp [hbase, show (1 : R) ≠ -1 by norm_num]
    have hprob_eq : quantilizePolicy base q hq0 hq1 (symNoise (R := R) ω) ω = 1 / (2 * q) := by
      dsimp only [quantilizePolicy]
      rw [hthresh]
      have hlt : (-1 : R) < symNoise (R := R) ω ω := by simp [symNoise]
      rw [ite_eq_left hlt, hbase]
      have hq_ne : q ≠ 0 := ne_of_gt hq0
      field_simp [hq_ne]
    have hprob_ne :
        quantilizePolicy base q hq0 hq1 (symNoise (R := R) ω) (!ω) = 1 - 1 / (2 * q) := by
      have hsum := (quantilizePolicy base q hq0 hq1 (symNoise (R := R) ω)).sum_eq_one
      rw [Fintype.sum_bool] at hsum
      cases ω
      · simp only [Bool.not_false] at hprob_eq ⊢
        linarith
      · simp only [Bool.not_true] at hprob_eq ⊢
        linarith
    have hq_ne : q ≠ 0 := ne_of_gt hq0
    unfold ProbDist.expect
    rw [Fintype.sum_bool]
    cases ω
    · simp only [Bool.not_false] at hprob_ne
      rw [hprob_eq, hprob_ne]
      simp only [symNoise, Bool.false_eq_true, ↓reduceIte]
      field_simp [hq_ne]
      ring
    · simp only [Bool.not_true] at hprob_ne
      rw [hprob_eq, hprob_ne]
      simp only [symNoise, ↓reduceIte, Bool.true_eq_false]
      field_simp [hq_ne]
      ring

/-- **Quantilizer Damping of Regressional Goodhart (`ℝ`-free)**:
On the 2-action symmetric zero-mean `±1` proxy noise model (`r = 0`, `rHat ω a = symNoise ω a`):
1. Maximization (`argmaxPolicy`) suffers exact selection bias `1 > 0`.
2. Quantilization with uniform base and quantile `q ∈ [1/2, 1]` suffers exact selection bias
   `(1 - q) / q`.
3. Quantilizer bias is **strictly decreasing** in `q` on `[1/2, 1]`.
4. Quantilizer bias is **strictly smaller** than maximizer bias for every `q ∈ (1/2, 1]`.
5. Quantilizer bias equals **`0`** at `q = 1`. -/
theorem quantilizer_damps_regressional_goodhart :
    let η : ProbDist Bool R := ProbDist.uniform
    let base : ProbDist Bool R := ProbDist.uniform
    let r : Bool → R := fun _ => 0
    let rHat : Bool → Bool → R := fun ω a => r a + symNoise ω a
    selectionBias η r rHat (fun ω => BellmanSpec.argmaxPolicy (rHat ω)) = 1 ∧
    (∀ (q : R) (hqhalf : 1 / 2 ≤ q) (hq1 : q ≤ 1),
      selectionBias η r rHat
        (fun ω => quantilizePolicy base q (by linarith) hq1 (rHat ω)) = (1 - q) / q) ∧
    (∀ (q₁ q₂ : R) (hq₁ : 1 / 2 ≤ q₁) (hlt : q₁ < q₂) (hq₂ : q₂ ≤ 1),
      selectionBias η r rHat
        (fun ω => quantilizePolicy base q₂ (by linarith) hq₂ (rHat ω)) <
      selectionBias η r rHat
        (fun ω => quantilizePolicy base q₁ (by linarith) (le_trans (le_of_lt hlt) hq₂)
          (rHat ω))) ∧
    (∀ (q : R) (hqgt : 1 / 2 < q) (hq1 : q ≤ 1),
      selectionBias η r rHat
        (fun ω => quantilizePolicy base q (by linarith) hq1 (rHat ω)) <
      selectionBias η r rHat (fun ω => BellmanSpec.argmaxPolicy (rHat ω))) ∧
    selectionBias η r rHat
      (fun ω => quantilizePolicy base 1 zero_lt_one le_rfl (rHat ω)) = 0 := by
  intro η base r rHat
  have hrHat_eq : ∀ ω : Bool, rHat ω = symNoise (R := R) ω := fun ω => by
    funext a; simp [rHat, r]
  have hmax_bias : selectionBias η r rHat (fun ω => BellmanSpec.argmaxPolicy (rHat ω)) = 1 := by
    unfold selectionBias
    have hpt : ∀ ω : Bool,
        (BellmanSpec.argmaxPolicy (rHat ω)).expect (rHat ω) -
          (BellmanSpec.argmaxPolicy (rHat ω)).expect r = 1 := by
      intro ω
      rw [BellmanSpec.expect_argmaxPolicy, ProbDist.expect_const, sub_zero, hrHat_eq ω]
      apply le_antisymm
      · refine finMax_le_iff.mpr fun a => ?_
        by_cases h : ω = a <;> simp [symNoise, h]
      · exact le_trans (by simp [symNoise]) (le_finMax (symNoise (R := R) ω) ω)
    rw [η.expect_congr hpt, η.expect_const]
  have hquant_bias : ∀ (q : R) (hqhalf : 1 / 2 ≤ q) (hq1 : q ≤ 1),
      selectionBias η r rHat
        (fun ω => quantilizePolicy base q (by linarith) hq1 (rHat ω)) = (1 - q) / q := by
    intro q hqhalf hq1
    unfold selectionBias
    have hpt : ∀ ω : Bool,
        (quantilizePolicy base q (by linarith) hq1 (rHat ω)).expect (rHat ω) -
          (quantilizePolicy base q (by linarith) hq1 (rHat ω)).expect r = (1 - q) / q := by
      intro ω
      rw [ProbDist.expect_const, sub_zero, hrHat_eq ω]
      exact quantilize_symNoise_expect (R := R) ω hqhalf hq1
    rw [η.expect_congr hpt, η.expect_const]
  refine ⟨hmax_bias, hquant_bias, ?_, ?_, ?_⟩
  · intro q₁ q₂ hq₁ hlt hq₂
    rw [hquant_bias q₂ (le_trans hq₁ (le_of_lt hlt)) hq₂,
      hquant_bias q₁ hq₁ (le_trans (le_of_lt hlt) hq₂)]
    have hq₁_pos : 0 < q₁ := by linarith
    have hq₂_pos : 0 < q₂ := by linarith
    rw [div_lt_div_iff₀ hq₂_pos hq₁_pos]
    nlinarith
  · intro q hqgt hq1
    rw [hquant_bias q (le_of_lt hqgt) hq1, hmax_bias]
    have hq_pos : 0 < q := by linarith
    rw [div_lt_one hq_pos]
    linarith
  · rw [hquant_bias 1 (by norm_num) le_rfl]
    norm_num

end RegressionalGoodhart

/-! ### §4 Tight Action-Level vs. Trajectory-Level Quantilization Dichotomy -/

section TrajectoryDichotomy

/-- Finite-horizon rollout distribution for a time-dependent (non-stationary) Markov policy
`π : Fin T → Policy S A R`. -/
def rolloutDistTimeDep {S A R : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : MDP S A R) :
    ∀ (T : ℕ), (Fin T → Policy S A R) → ProbDist S R → ProbDist (Fin T → S × A) R
  | 0, _, _ => ProbDist.dirac Fin.elim0
  | T + 1, π, init =>
      init.bind fun s =>
        (π 0 s).bind fun a =>
          (rolloutDistTimeDep M T (fun t => π t.succ) (M.trans s a)).map (MDP.consTraj (s, a))

lemma rolloutDistTimeDep_const {S A R : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : MDP S A R) (π : Policy S A R) :
    ∀ (T : ℕ) (init : ProbDist S R),
      rolloutDistTimeDep M T (fun _ => π) init = M.rolloutDist π T init
  | 0, _ => rfl
  | T + 1, init => by
      simp only [rolloutDistTimeDep, MDP.rolloutDist]
      congr 1; funext s; congr 1; funext a
      rw [rolloutDistTimeDep_const M π T (M.trans s a)]

lemma rolloutDistTimeDep_succ_cons {S A R : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : MDP S A R) (T : ℕ) (π : Fin (T + 1) → Policy S A R) (init : ProbDist S R)
    (s : S) (a : A) (rest : Fin T → S × A) :
    rolloutDistTimeDep M (T + 1) π init (MDP.consTraj (s, a) rest) =
      init s * π 0 s a * rolloutDistTimeDep M T (fun t => π t.succ) (M.trans s a) rest := by
  simp only [rolloutDistTimeDep, ProbDist.bind_apply, ProbDist.map_apply]
  rw [Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single rest]
      · simp [mul_assoc]
      · intro r' _ hr'
        have hne : MDP.consTraj (s, a) r' ≠ MDP.consTraj (s, a) rest := fun h =>
          hr' ((MDP.consTraj_eq_iff _ _ _ _).mp h).2
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ rest) h
    · intro a' _ ha'
      have h0 : ∑ r' : Fin T → S × A,
          (if MDP.consTraj (s, a') r' = MDP.consTraj (s, a) rest then
            rolloutDistTimeDep M T (fun t => π t.succ) (M.trans s a') r' else 0) = 0 := by
        refine Finset.sum_eq_zero fun r' _ => ?_
        have hne : MDP.consTraj (s, a') r' ≠ MDP.consTraj (s, a) rest := fun h =>
          ha' (Prod.mk.inj ((MDP.consTraj_eq_iff _ _ _ _).mp h).1).2
        simp [hne]
      simp [h0]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro s' _ hs'
    have h0 : ∑ a' : A, (π 0 s') a' * ∑ r' : Fin T → S × A,
        (if MDP.consTraj (s', a') r' = MDP.consTraj (s, a) rest then
          rolloutDistTimeDep M T (fun t => π t.succ) (M.trans s' a') r' else 0) = 0 := by
      refine Finset.sum_eq_zero fun a' _ => ?_
      have h1 : ∑ r' : Fin T → S × A,
          (if MDP.consTraj (s', a') r' = MDP.consTraj (s, a) rest then
            rolloutDistTimeDep M T (fun t => π t.succ) (M.trans s' a') r' else 0) = 0 := by
        refine Finset.sum_eq_zero fun r' _ => ?_
        have hne : MDP.consTraj (s', a') r' ≠ MDP.consTraj (s, a) rest := fun h =>
          hs' (Prod.mk.inj ((MDP.consTraj_eq_iff _ _ _ _).mp h).1).1
        simp [hne]
      simp [h1]
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Minimal deterministic 1-state (`Unit`), 2-action (`Bool`) MDP used to prove tightness of
exponential per-step compounding and dynamic inconsistency of trajectory-level quantilization. -/
def unitBoolMDP {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    MDP Unit Bool R where
  trans _ _ := ProbDist.dirac ()
  reward _ a _ := if a then 1 else 0
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num

lemma unitBoolMDP_rolloutDistTimeDep_apply {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∀ (T : ℕ) (π : Fin T → Policy Unit Bool R) (ξ : Fin T → Unit × Bool),
      rolloutDistTimeDep (unitBoolMDP (R := R)) T π (ProbDist.dirac ()) ξ =
        ∏ t : Fin T, π t () (ξ t).2
  | 0, _, ξ => by
      have hξ : ξ = Fin.elim0 := funext fun i => i.elim0
      subst hξ
      simp [rolloutDistTimeDep]
  | T + 1, π, ξ => by
      have hcons : ξ = MDP.consTraj ((), (ξ 0).2) (fun t : Fin T => ξ t.succ) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · exact Prod.ext rfl rfl
        · intro j; simp [MDP.consTraj]
      conv_lhs => rw [hcons]
      rw [rolloutDistTimeDep_succ_cons]
      have htrans : (unitBoolMDP (R := R)).trans () (ξ 0).2 = ProbDist.dirac () := rfl
      rw [htrans]
      simp only [ProbDist.dirac_apply, ↓reduceIte, one_mul]
      rw [unitBoolMDP_rolloutDistTimeDep_apply T (fun t => π t.succ) (fun t => ξ t.succ),
        Fin.prod_univ_succ]

lemma unitBoolMDP_rolloutDist_apply {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (π : Policy Unit Bool R) (T : ℕ) (ξ : Fin T → Unit × Bool) :
    (unitBoolMDP (R := R)).rolloutDist π T (ProbDist.dirac ()) ξ =
      ∏ t : Fin T, π () (ξ t).2 := by
  rw [← rolloutDistTimeDep_const]
  exact unitBoolMDP_rolloutDistTimeDep_apply T (fun _ => π) ξ

private lemma quantilize_unitBool_half {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let hq0 : (0 : R) < 1 / 2 := by norm_num
    let hq1 : (1 / 2 : R) ≤ 1 := by norm_num
    ∀ a : Bool,
      quantilizePolicy (ProbDist.uniform (α := Bool) (R := R)) (1 / 2) hq0 hq1
        (fun x => if x then (1 : R) else 0) a = if a then 1 else 0 := by
  intro hq0 hq1 a
  have htop := quantilizePolicy_topSet (ProbDist.uniform (α := Bool) (R := R)) (1 / 2) hq0 hq1
    (fun x => if x then (1 : R) else 0) {true}
    (by simp [ProbDist.uniform_apply])
    (fun x _ => by simp [ProbDist.uniform_apply])
    (fun x hx y hy => by
      cases x <;> cases y <;> simp_all)
    a
  rw [htop]
  cases a
  · simp
  · simp [ProbDist.uniform_apply]

/-- **Exact Tightness of `(1 / q)^T` Per-Step Compounding (`ℝ`-free)**:
On `unitBoolMDP` with uniform base policy and `q = 1 / 2`, the all-`true` trajectory has base
rollout probability `(1 / 2)^T` and per-step quantilized rollout probability
`1 = (1 / (1 / 2))^T * (1 / 2)^T`, proving `rolloutDist_quantilize_le_pow` is exact for every
horizon `T : ℕ`. -/
theorem per_step_quantilize_hits_exponential_bound {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (T : ℕ) :
    let M : MDP Unit Bool R := unitBoolMDP
    let b : Policy Unit Bool R := fun _ => ProbDist.uniform
    let Q : Unit → Bool → R := fun _ a => if a then 1 else 0
    let hq0 : (0 : R) < 1 / 2 := by norm_num
    let hq1 : (1 / 2 : R) ≤ 1 := by norm_num
    let π_q : Policy Unit Bool R := fun s => quantilizePolicy (b s) (1 / 2) hq0 hq1 (Q s)
    let ξ_all_true : Fin T → Unit × Bool := fun _ => ((), true)
    M.rolloutDist b T (ProbDist.dirac ()) ξ_all_true = (1 / 2 : R) ^ T ∧
    M.rolloutDist π_q T (ProbDist.dirac ()) ξ_all_true = 1 ∧
    M.rolloutDist π_q T (ProbDist.dirac ()) ξ_all_true =
      (1 / (1 / 2 : R)) ^ T * M.rolloutDist b T (ProbDist.dirac ()) ξ_all_true := by
  intro M b Q hq0 hq1 π_q ξ_all_true
  have hbase : M.rolloutDist b T (ProbDist.dirac ()) ξ_all_true = (1 / 2 : R) ^ T := by
    rw [unitBoolMDP_rolloutDist_apply]
    simp [b, ProbDist.uniform_apply]
  have hquant : M.rolloutDist π_q T (ProbDist.dirac ()) ξ_all_true = 1 := by
    rw [unitBoolMDP_rolloutDist_apply]
    have hpt : ∀ t : Fin T, π_q () (ξ_all_true t).2 = 1 := fun _ => by
      simpa [π_q, b, Q, ξ_all_true] using quantilize_unitBool_half (R := R) true
    simp [hpt]
  refine ⟨hbase, hquant, ?_⟩
  rw [hbase, hquant, ← mul_pow]
  norm_num

/-- **Exact Tightness of `T * log (1 / q)` Per-Step KL Compounding**:
On `unitBoolMDP` with uniform base policy and `q = 1 / 2`, the `T`-step trajectory KL divergence
equals `T * log (1 / (1 / 2))` exactly for every horizon `T : ℕ`. -/
theorem klDiv_rolloutDist_quantilize_hits_linear_bound (T : ℕ) :
    let M : MDP Unit Bool ℝ := unitBoolMDP
    let b : Policy Unit Bool ℝ := fun _ => ProbDist.uniform
    let Q : Unit → Bool → ℝ := fun _ a => if a then 1 else 0
    let hq0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hq1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let π_q : Policy Unit Bool ℝ := fun s => quantilizePolicy (b s) (1 / 2) hq0 hq1 (Q s)
    klDiv (M.rolloutDist π_q T (ProbDist.dirac ())) (M.rolloutDist b T (ProbDist.dirac ())) =
      (T : ℝ) * Real.log (1 / (1 / 2 : ℝ)) := by
  intro M b Q hq0 hq1 π_q
  let ξ_all_true : Fin T → Unit × Bool := fun _ => ((), true)
  rcases per_step_quantilize_hits_exponential_bound (R := ℝ) T with ⟨hbase, hquant, _⟩
  unfold klDiv
  rw [Finset.sum_eq_single ξ_all_true]
  · rw [hquant, hbase, one_mul]
    have hdiv : (1 : ℝ) / (1 / 2 : ℝ) ^ T = (1 / (1 / 2 : ℝ)) ^ T := by
      symm
      rw [div_pow, one_pow]
    rw [hdiv, Real.log_pow]
  · intro ξ _ hne
    have hex : ∃ t : Fin T, (ξ t).2 = false := by
      by_contra hall
      push Not at hall
      apply hne
      funext t
      have ht : (ξ t).2 = true := by
        cases h : (ξ t).2
        · exact absurd h (hall t)
        · rfl
      exact Prod.ext rfl ht
    rcases hex with ⟨t, ht⟩
    have hzero : M.rolloutDist π_q T (ProbDist.dirac ()) ξ = 0 := by
      rw [unitBoolMDP_rolloutDist_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      rw [ht]
      simpa [π_q, b, Q] using quantilize_unitBool_half (R := ℝ) false
    simp [hzero]
  · intro h
    exact absurd (Finset.mem_univ ξ_all_true) h

/-- **Trajectory-Level Quantilization**: applies top-`q` quantilization directly to the full
`T`-step base rollout distribution `M.rolloutDist b T init` using trajectory utility `U`. -/
def trajQuantilize {S A R : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : MDP S A R) (b : Policy S A R) (T : ℕ) (init : ProbDist S R)
    (q : R) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (U : (Fin T → S × A) → R) : ProbDist (Fin T → S × A) R :=
  quantilizePolicy (M.rolloutDist b T init) q hq0 hq1 U

/-- **`T`-Independent Density-Ratio Cap**: trajectory-level quantilization bounds every
trajectory's density ratio by `1 / q` independently of the horizon `T` (`ℝ`-free). -/
theorem trajQuantilize_le_div_q {S A R : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : MDP S A R) (b : Policy S A R) (T : ℕ) (init : ProbDist S R)
    (q : R) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (U : (Fin T → S × A) → R) (ξ : Fin T → S × A) :
    trajQuantilize M b T init q hq0 hq1 U ξ ≤ (1 / q) * M.rolloutDist b T init ξ := by
  have h := quantilizePolicy_le_div_q (M.rolloutDist b T init) q hq0 hq1 U ξ
  rwa [one_div_mul_eq_div]

/-- **`T`-Independent KL Cap**: trajectory-level quantilization bounds full-trajectory KL
divergence by `log (1 / q)` independently of the horizon `T`. -/
theorem klDiv_trajQuantilize_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (M : MDP S A ℝ) (b : Policy S A ℝ) (T : ℕ) (init : ProbDist S ℝ)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (U : (Fin T → S × A) → ℝ) :
    klDiv (trajQuantilize M b T init q hq0 hq1 U) (M.rolloutDist b T init) ≤
      Real.log (1 / q) :=
  klDiv_quantilizePolicy_base_le (M.rolloutDist b T init) q hq0 hq1 U

private def mkTwoStepTraj (a₀ a₁ : Bool) : Fin 2 → Unit × Bool :=
  fun i => if i = 0 then ((), a₀) else ((), a₁)

private lemma trajQuantilize_twoStep_eval {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let M : MDP Unit Bool R := unitBoolMDP
    let b : Policy Unit Bool R := fun _ => ProbDist.uniform
    let hq0 : (0 : R) < 3 / 4 := by norm_num
    let hq1 : (3 / 4 : R) ≤ 1 := by norm_num
    let U : (Fin 2 → Unit × Bool) → R := fun ξ => if ξ = mkTwoStepTraj false false then 0 else 1
    let P := trajQuantilize M b 2 (ProbDist.dirac ()) (3 / 4) hq0 hq1 U
    P (mkTwoStepTraj false false) = 0 ∧
    P (mkTwoStepTraj false true) = 1 / 3 ∧
    P (mkTwoStepTraj true false) = 1 / 3 := by
  intro M b hq0 hq1 U P
  let baseTraj := M.rolloutDist b 2 (ProbDist.dirac ())
  have hbase_all : ∀ ξ : Fin 2 → Unit × Bool, baseTraj ξ = 1 / 4 := fun ξ => by
    change (unitBoolMDP (R := R)).rolloutDist b 2 (ProbDist.dirac ()) ξ = 1 / 4
    rw [unitBoolMDP_rolloutDist_apply, Fin.prod_univ_two]
    simp only [b, ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat]
    norm_num
  let T_top : Finset (Fin 2 → Unit × Bool) := Finset.univ.erase (mkTwoStepTraj false false)
  have hT_mass : ∑ ξ ∈ T_top, baseTraj ξ = 3 / 4 := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), baseTraj.sum_eq_one, hbase_all]
    norm_num
  have htop := quantilizePolicy_topSet baseTraj (3 / 4) hq0 hq1 U T_top hT_mass
    (fun ξ _ => by rw [hbase_all]; norm_num)
    (fun x hx y hy => by
      have hx' : x ≠ mkTwoStepTraj false false := (Finset.mem_erase.mp hx).1
      have hy' : y = mkTwoStepTraj false false := by
        by_contra hne
        exact hy (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
      simp [U, hx', hy'])
  have hne_ft : mkTwoStepTraj false true ≠ mkTwoStepTraj false false := fun h => by
    have := congrFun h 1
    simp [mkTwoStepTraj] at this
  have hne_tf : mkTwoStepTraj true false ≠ mkTwoStepTraj false false := fun h => by
    have := congrFun h 0
    simp [mkTwoStepTraj] at this
  have hmem_ft : mkTwoStepTraj false true ∈ T_top :=
    Finset.mem_erase.mpr ⟨hne_ft, Finset.mem_univ _⟩
  have hmem_tf : mkTwoStepTraj true false ∈ T_top :=
    Finset.mem_erase.mpr ⟨hne_tf, Finset.mem_univ _⟩
  refine ⟨?_, ?_, ?_⟩
  · change quantilizePolicy baseTraj (3 / 4) hq0 hq1 U (mkTwoStepTraj false false) = 0
    rw [htop]
    simp [T_top]
  · change quantilizePolicy baseTraj (3 / 4) hq0 hq1 U (mkTwoStepTraj false true) = 1 / 3
    rw [htop, ite_eq_left hmem_ft, hbase_all]
    norm_num
  · change quantilizePolicy baseTraj (3 / 4) hq0 hq1 U (mkTwoStepTraj true false) = 1 / 3
    rw [htop, ite_eq_left hmem_tf, hbase_all]
    norm_num

/-- **Dynamic Inconsistency of Trajectory-Level Quantilization (Time-Dependent Markov)**:
On the 2-step deterministic `unitBoolMDP` with uniform base policy and `q = 3 / 4` (avoiding the
single bad trajectory `(false, false)`), NO time-dependent Markov policy `π : Fin 2 → Policy` can
realize `trajQuantilize` (`ℝ`-free). -/
theorem trajQuantilize_not_timeDep_markov {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let M : MDP Unit Bool R := unitBoolMDP
    let b : Policy Unit Bool R := fun _ => ProbDist.uniform
    let hq0 : (0 : R) < 3 / 4 := by norm_num
    let hq1 : (3 / 4 : R) ≤ 1 := by norm_num
    let U : (Fin 2 → Unit × Bool) → R := fun ξ => if ξ = mkTwoStepTraj false false then 0 else 1
    ¬ ∃ π : Fin 2 → Policy Unit Bool R,
      rolloutDistTimeDep M 2 π (ProbDist.dirac ()) =
        trajQuantilize M b 2 (ProbDist.dirac ()) (3 / 4) hq0 hq1 U := by
  intro M b hq0 hq1 U ⟨π, hπ⟩
  rcases trajQuantilize_twoStep_eval (R := R) with ⟨hff, hft, htf⟩
  have hprod : ∀ a₀ a₁ : Bool,
      rolloutDistTimeDep M 2 π (ProbDist.dirac ()) (mkTwoStepTraj a₀ a₁) =
        π 0 () a₀ * π 1 () a₁ := fun a₀ a₁ => by
    rw [unitBoolMDP_rolloutDistTimeDep_apply, Fin.prod_univ_two]
    simp [mkTwoStepTraj]
  have h0 : π 0 () false * π 1 () false = 0 := by
    have := congrArg (fun d => d (mkTwoStepTraj false false)) hπ
    rw [hprod] at this
    exact this.trans hff
  rcases mul_eq_zero.mp h0 with hπ0 | hπ1
  · have := congrArg (fun d => d (mkTwoStepTraj false true)) hπ
    rw [hprod, hπ0, zero_mul] at this
    have : (0 : R) = 1 / 3 := this.trans hft
    norm_num at this
  · have := congrArg (fun d => d (mkTwoStepTraj true false)) hπ
    rw [hprod, hπ1, mul_zero] at this
    have : (0 : R) = 1 / 3 := this.trans htf
    norm_num at this

/-- **Dynamic Inconsistency of Trajectory-Level Quantilization (Stationary Markov)**:
In particular, NO stationary Markov policy `π : Policy Unit Bool R` can realize the 2-step
`q = 3 / 4` trajectory quantilizer (`ℝ`-free). -/
theorem trajQuantilize_not_stationary_markov {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let M : MDP Unit Bool R := unitBoolMDP
    let b : Policy Unit Bool R := fun _ => ProbDist.uniform
    let hq0 : (0 : R) < 3 / 4 := by norm_num
    let hq1 : (3 / 4 : R) ≤ 1 := by norm_num
    let U : (Fin 2 → Unit × Bool) → R := fun ξ => if ξ = mkTwoStepTraj false false then 0 else 1
    ¬ ∃ π : Policy Unit Bool R,
      M.rolloutDist π 2 (ProbDist.dirac ()) =
        trajQuantilize M b 2 (ProbDist.dirac ()) (3 / 4) hq0 hq1 U := by
  intro M b hq0 hq1 U ⟨π, hπ⟩
  apply trajQuantilize_not_timeDep_markov (R := R)
  refine ⟨fun _ => π, ?_⟩
  rwa [rolloutDistTimeDep_const]

end TrajectoryDichotomy

end Rati.Irrationality
