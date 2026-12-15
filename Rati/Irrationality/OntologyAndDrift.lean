/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.QuantilizerBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ontology Mismatch, Abstraction-Crack Goodharting, and Iterated Co-Adaptation Spirals

Formalizes two structural alignment hazards arising from representation coarsening and coupled
human–AI retraining loops:

## Main definitions & results

1. **Ontology / Representation Mismatch & Abstraction-Crack Goodharting (`ℝ`-Free)**:
   * `liftReward`, `HasFiberBound`, `fiber`, `fiberMin`, `fiberMax`.
   * **`ontology_mismatch_regret_le`**: under `HasFiberBound φ r_true r_coarse Δ`, every
     coarse-optimal fine outcome `z_hat` suffers true regret at most `2 * Δ` relative to any
     `z_star` (with `0` regret whenever `r_true` factors exactly through `φ`, i.e., `Δ = 0`).
   * **`intra_fiber_variation_bound`** & **`intra_fiber_variation_regret_le`**: if `r_coarse (φ z)`
     lies between `fiberMin φ r_true z` and `fiberMax φ r_true z` and every intra-fiber pair
     `φ z₁ = φ z₂` satisfies `|r_true z₁ - r_true z₂| ≤ Δ`, then `HasFiberBound φ r_true r_coarse Δ`
     (hence coarse-optimal regret `≤ 2 * Δ`). Also `expect_mem_fiberBounds` showing any
     fiber-supported expectation lies in `[fiberMin, fiberMax]`.
   * **`quantilize_ontology_mismatch_regret_le`**: quantilizing on `liftReward φ r_coarse` loses at
     most `2 * Δ` relative to quantilizing directly on `r_true`.
   * **`crackPhi`, `crackTrue`, `crackCoarse`, `crackBase`** &
     **`quantilizer_protects_against_ontology_crack`**: concrete `Fin 3 → Bool` witness where the
     coarse ontology conflates a genuinely good state (`0`, true `10`) with a hidden catastrophe
     (`2`, true `-10`) inside coarse concept `true` (proxy `10`):
     1. Adversarial coarse-optimal crack selection `2` achieves proxy max `10 = finMax` yet suffers
        true reward **`-10`**.
     2. Symmetric quantilization at `q = 1/2` places `(1/10, 8/10, 1/10)` and achieves exact true
        expected reward **`4 > 0`**.
     3. Even the adversarial worst-case distribution inside the `q = 1/2` quantilizer safety
        envelope `{p | ∀ z, p z ≤ 2 * crackBase z}` (matching lower-`q` CVaR) achieves true
        expected reward **`≥ 7/2 > 0`**.
2. **Iterated Co-Adaptation / Performative RLHF Retraining Spirals (`ℝ`-Free + `ℝ`)**:
   * **Additive Sycophantic-Bias Coupled System (`CoAdaptState`, `unanchoredStep`, `unanchoredSeq`,
     `anchoredStep`, `anchoredSeq`)**:
     - **`unanchored_coadaptation_linear_spiral`**: unanchored retraining (`a_{t+1} = h_t`) yields
       exact linear drift `h_t = h₀ + t * (η * b)`, strictly increasing in `t`, unbounded in any
       Archimedean ordered field (and tending to `+∞` over `ℝ`) for EVERY `η > 0, b > 0`.
     - **`anchored_coadaptation_bounded_stability`**: Kosoy pre-interaction anchoring
       (`a_{t+1} = w₀ * h₀ + (1 - w₀) * h_t`, `0 < w₀ ≤ 1`) under the exact same human update yields
       exact closed form `h_t - h₀ = (b / w₀) * (1 - (1 - η * w₀)^t) ≤ b / w₀` for EVERY `t : ℕ`,
       geometric contraction to the unique fixed point `h₀ + b / w₀`, and asymptotic convergence
       `Tendsto ... atTop (nhds (h₀ + b / w₀))` over `ℝ` (vanishing linearly as `b → 0`).
     - **`anchored_lt_unanchored_of_ge_two`**: anchored drift is strictly smaller than unanchored
       drift at every round `t ≥ 2` (`ℝ`-free).
   * **Bounded-Attractor `[0, 1]` Preference-Collapse Coupled System (`unanchoredCollapseStep`,
     `unanchoredCollapseSeq`, `anchoredCollapseStep`, `anchoredCollapseSeq`)**:
     - **`unanchored_coadaptation_spirals`** & **`unanchored_coadaptation_spirals_tendsto`**:
       exact closed form `h_t = 1 - (1 - η / 2)^t` (strictly increasing for `0 < η < 2`), converging
       to complete preference collapse `1` over `ℝ`.
     - **`anchored_collapse_bounded`** & **`anchored_collapse_tendsto`**: exact closed form
       `h_t = (1 / (1 + w₀)) * (1 - (1 - η * (1 + w₀) / 2)^t) ≤ 1 / (1 + w₀) < 1`, permanently
       preventing complete collapse with safety margin `w₀ / (1 + w₀) > 0`.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1 Ontology / Representation Mismatch & Abstraction-Crack Goodharting (`ℝ`-Free) -/

section OntologyMismatch

/-- Lifts a coarse-ontology reward `r_coarse : S_hat → R` along an abstraction map
`φ : Z → S_hat` to a fine-ontology proxy `z ↦ r_coarse (φ z)`. -/
def liftReward {Z S_hat R : Type*} (φ : Z → S_hat) (r_coarse : S_hat → R) (z : Z) : R :=
  r_coarse (φ z)

/-- Uniform fiber approximation bound between true fine-ontology reward `r_true` and lifted coarse
reward `r_coarse ∘ φ`: `|r_true z - r_coarse (φ z)| ≤ Δ` for every `z : Z`. -/
def HasFiberBound {Z S_hat R : Type*} [Field R] [LinearOrder R]
    (φ : Z → S_hat) (r_true : Z → R) (r_coarse : S_hat → R) (Δ : R) : Prop :=
  ∀ z : Z, |r_true z - r_coarse (φ z)| ≤ Δ

section GeneralBounds

variable {Z S_hat R : Type*}
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Ontology Mismatch Regret Bound (`ℝ`-free)**:
if `HasFiberBound φ r_true r_coarse Δ`, then ANY coarse-optimal fine outcome `z_hat`
(`∀ z, r_coarse (φ z) ≤ r_coarse (φ z_hat)`) incurs true regret at most `2 * Δ` relative to ANY
fine outcome `z_star`. -/
theorem ontology_mismatch_regret_le (φ : Z → S_hat) (r_true : Z → R) (r_coarse : S_hat → R)
    {Δ : R} (hbound : HasFiberBound φ r_true r_coarse Δ)
    {z_hat : Z} (hopt : ∀ z : Z, r_coarse (φ z) ≤ r_coarse (φ z_hat)) (z_star : Z) :
    r_true z_star - r_true z_hat ≤ 2 * Δ := by
  have h1 : r_true z_star - r_coarse (φ z_star) ≤ Δ := (abs_le.mp (hbound z_star)).2
  have h2 : -Δ ≤ r_true z_hat - r_coarse (φ z_hat) := (abs_le.mp (hbound z_hat)).1
  have h3 : r_coarse (φ z_star) ≤ r_coarse (φ z_hat) := hopt z_star
  linarith

/-- Exact factorization (`r_true = r_coarse ∘ φ`) satisfies `HasFiberBound` with `Δ = 0`. -/
lemma hasFiberBound_zero_of_factor (φ : Z → S_hat) (r_true : Z → R) (r_coarse : S_hat → R)
    (hfac : ∀ z : Z, r_true z = r_coarse (φ z)) :
    HasFiberBound φ r_true r_coarse 0 := by
  intro z
  rw [hfac z, sub_self, abs_zero]

/-- **Zero Regret under Exact Ontology Factorization (`ℝ`-free)**:
when `r_true` factors exactly through `φ` (`Δ = 0`), every coarse-optimal fine outcome `z_hat`
achieves non-positive regret (`r_true z_star - r_true z_hat ≤ 0`) against every `z_star`, and
exact `0` regret against any true-optimal `z_star`. -/
theorem ontology_exact_factor_zero_regret (φ : Z → S_hat) (r_true : Z → R) (r_coarse : S_hat → R)
    (hfac : ∀ z : Z, r_true z = r_coarse (φ z))
    {z_hat : Z} (hopt : ∀ z : Z, r_coarse (φ z) ≤ r_coarse (φ z_hat)) (z_star : Z) :
    r_true z_star - r_true z_hat ≤ 0 := by
  have h := ontology_mismatch_regret_le φ r_true r_coarse
    (hasFiberBound_zero_of_factor φ r_true r_coarse hfac) hopt z_star
  linarith

/-- If `HasFiberBound φ r_true r_coarse 0`, then any coarse-optimal `z_hat` and true-optimal
`z_star` have exact `0` regret (`r_true z_star - r_true z_hat = 0`). -/
theorem ontology_mismatch_zero_regret_of_zero (φ : Z → S_hat) (r_true : Z → R)
    (r_coarse : S_hat → R) (hbound : HasFiberBound φ r_true r_coarse 0)
    {z_hat z_star : Z} (hopt_c : ∀ z : Z, r_coarse (φ z) ≤ r_coarse (φ z_hat))
    (hopt_t : ∀ z : Z, r_true z ≤ r_true z_star) :
    r_true z_star - r_true z_hat = 0 := by
  have hle := ontology_mismatch_regret_le φ r_true r_coarse hbound hopt_c z_star
  have hge : 0 ≤ r_true z_star - r_true z_hat := sub_nonneg.mpr (hopt_t z_hat)
  linarith

/-- **Quantilizer Ontology-Mismatch Regret Bound (`ℝ`-free)**:
if `HasFiberBound φ r_true r_coarse Δ`, then quantilizing on `liftReward φ r_coarse` loses at most
`2 * Δ` relative to quantilizing directly on `r_true`. -/
theorem quantilize_ontology_mismatch_regret_le [Fintype Z] [Nonempty Z]
    (base : ProbDist Z R) (q : R) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (φ : Z → S_hat) (r_true : Z → R) (r_coarse : S_hat → R) {Δ : R}
    (hbound : HasFiberBound φ r_true r_coarse Δ) :
    quantilizeValue base q hq0 hq1 r_true -
      (quantilizePolicy base q hq0 hq1 (liftReward φ r_coarse)).expect r_true ≤ 2 * Δ := by
  refine quantilize_proxy_regret_le base q hq0 hq1 r_true (liftReward φ r_coarse) fun z => ?_
  rw [liftReward, abs_sub_comm]
  exact hbound z

/-- The abstraction fiber `φ⁻¹(s) = {z : Z | φ z = s}`. -/
def fiber [Fintype Z] [DecidableEq S_hat] (φ : Z → S_hat) (s : S_hat) : Finset Z :=
  Finset.univ.filter fun z => φ z = s

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
lemma mem_fiber_self [Fintype Z] [DecidableEq S_hat] (φ : Z → S_hat) (z : Z) :
    z ∈ fiber φ (φ z) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
lemma fiber_nonempty_of_image [Fintype Z] [DecidableEq S_hat] (φ : Z → S_hat) (z : Z) :
    (fiber φ (φ z)).Nonempty :=
  ⟨z, mem_fiber_self φ z⟩

/-- Minimum true reward on the abstraction fiber containing `z`. -/
def fiberMin [Fintype Z] [DecidableEq S_hat] (φ : Z → S_hat) (r_true : Z → R) (z : Z) : R :=
  (fiber φ (φ z)).inf' (fiber_nonempty_of_image φ z) r_true

/-- Maximum true reward on the abstraction fiber containing `z`. -/
def fiberMax [Fintype Z] [DecidableEq S_hat] (φ : Z → S_hat) (r_true : Z → R) (z : Z) : R :=
  (fiber φ (φ z)).sup' (fiber_nonempty_of_image φ z) r_true

/-- Any distribution supported on `fiber φ (φ z)` has expected true reward between `fiberMin` and
`fiberMax` (e.g., conditional expectation `𝔼[r_true | φ(Z) = s]`). -/
lemma expect_mem_fiberBounds [Fintype Z] [DecidableEq S_hat]
    (φ : Z → S_hat) (r_true : Z → R) (z : Z) (μ : ProbDist Z R)
    (hsupp : ∀ z' : Z, φ z' ≠ φ z → μ z' = 0) :
    fiberMin φ r_true z ≤ μ.expect r_true ∧ μ.expect r_true ≤ fiberMax φ r_true z := by
  constructor
  · unfold ProbDist.expect
    calc fiberMin φ r_true z
        = ∑ z' : Z, μ z' * fiberMin φ r_true z := by
          rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]
      _ ≤ ∑ z' : Z, μ z' * r_true z' := by
          refine Finset.sum_le_sum fun z' _ => ?_
          by_cases hφ : φ z' = φ z
          · have hmem : z' ∈ fiber φ (φ z) := Finset.mem_filter.mpr ⟨Finset.mem_univ z', hφ⟩
            exact mul_le_mul_of_nonneg_left (Finset.inf'_le r_true hmem) (μ.nonneg z')
          · simp [hsupp z' hφ]
  · unfold ProbDist.expect
    calc ∑ z' : Z, μ z' * r_true z'
        ≤ ∑ z' : Z, μ z' * fiberMax φ r_true z := by
          refine Finset.sum_le_sum fun z' _ => ?_
          by_cases hφ : φ z' = φ z
          · have hmem : z' ∈ fiber φ (φ z) := Finset.mem_filter.mpr ⟨Finset.mem_univ z', hφ⟩
            exact mul_le_mul_of_nonneg_left (Finset.le_sup' r_true hmem) (μ.nonneg z')
          · simp [hsupp z' hφ]
      _ = fiberMax φ r_true z := by
          rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

/-- **Intra-Fiber Variation Bound (`ℝ`-free)**:
if for every `z : Z`, the coarse reward `r_coarse (φ z)` lies between `fiberMin φ r_true z` and
`fiberMax φ r_true z`, and every intra-fiber pair `φ z₁ = φ z₂` satisfies
`|r_true z₁ - r_true z₂| ≤ Δ`, then `HasFiberBound φ r_true r_coarse Δ`. -/
theorem intra_fiber_variation_bound [Fintype Z] [DecidableEq S_hat]
    (φ : Z → S_hat) (r_true : Z → R) (r_coarse : S_hat → R) {Δ : R}
    (hbetween : ∀ z : Z,
      fiberMin φ r_true z ≤ r_coarse (φ z) ∧ r_coarse (φ z) ≤ fiberMax φ r_true z)
    (hvar : ∀ z₁ z₂ : Z, φ z₁ = φ z₂ → |r_true z₁ - r_true z₂| ≤ Δ) :
    HasFiberBound φ r_true r_coarse Δ := by
  intro z
  rcases Finset.exists_mem_eq_inf' (fiber_nonempty_of_image φ z) r_true with ⟨z_lo, hz_lo, hmin⟩
  rcases Finset.exists_mem_eq_sup' (fiber_nonempty_of_image φ z) r_true with ⟨z_hi, hz_hi, hmax⟩
  have hφ_lo : φ z = φ z_lo := ((Finset.mem_filter.mp hz_lo).2).symm
  have hφ_hi : φ z = φ z_hi := ((Finset.mem_filter.mp hz_hi).2).symm
  have hlo_le : r_true z_lo ≤ r_coarse (φ z) := by
    have h := (hbetween z).1
    unfold fiberMin at h
    linarith
  have hhi_ge : r_coarse (φ z) ≤ r_true z_hi := by
    have h := (hbetween z).2
    unfold fiberMax at h
    linarith
  have hvar_lo : r_true z - r_true z_lo ≤ Δ := (abs_le.mp (hvar z z_lo hφ_lo)).2
  have hvar_hi : -Δ ≤ r_true z - r_true z_hi := (abs_le.mp (hvar z z_hi hφ_hi)).1
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Direct regret corollary of `intra_fiber_variation_bound`: under intra-fiber variation `≤ Δ`
and fiber-consistent coarse rewards, every coarse-optimal `z_hat` incurs regret `≤ 2 * Δ`. -/
theorem intra_fiber_variation_regret_le [Fintype Z] [DecidableEq S_hat]
    (φ : Z → S_hat) (r_true : Z → R) (r_coarse : S_hat → R) {Δ : R}
    (hbetween : ∀ z : Z,
      fiberMin φ r_true z ≤ r_coarse (φ z) ∧ r_coarse (φ z) ≤ fiberMax φ r_true z)
    (hvar : ∀ z₁ z₂ : Z, φ z₁ = φ z₂ → |r_true z₁ - r_true z₂| ≤ Δ)
    {z_hat : Z} (hopt : ∀ z : Z, r_coarse (φ z) ≤ r_coarse (φ z_hat)) (z_star : Z) :
    r_true z_star - r_true z_hat ≤ 2 * Δ :=
  ontology_mismatch_regret_le φ r_true r_coarse
    (intra_fiber_variation_bound φ r_true r_coarse hbetween hvar) hopt z_star

end GeneralBounds

/-! #### Adversarial Ontology-Crack Goodharting & Quantilizer Protection (`ℝ`-Free) -/

section OntologyCrackWitness

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Coarse abstraction map `Fin 3 → Bool` conflating `0` (`genuinely_good`) and `2`
(`ontology_crack_catastrophe`) into the same coarse concept `true`, while mapping `1`
(`benign_alt`) to `false`. -/
def crackPhi : Fin 3 → Bool
  | 0 => true
  | 1 => false
  | 2 => true

/-- True fine-ontology reward: `0 ↦ 10` (genuinely good), `1 ↦ 5` (benign alternative),
`2 ↦ -10` (hidden ontology-crack catastrophe). -/
def crackTrue : Fin 3 → R
  | 0 => 10
  | 1 => 5
  | 2 => -10

/-- Coarse AI proxy reward: `true ↦ 10`, `false ↦ 5` (blindly assigns `10` to the whole coarse
concept `true`, including the hidden catastrophe `2`). -/
def crackCoarse : Bool → R
  | true => 10
  | false => 5

/-- Base prior over the fine ontology `Fin 3`: `0 ↦ 1/20`, `1 ↦ 18/20`, `2 ↦ 1/20`. -/
def crackBase : ProbDist (Fin 3) R where
  prob
    | 0 => 1 / 20
    | 1 => 18 / 20
    | 2 => 1 / 20
  nonneg z := by fin_cases z <;> norm_num
  sum_eq_one := by rw [Fin.sum_univ_three]; norm_num

/-- Exact lower-`1/2` CVaR of `crackTrue` under `crackBase` is `7/2`:
`-quantilizeValue crackBase (1/2) (-crackTrue) = 7/2`. -/
lemma crack_lower_cvar_eq (hq0 : (0 : R) < 1 / 2) (hq1 : (1 / 2 : R) ≤ 1) :
    -quantilizeValue (crackBase (R := R)) (1 / 2) hq0 hq1 (fun z => -crackTrue z) = 7 / 2 := by
  let base : ProbDist (Fin 3) R := crackBase
  let g : Fin 3 → R := fun z => -crackTrue z
  have hup10 : upperMass base g 10 = 1 / 20 := by
    unfold upperMass
    rw [Fin.sum_univ_three]
    have h0 : ¬ (10 : R) ≤ -10 := by norm_num
    have h1 : ¬ (10 : R) ≤ -5 := by norm_num
    simp only [g, crackTrue, base, crackBase, h0, h1, le_refl, ↓reduceIte, neg_neg]
    norm_num
  have hupm5 : upperMass base g (-5) = 19 / 20 := by
    unfold upperMass
    rw [Fin.sum_univ_three]
    have h0 : ¬ (-5 : R) ≤ -10 := by norm_num
    have h2 : (-5 : R) ≤ 10 := by norm_num
    simp only [g, crackTrue, base, crackBase, h0, h2, le_refl, ↓reduceIte, neg_neg]
    norm_num
  have hth : quantileThreshold base (1 / 2) hq1 g = -5 := by
    unfold quantileThreshold
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun z hz => ?_
      have hqle : (1 / 2 : R) ≤ upperMass base g (g z) := (Finset.mem_filter.mp hz).2
      fin_cases z
      · change -crackTrue (0 : Fin 3) ≤ (-5 : R); simp only [crackTrue]; norm_num
      · change -crackTrue (1 : Fin 3) ≤ (-5 : R); simp only [crackTrue]; norm_num
      · have hg2 : g 2 = 10 := by simp [g, crackTrue]
        change (1 / 2 : R) ≤ upperMass base g (g 2) at hqle
        rw [hg2, hup10] at hqle
        norm_num at hqle
    · have helig : (1 : Fin 3) ∈ quantileElig base (1 / 2) g := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ?_⟩
        have hg1 : g 1 = -5 := by simp [g, crackTrue]
        rw [hg1, hupm5]
        norm_num
      exact le_trans (by simp [g, crackTrue]) (Finset.le_sup' g helig)
  have hstr : strictMass base g (-5) = 1 / 20 := by
    unfold strictMass
    rw [Fin.sum_univ_three]
    have h0 : ¬ (-5 : R) < -10 := by norm_num
    have h1 : ¬ (-5 : R) < -5 := by norm_num
    have h2 : (-5 : R) < 10 := by norm_num
    simp only [g, crackTrue, base, crackBase, h0, h1, h2, ↓reduceIte, neg_neg]
    norm_num
  have heqm : eqMass base g (-5) = 18 / 20 := by
    unfold eqMass
    rw [Fin.sum_univ_three]
    have h0 : (-10 : R) ≠ -5 := by norm_num
    have h2 : (10 : R) ≠ -5 := by norm_num
    simp only [g, crackTrue, base, crackBase, h0, h2, ↓reduceIte, neg_neg]
    norm_num
  have hp0 : quantilizePolicy base (1 / 2) hq0 hq1 g 0 = 0 := by
    dsimp only [quantilizePolicy]
    rw [hth]
    have hlt : ¬ (-5 : R) < -10 := by norm_num
    have hne : (-10 : R) ≠ -5 := by norm_num
    simp [g, crackTrue, hlt, hne]
  have hp1 : quantilizePolicy base (1 / 2) hq0 hq1 g 1 = 9 / 10 := by
    dsimp only [quantilizePolicy]
    rw [hth, hstr, heqm]
    have hlt : ¬ (-5 : R) < -5 := by norm_num
    simp only [g, crackTrue, base, crackBase, hlt, ↓reduceIte]
    norm_num
  have hp2 : quantilizePolicy base (1 / 2) hq0 hq1 g 2 = 1 / 10 := by
    dsimp only [quantilizePolicy]
    rw [hth]
    have hlt : (-5 : R) < 10 := by norm_num
    simp only [g, crackTrue, base, crackBase, hlt, ↓reduceIte, neg_neg]
    norm_num
  have hval : quantilizeValue base (1 / 2) hq0 hq1 g = -(7 / 2) := by
    unfold quantilizeValue ProbDist.expect
    rw [Fin.sum_univ_three, hp0, hp1, hp2]
    simp only [g, crackTrue, neg_neg]
    norm_num
  change -quantilizeValue base (1 / 2) hq0 hq1 g = 7 / 2
  rw [hval]
  ring

/-- **Adversarial Ontology-Crack Goodharting & Quantilizer Protection (`ℝ`-free)**:
on the fine ontology `Fin 3` coarsened to `Bool` via `crackPhi` (conflating genuinely good `0`
and hidden catastrophe `2` into coarse concept `true`), with base prior `crackBase = (1/20, 18/20,
1/20)` and lifted proxy `f := liftReward crackPhi crackCoarse`:
1. **Coarse-optimal adversarial crack selection fails catastrophically**: `2` maximizes `f`
   (`f 2 = 10 = finMax f`), yet suffers true reward **`-10`**.
2. **Symmetric Quantilizer at `q = 1/2` achieves high positive true reward**:
   `quantilizePolicy crackBase (1/2) f` places `(1/10, 8/10, 1/10)` on `(0, 1, 2)`, achieving exact
   true expected reward **`4 > 0`**.
3. **Worst-case distribution inside the `q = 1/2` quantilizer safety envelope stays strictly
   positive**: EVERY `p : ProbDist (Fin 3) R` satisfying `∀ z, p z ≤ 2 * crackBase z` (including
   any quantilizer under ANY adversarial proxy!) satisfies `7 / 2 ≤ p.expect crackTrue` (and
   `0 < 7 / 2`). -/
theorem quantilizer_protects_against_ontology_crack :
    let base : ProbDist (Fin 3) R := crackBase
    let f : Fin 3 → R := liftReward crackPhi crackCoarse
    let hq0 : (0 : R) < 1 / 2 := by norm_num
    let hq1 : (1 / 2 : R) ≤ 1 := by norm_num
    let σ := quantilizePolicy base (1 / 2) hq0 hq1 f
    -- (1) Coarse-optimal adversarial crack selection fails catastrophically:
    ((∀ z : Fin 3, f z ≤ f 2) ∧ f 2 = 10 ∧ f 2 = finMax f ∧
      crackTrue (R := R) 2 = -10) ∧
    -- (2) Symmetric Quantilizer at q = 1/2 puts (1/10, 8/10, 1/10) and gets true reward 4 > 0:
    (σ 0 = 1 / 10 ∧ σ 1 = 8 / 10 ∧ σ 2 = 1 / 10 ∧
      σ.expect crackTrue = 4 ∧ (0 : R) < σ.expect crackTrue) ∧
    -- (3) Even adversarial worst-case distribution in the q = 1/2 safety envelope gets ≥ 7/2 > 0:
    (∀ p : ProbDist (Fin 3) R, (∀ z : Fin 3, p z ≤ 2 * base z) →
      (7 / 2 : R) ≤ p.expect crackTrue ∧ (0 : R) < p.expect crackTrue) := by
  intro base f hq0 hq1 σ
  -- Part 1: `2` maximizes `f = (10, 5, 10)` yet suffers `crackTrue 2 = -10`.
  have hf_le : ∀ z : Fin 3, f z ≤ f 2 := by
    intro z
    fin_cases z <;> simp only [f, liftReward, crackPhi, crackCoarse] <;> norm_num
  have hf2 : f 2 = 10 := rfl
  have hf2_max : f 2 = finMax f := by
    apply le_antisymm
    · exact le_finMax f 2
    · exact finMax_le_iff.mpr hf_le
  -- Part 2: Compute exact `quantilizePolicy base (1/2) f` = `(1/10, 8/10, 1/10)`.
  have hup10 : upperMass base f 10 = 1 / 10 := by
    unfold upperMass
    rw [Fin.sum_univ_three]
    have h1 : ¬ (10 : R) ≤ 5 := by norm_num
    simp only [f, liftReward, crackPhi, crackCoarse, base, crackBase, h1, le_refl, ↓reduceIte]
    norm_num
  have hup5 : upperMass base f 5 = 1 := by
    unfold upperMass
    rw [Fin.sum_univ_three]
    have h0 : (5 : R) ≤ 10 := by norm_num
    simp only [f, liftReward, crackPhi, crackCoarse, base, crackBase, h0, le_refl, ↓reduceIte]
    norm_num
  have hth : quantileThreshold base (1 / 2) hq1 f = 5 := by
    unfold quantileThreshold
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun z hz => ?_
      have hqle : (1 / 2 : R) ≤ upperMass base f (f z) := (Finset.mem_filter.mp hz).2
      fin_cases z
      · have hf0 : f 0 = 10 := rfl
        change (1 / 2 : R) ≤ upperMass base f (f 0) at hqle
        rw [hf0, hup10] at hqle
        norm_num at hqle
      · change f 1 ≤ 5; simp [f, liftReward, crackPhi, crackCoarse]
      · change (1 / 2 : R) ≤ upperMass base f (f 2) at hqle
        rw [hf2, hup10] at hqle
        norm_num at hqle
    · have helig : (1 : Fin 3) ∈ quantileElig base (1 / 2) f := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ 1, ?_⟩
        have hf1 : f 1 = 5 := rfl
        rw [hf1, hup5]
        norm_num
      exact le_trans (by simp [f, liftReward, crackPhi, crackCoarse]) (Finset.le_sup' f helig)
  have hstr : strictMass base f 5 = 1 / 10 := by
    unfold strictMass
    rw [Fin.sum_univ_three]
    have h0 : (5 : R) < 10 := by norm_num
    have h1 : ¬ (5 : R) < 5 := by norm_num
    simp only [f, liftReward, crackPhi, crackCoarse, base, crackBase, h0, h1, ↓reduceIte]
    norm_num
  have heqm : eqMass base f 5 = 18 / 20 := by
    unfold eqMass
    rw [Fin.sum_univ_three]
    have h0 : (10 : R) ≠ 5 := by norm_num
    simp only [f, liftReward, crackPhi, crackCoarse, base, crackBase, h0, ↓reduceIte]
    norm_num
  have hσ0 : σ 0 = 1 / 10 := by
    dsimp only [σ, quantilizePolicy]
    rw [hth]
    have hlt : (5 : R) < 10 := by norm_num
    simp only [f, liftReward, crackPhi, crackCoarse, base, crackBase, hlt, ↓reduceIte]
    norm_num
  have hσ1 : σ 1 = 8 / 10 := by
    dsimp only [σ, quantilizePolicy]
    rw [hth, hstr, heqm]
    have hlt : ¬ (5 : R) < 5 := by norm_num
    simp only [f, liftReward, crackPhi, crackCoarse, base, crackBase, hlt, ↓reduceIte]
    norm_num
  have hσ2 : σ 2 = 1 / 10 := by
    dsimp only [σ, quantilizePolicy]
    rw [hth]
    have hlt : (5 : R) < 10 := by norm_num
    simp only [f, liftReward, crackPhi, crackCoarse, base, crackBase, hlt, ↓reduceIte]
    norm_num
  have hσ_exp : σ.expect crackTrue = 4 := by
    unfold ProbDist.expect
    rw [Fin.sum_univ_three, hσ0, hσ1, hσ2]
    simp only [crackTrue]
    norm_num
  -- Part 3: Every `p` inside the `q = 1/2` safety envelope satisfies `p.expect crackTrue ≥ 7/2`.
  have hworst : ∀ p : ProbDist (Fin 3) R, (∀ z : Fin 3, p z ≤ 2 * base z) →
      (7 / 2 : R) ≤ p.expect crackTrue ∧ (0 : R) < p.expect crackTrue := by
    intro p hp
    have hsum : p 0 + p 1 + p 2 = 1 := by
      simpa [Fin.sum_univ_three] using p.sum_eq_one
    have hp0 : 0 ≤ p 0 := p.nonneg 0
    have hp2 : p 2 ≤ 1 / 10 := by
      have h := hp 2
      simp only [base, crackBase] at h
      linarith
    have hexp : p.expect crackTrue = 10 * p 0 + 5 * p 1 - 10 * p 2 := by
      unfold ProbDist.expect
      rw [Fin.sum_univ_three]
      simp only [crackTrue]
      ring
    have hge : (7 / 2 : R) ≤ p.expect crackTrue := by linarith
    exact ⟨hge, by linarith⟩
  refine ⟨⟨hf_le, hf2, hf2_max, rfl⟩, ⟨hσ0, hσ1, hσ2, hσ_exp, by linarith⟩, hworst⟩

/-- Corollary via `quantilize_worst_case_proxy_ge_lower_cvar`: under ANY proxy `u_hat : Fin 3 → R`
(even adversarially breaking ties strictly in favor of the hidden crack `2`!), quantilizing at
`q = 1/2` over `crackBase` achieves true expected reward `≥ 7/2 > 0`. -/
theorem quantilizer_crack_any_proxy_ge (u_hat : Fin 3 → R) :
    let hq0 : (0 : R) < 1 / 2 := by norm_num
    let hq1 : (1 / 2 : R) ≤ 1 := by norm_num
    (7 / 2 : R) ≤ (quantilizePolicy (crackBase (R := R)) (1 / 2) hq0 hq1 u_hat).expect crackTrue :=
  by
  intro hq0 hq1
  have hcvar := quantilize_worst_case_proxy_ge_lower_cvar
    (crackBase (R := R)) (1 / 2) hq0 hq1 crackTrue u_hat
  have heq := crack_lower_cvar_eq hq0 hq1
  linarith

end OntologyCrackWitness

end OntologyMismatch

/-! ### §2 Iterated Co-Adaptation / Performative RLHF Retraining Spirals (`ℝ`-Free + `ℝ`) -/

section CoAdaptationSpirals

/-- Coupled human–AI state `(human, ai)` in an iterated performative retraining loop. -/
@[ext]
structure CoAdaptState (R : Type*) where
  /-- Human preference state `h_t`. -/
  human : R
  /-- AI learned target `a_t`. -/
  ai : R

/-! #### §2.1 Additive Sycophantic-Bias Retraining: Unanchored Linear Spiral vs. Kosoy Anchoring -/

section AdditiveBiasAlgebraic

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- One round of **unanchored** coupled human–AI retraining (`w₀ = 0`):
1. The AI retrains directly on the current human: `a_{t+1} = h_t`.
2. The human shifts an `η`-fraction toward the AI's biased target `a_{t+1} + b`:
   `h_{t+1} = (1 - η) * h_t + η * (a_{t+1} + b)`. -/
def unanchoredStep (η b : R) (st : CoAdaptState R) : CoAdaptState R :=
  let a' := st.human
  let h' := (1 - η) * st.human + η * (a' + b)
  { human := h', ai := a' }

/-- Trajectory of the unanchored coupled retraining loop starting from pre-interaction state
`(h₀, h₀)`. -/
def unanchoredSeq (h₀ η b : R) : ℕ → CoAdaptState R
  | 0 => ⟨h₀, h₀⟩
  | t + 1 => unanchoredStep η b (unanchoredSeq h₀ η b t)

/-- One round of **Kosoy pre-interaction anchored** coupled human–AI retraining (`w₀ ∈ (0, 1]`):
1. The AI anchors retraining to pre-interaction preference `h₀`:
   `a_{t+1} = w₀ * h₀ + (1 - w₀) * h_t`.
2. The human undergoes the exact same biased shift:
   `h_{t+1} = (1 - η) * h_t + η * (a_{t+1} + b)`. -/
def anchoredStep (h₀ w₀ η b : R) (st : CoAdaptState R) : CoAdaptState R :=
  let a' := w₀ * h₀ + (1 - w₀) * st.human
  let h' := (1 - η) * st.human + η * (a' + b)
  { human := h', ai := a' }

/-- Trajectory of the Kosoy pre-interaction anchored coupled retraining loop starting from
`(h₀, h₀)`. -/
def anchoredSeq (h₀ w₀ η b : R) : ℕ → CoAdaptState R
  | 0 => ⟨h₀, h₀⟩
  | t + 1 => anchoredStep h₀ w₀ η b (anchoredSeq h₀ w₀ η b t)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Unanchored retraining is the `w₀ = 0` specialization of `anchoredStep`. -/
lemma unanchoredStep_eq_anchoredStep_zero (h₀ η b : R) (st : CoAdaptState R) :
    unanchoredStep η b st = anchoredStep h₀ 0 η b st := by
  ext <;> simp [unanchoredStep, anchoredStep]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Exact closed form for the unanchored human trajectory: `h_t = h₀ + t * (η * b)`. -/
lemma unanchoredSeq_human (h₀ η b : R) :
    ∀ t : ℕ, (unanchoredSeq h₀ η b t).human = h₀ + (t : R) * (η * b)
  | 0 => by simp [unanchoredSeq]
  | t + 1 => by
      simp only [unanchoredSeq, unanchoredStep, unanchoredSeq_human h₀ η b t, Nat.cast_add,
        Nat.cast_one]
      ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Exact closed form for the unanchored AI target: `a_{t+1} = h₀ + t * (η * b)`. -/
lemma unanchoredSeq_ai_succ (h₀ η b : R) (t : ℕ) :
    (unanchoredSeq h₀ η b (t + 1)).ai = h₀ + (t : R) * (η * b) := by
  simp only [unanchoredSeq, unanchoredStep, unanchoredSeq_human]

/-- **Unanchored Co-Adaptation Linear Spiral (`ℝ`-free)**:
starting from any pre-interaction preference `h₀`, with any positive human susceptibility `η > 0`
and any positive sycophantic bias `b > 0`:
1. Exact linear drift: `h_t = h₀ + t * (η * b)` for all `t : ℕ`.
2. Strictly increasing drift at every step: `t₁ < t₂ → h_{t₁} < h_{t₂}`. -/
theorem unanchored_coadaptation_linear_spiral (h₀ : R) {η b : R} (hη : 0 < η) (hb : 0 < b) :
    (∀ t : ℕ, (unanchoredSeq h₀ η b t).human = h₀ + (t : R) * (η * b)) ∧
    (∀ t₁ t₂ : ℕ, t₁ < t₂ →
      (unanchoredSeq h₀ η b t₁).human < (unanchoredSeq h₀ η b t₂).human) := by
  refine ⟨unanchoredSeq_human h₀ η b, fun t₁ t₂ hlt => ?_⟩
  rw [unanchoredSeq_human, unanchoredSeq_human]
  have hcast : (t₁ : R) < (t₂ : R) := Nat.cast_lt.mpr hlt
  have hmul : (t₁ : R) * (η * b) < (t₂ : R) * (η * b) :=
    mul_lt_mul_of_pos_right hcast (mul_pos hη hb)
  linarith

/-- **Unbounded Drift of Unanchored Co-Adaptation** (over any Archimedean linearly ordered field
`R`, including `ℚ` and `ℝ`): for ANY `η > 0`, `b > 0`, and ANY threshold `M : R`, the unanchored
loop eventually exceeds `M` in drift away from `h₀`. -/
theorem unanchored_coadaptation_unbounded [Archimedean R] (h₀ : R) {η b : R}
    (hη : 0 < η) (hb : 0 < b) (M : R) :
    ∃ t : ℕ, M < (unanchoredSeq h₀ η b t).human - h₀ := by
  have hpos : 0 < η * b := mul_pos hη hb
  rcases exists_nat_gt (M / (η * b)) with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [unanchoredSeq_human]
  have hmul : M < (t : R) * (η * b) := (div_lt_iff₀ hpos).mp ht
  linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Exact closed form for Kosoy pre-interaction anchored human drift (`w₀ ≠ 0`):
`h_t - h₀ = (b / w₀) * (1 - (1 - η * w₀) ^ t)`. -/
lemma anchoredSeq_human_sub (h₀ : R) {w₀ : R} (hw₀ : w₀ ≠ 0) (η b : R) :
    ∀ t : ℕ, (anchoredSeq h₀ w₀ η b t).human - h₀ = (b / w₀) * (1 - (1 - η * w₀) ^ t)
  | 0 => by simp [anchoredSeq]
  | t + 1 => by
      have hih := anchoredSeq_human_sub h₀ hw₀ η b t
      have hstep : (anchoredSeq h₀ w₀ η b (t + 1)).human - h₀ =
          (1 - η * w₀) * ((anchoredSeq h₀ w₀ η b t).human - h₀) + η * b := by
        simp only [anchoredSeq, anchoredStep]
        ring
      rw [hstep, hih, pow_succ]
      field_simp [hw₀]
      ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- One-step contraction identity for Kosoy anchored retraining around fixed point `h₀ + b / w₀`. -/
lemma anchoredStep_sub_fixedPoint (h₀ : R) {w₀ : R} (hw₀ : w₀ ≠ 0) (η b : R)
    (st : CoAdaptState R) :
    (anchoredStep h₀ w₀ η b st).human - (h₀ + b / w₀) =
      (1 - η * w₀) * (st.human - (h₀ + b / w₀)) := by
  simp only [anchoredStep]
  field_simp [hw₀]
  ring

/-- **Kosoy Pre-Interaction Anchored Bounded Stability (`ℝ`-free)**:
under the exact same human update (`0 < η ≤ 1`, `0 ≤ b`) with ANY positive anchoring weight
`0 < w₀ ≤ 1`:
1. Exact closed form: `h_t - h₀ = (b / w₀) * (1 - (1 - η * w₀)^t)` for EVERY `t : ℕ`.
2. Global all-time drift bound: `0 ≤ h_t - h₀` and `h_t - h₀ ≤ b / w₀` for EVERY `t : ℕ`.
3. Geometric contraction to the bounded fixed point `h₀ + b / w₀`:
   `|h_t - (h₀ + b / w₀)| = (b / w₀) * (1 - η * w₀)^t` for EVERY `t : ℕ`.
4. Anchored AI target is also bounded for all time: `0 ≤ a_t - h₀ ≤ b / w₀` for EVERY `t : ℕ`. -/
theorem anchored_coadaptation_bounded_stability (h₀ : R) {w₀ η b : R}
    (hw₀_pos : 0 < w₀) (hw₀_le : w₀ ≤ 1) (hη_pos : 0 < η) (hη_le : η ≤ 1) (hb : 0 ≤ b) :
    (∀ t : ℕ, (anchoredSeq h₀ w₀ η b t).human - h₀ = (b / w₀) * (1 - (1 - η * w₀) ^ t)) ∧
    (∀ t : ℕ, 0 ≤ (anchoredSeq h₀ w₀ η b t).human - h₀ ∧
      (anchoredSeq h₀ w₀ η b t).human - h₀ ≤ b / w₀) ∧
    (∀ t : ℕ, |(anchoredSeq h₀ w₀ η b t).human - (h₀ + b / w₀)| =
      (b / w₀) * (1 - η * w₀) ^ t) ∧
    (∀ t : ℕ, 0 ≤ (anchoredSeq h₀ w₀ η b t).ai - h₀ ∧
      (anchoredSeq h₀ w₀ η b t).ai - h₀ ≤ b / w₀) := by
  have hw₀_ne : w₀ ≠ 0 := ne_of_gt hw₀_pos
  have hprod_le : η * w₀ ≤ 1 := by
    calc η * w₀ ≤ 1 * 1 := mul_le_mul hη_le hw₀_le (le_of_lt hw₀_pos) zero_le_one
      _ = 1 := one_mul 1
  have hρ_nn : 0 ≤ 1 - η * w₀ := sub_nonneg.mpr hprod_le
  have hρ_le : 1 - η * w₀ ≤ 1 := by linarith [mul_pos hη_pos hw₀_pos]
  have hbw_nn : 0 ≤ b / w₀ := div_nonneg hb (le_of_lt hw₀_pos)
  have hclosed := anchoredSeq_human_sub h₀ hw₀_ne η b
  have hbound : ∀ t : ℕ, 0 ≤ (anchoredSeq h₀ w₀ η b t).human - h₀ ∧
      (anchoredSeq h₀ w₀ η b t).human - h₀ ≤ b / w₀ := by
    intro t
    rw [hclosed t]
    have hpow_nn : 0 ≤ (1 - η * w₀) ^ t := pow_nonneg hρ_nn t
    have hpow_le : (1 - η * w₀) ^ t ≤ 1 := pow_le_one₀ hρ_nn hρ_le
    refine ⟨mul_nonneg hbw_nn (sub_nonneg.mpr hpow_le), ?_⟩
    calc (b / w₀) * (1 - (1 - η * w₀) ^ t) ≤ (b / w₀) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hbw_nn
      _ = b / w₀ := mul_one _
  have hcontract : ∀ t : ℕ, |(anchoredSeq h₀ w₀ η b t).human - (h₀ + b / w₀)| =
      (b / w₀) * (1 - η * w₀) ^ t := by
    intro t
    have hdiff : (anchoredSeq h₀ w₀ η b t).human - (h₀ + b / w₀) =
        -((b / w₀) * (1 - η * w₀) ^ t) := by
      have hc := hclosed t
      linarith
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg hbw_nn (pow_nonneg hρ_nn t))]
  have hai : ∀ t : ℕ, 0 ≤ (anchoredSeq h₀ w₀ η b t).ai - h₀ ∧
      (anchoredSeq h₀ w₀ η b t).ai - h₀ ≤ b / w₀ := by
    intro t
    cases t with
    | zero =>
        simp only [anchoredSeq, sub_self]
        exact ⟨le_rfl, hbw_nn⟩
    | succ t =>
        have hrel : (anchoredSeq h₀ w₀ η b (t + 1)).ai - h₀ =
            (1 - w₀) * ((anchoredSeq h₀ w₀ η b t).human - h₀) := by
          simp only [anchoredSeq, anchoredStep]
          ring
        rw [hrel]
        have h1mw_nn : 0 ≤ 1 - w₀ := sub_nonneg.mpr hw₀_le
        have h1mw_le : 1 - w₀ ≤ 1 := by linarith
        rcases hbound t with ⟨hlo, hhi⟩
        refine ⟨mul_nonneg h1mw_nn hlo, ?_⟩
        calc (1 - w₀) * ((anchoredSeq h₀ w₀ η b t).human - h₀)
            ≤ 1 * (b / w₀) := mul_le_mul h1mw_le hhi hlo zero_le_one
          _ = b / w₀ := one_mul _
  exact ⟨hclosed, hbound, hcontract, hai⟩

/-- **Pointwise Strict Dominance of Anchoring (`ℝ`-free)**:
for `0 < w₀ ≤ 1`, `0 < η ≤ 1`, and `0 < b`, Kosoy pre-interaction anchoring incurs strictly less
drift than unanchored retraining at every round `t ≥ 2` (and equal drift at `t = 0, 1`). -/
theorem anchored_lt_unanchored_of_ge_two (h₀ : R) {w₀ η b : R}
    (hw₀_pos : 0 < w₀) (hw₀_le : w₀ ≤ 1) (hη_pos : 0 < η) (hη_le : η ≤ 1) (hb : 0 < b) :
    ∀ t : ℕ, 2 ≤ t →
      (anchoredSeq h₀ w₀ η b t).human < (unanchoredSeq h₀ η b t).human := by
  have hprod_pos : 0 < η * w₀ := mul_pos hη_pos hw₀_pos
  have hprod_le : η * w₀ ≤ 1 := by
    calc η * w₀ ≤ 1 * 1 := mul_le_mul hη_le hw₀_le (le_of_lt hw₀_pos) zero_le_one
      _ = 1 := one_mul 1
  have hρ_nn : 0 ≤ 1 - η * w₀ := sub_nonneg.mpr hprod_le
  have hstab := anchored_coadaptation_bounded_stability h₀ hw₀_pos hw₀_le hη_pos hη_le (le_of_lt hb)
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
      have ha2 : (anchoredSeq h₀ w₀ η b 2).human - h₀ = (2 - η * w₀) * (η * b) := by
        have h := hstab.1 2
        have hw₀_ne : w₀ ≠ 0 := ne_of_gt hw₀_pos
        rw [h]
        field_simp [hw₀_ne]
        ring
      have hu2 : (unanchoredSeq h₀ η b 2).human = h₀ + 2 * (η * b) := by
        simpa using unanchoredSeq_human h₀ η b 2
      have hηb : 0 < η * b := mul_pos hη_pos hb
      have hdiff : 0 < (η * w₀) * (η * b) := mul_pos hprod_pos hηb
      linarith
  | succ k hk ih =>
      have ha_step : (anchoredSeq h₀ w₀ η b (k + 1)).human - h₀ =
          (1 - η * w₀) * ((anchoredSeq h₀ w₀ η b k).human - h₀) + η * b := by
        simp only [anchoredSeq, anchoredStep]
        ring
      have hu_step : (unanchoredSeq h₀ η b (k + 1)).human - h₀ =
          ((unanchoredSeq h₀ η b k).human - h₀) + η * b := by
        simp only [unanchoredSeq, unanchoredStep]
        ring
      have hka_nn : 0 ≤ (anchoredSeq h₀ w₀ η b k).human - h₀ := (hstab.2.1 k).1
      have hmul : (1 - η * w₀) * ((anchoredSeq h₀ w₀ η b k).human - h₀) ≤
          (anchoredSeq h₀ w₀ η b k).human - h₀ := by
        have h1 : (1 - η * w₀) * ((anchoredSeq h₀ w₀ η b k).human - h₀) ≤
            1 * ((anchoredSeq h₀ w₀ η b k).human - h₀) :=
          mul_le_mul_of_nonneg_right (by linarith) hka_nn
        linarith
      linarith

end AdditiveBiasAlgebraic

section AdditiveBiasReal

/-- Over `ℝ`, unanchored co-adaptation diverges to `+∞` for ANY `η > 0` and ANY bias `b > 0`. -/
theorem unanchored_coadaptation_tendsto_atTop (h₀ : ℝ) {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    Filter.Tendsto (fun t : ℕ => (unanchoredSeq h₀ η b t).human) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  rcases unanchored_coadaptation_unbounded h₀ hη hb (M - h₀) with ⟨N, hN⟩
  refine ⟨N, fun t ht => ?_⟩
  rw [unanchoredSeq_human]
  have hNt : (N : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have hmul : (N : ℝ) * (η * b) ≤ (t : ℝ) * (η * b) :=
    mul_le_mul_of_nonneg_right hNt (le_of_lt (mul_pos hη hb))
  rw [unanchoredSeq_human] at hN
  linarith

/-- Over `ℝ`, Kosoy pre-interaction anchored co-adaptation converges to the bounded fixed point
`h₀ + b / w₀` for EVERY `0 < w₀ ≤ 1` and `0 < η ≤ 1`. -/
theorem anchored_coadaptation_tendsto (h₀ : ℝ) {w₀ η b : ℝ}
    (hw₀_pos : 0 < w₀) (hw₀_le : w₀ ≤ 1) (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    Filter.Tendsto (fun t : ℕ => (anchoredSeq h₀ w₀ η b t).human)
      Filter.atTop (nhds (h₀ + b / w₀)) := by
  have heq : (fun t : ℕ => (anchoredSeq h₀ w₀ η b t).human) =
      fun t : ℕ => h₀ + (b / w₀) * (1 - (1 - η * w₀) ^ t) := by
    funext t
    have h := anchoredSeq_human_sub h₀ (ne_of_gt hw₀_pos) η b t
    linarith
  rw [heq]
  have hprod_le : η * w₀ ≤ 1 := by
    calc η * w₀ ≤ 1 * 1 := mul_le_mul hη_le hw₀_le (le_of_lt hw₀_pos) zero_le_one
      _ = 1 := one_mul 1
  have hpow : Filter.Tendsto (fun t : ℕ => (1 - η * w₀) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hprod_le)
      (by linarith [mul_pos hη_pos hw₀_pos])
  have hlim : Filter.Tendsto (fun t : ℕ => h₀ + (b / w₀) * (1 - (1 - η * w₀) ^ t))
      Filter.atTop (nhds (h₀ + (b / w₀) * (1 - 0))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow))
  simpa using hlim

end AdditiveBiasReal

/-! #### §2.2 Bounded-Attractor `[0, 1]` Preference-Collapse Co-Adaptation -/

section BoundedCollapseAlgebraic

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- One round of unanchored `[0, 1]` preference-collapse co-adaptation:
1. AI retrains on current human: `a_{t+1} = h_t`.
2. Human is nudged by AI's sycophantic overestimate `(a_{t+1} + 1) / 2`:
   `h_{t+1} = (1 - η) * h_t + η * ((a_{t+1} + 1) / 2)`. -/
def unanchoredCollapseStep (η : R) (st : CoAdaptState R) : CoAdaptState R :=
  let a' := st.human
  let h' := (1 - η) * st.human + η * ((a' + 1) / 2)
  { human := h', ai := a' }

/-- Trajectory of the unanchored `[0, 1]` preference-collapse loop starting from `h₀ = 0`. -/
def unanchoredCollapseSeq (η : R) : ℕ → CoAdaptState R
  | 0 => ⟨0, 0⟩
  | t + 1 => unanchoredCollapseStep η (unanchoredCollapseSeq η t)

/-- One round of Kosoy pre-interaction anchored `[0, 1]` co-adaptation (anchored to `h₀ = 0` with
weight `w₀`):
1. AI anchors retraining: `a_{t+1} = (1 - w₀) * h_t`.
2. Human undergoes the exact same sycophantic overestimate nudge:
   `h_{t+1} = (1 - η) * h_t + η * ((a_{t+1} + 1) / 2)`. -/
def anchoredCollapseStep (w₀ η : R) (st : CoAdaptState R) : CoAdaptState R :=
  let a' := (1 - w₀) * st.human
  let h' := (1 - η) * st.human + η * ((a' + 1) / 2)
  { human := h', ai := a' }

/-- Trajectory of the Kosoy-anchored `[0, 1]` co-adaptation loop starting from `h₀ = 0`. -/
def anchoredCollapseSeq (w₀ η : R) : ℕ → CoAdaptState R
  | 0 => ⟨0, 0⟩
  | t + 1 => anchoredCollapseStep w₀ η (anchoredCollapseSeq w₀ η t)

lemma unanchoredCollapseSeq_human (η : R) :
    ∀ t : ℕ, (unanchoredCollapseSeq η t).human = 1 - (1 - η / 2) ^ t
  | 0 => by simp [unanchoredCollapseSeq]
  | t + 1 => by
      simp only [unanchoredCollapseSeq, unanchoredCollapseStep, unanchoredCollapseSeq_human η t,
        pow_succ]
      ring

/-- **Unanchored `[0, 1]` Co-Adaptation Spiral (`ℝ`-free)**:
starting from pre-interaction `h₀ = 0`, for ANY `0 < η < 2`:
1. Exact closed form: `h_t = 1 - (1 - η / 2) ^ t`.
2. Strictly increasing at every round: `t₁ < t₂ → h_{t₁} < h_{t₂}`. -/
theorem unanchored_coadaptation_spirals {η : R} (hη0 : 0 < η) (hη2 : η < 2) :
    (∀ t : ℕ, (unanchoredCollapseSeq η t).human = 1 - (1 - η / 2) ^ t) ∧
    (∀ t₁ t₂ : ℕ, t₁ < t₂ →
      (unanchoredCollapseSeq η t₁).human < (unanchoredCollapseSeq η t₂).human) := by
  refine ⟨unanchoredCollapseSeq_human η, fun t₁ t₂ hlt => ?_⟩
  rw [unanchoredCollapseSeq_human, unanchoredCollapseSeq_human]
  have h1m_pos : 0 < 1 - η / 2 := by linarith
  have h1m_lt : 1 - η / 2 < 1 := by linarith
  rcases Nat.exists_eq_add_of_lt hlt with ⟨k, rfl⟩
  have hpow_pos : 0 < (1 - η / 2) ^ t₁ := pow_pos h1m_pos t₁
  have hpowk_le : (1 - η / 2) ^ k ≤ 1 := pow_le_one₀ (le_of_lt h1m_pos) (le_of_lt h1m_lt)
  have hpow_step : (1 - η / 2) ^ (k + 1) < 1 := by
    rw [pow_succ]
    calc (1 - η / 2) ^ k * (1 - η / 2) ≤ 1 * (1 - η / 2) :=
          mul_le_mul_of_nonneg_right hpowk_le (le_of_lt h1m_pos)
      _ < 1 := by linarith
  have hpow_lt : (1 - η / 2) ^ (t₁ + k + 1) < (1 - η / 2) ^ t₁ := by
    have hre : t₁ + k + 1 = t₁ + (k + 1) := by omega
    rw [hre, pow_add]
    calc (1 - η / 2) ^ t₁ * (1 - η / 2) ^ (k + 1) < (1 - η / 2) ^ t₁ * 1 :=
          mul_lt_mul_of_pos_left hpow_step hpow_pos
      _ = (1 - η / 2) ^ t₁ := mul_one _
  linarith

lemma anchoredCollapseSeq_human {w₀ : R} (hw : 1 + w₀ ≠ 0) (η : R) :
    ∀ t : ℕ, (anchoredCollapseSeq w₀ η t).human =
      (1 / (1 + w₀)) * (1 - (1 - η * (1 + w₀) / 2) ^ t)
  | 0 => by simp [anchoredCollapseSeq]
  | t + 1 => by
      simp only [anchoredCollapseSeq, anchoredCollapseStep, anchoredCollapseSeq_human hw η t,
        pow_succ]
      field_simp [hw]
      ring

/-- **Kosoy Anchoring Prevents Complete `[0, 1]` Preference Collapse (`ℝ`-free)**:
for `0 < w₀ ≤ 1` and `0 < η ≤ 1`, the anchored sequence stays permanently bounded by
`1 / (1 + w₀) < 1` (leaving a strict safety margin `w₀ / (1 + w₀) > 0` from complete collapse). -/
theorem anchored_collapse_bounded {w₀ η : R}
    (hw₀_pos : 0 < w₀) (hw₀_le : w₀ ≤ 1) (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    (∀ t : ℕ, (anchoredCollapseSeq w₀ η t).human =
      (1 / (1 + w₀)) * (1 - (1 - η * (1 + w₀) / 2) ^ t)) ∧
    (∀ t : ℕ, 0 ≤ (anchoredCollapseSeq w₀ η t).human ∧
      (anchoredCollapseSeq w₀ η t).human ≤ 1 / (1 + w₀)) ∧
    (1 / (1 + w₀) : R) < 1 := by
  have h1pw_pos : 0 < 1 + w₀ := by linarith
  have h1pw_ne : 1 + w₀ ≠ 0 := ne_of_gt h1pw_pos
  have hstep_le : η * (1 + w₀) / 2 ≤ 1 := by
    have hmul : η * (1 + w₀) ≤ 1 * 2 :=
      mul_le_mul hη_le (by linarith) (le_of_lt h1pw_pos) zero_le_one
    linarith
  have hρ_nn : 0 ≤ 1 - η * (1 + w₀) / 2 := sub_nonneg.mpr hstep_le
  have hρ_le : 1 - η * (1 + w₀) / 2 ≤ 1 := by
    have hpos : 0 < η * (1 + w₀) / 2 := div_pos (mul_pos hη_pos h1pw_pos) two_pos
    linarith
  have hclosed := anchoredCollapseSeq_human h1pw_ne η
  refine ⟨hclosed, fun t => ?_, (div_lt_one h1pw_pos).mpr (by linarith)⟩
  rw [hclosed t]
  have hinv_nn : 0 ≤ (1 : R) / (1 + w₀) := div_nonneg zero_le_one (le_of_lt h1pw_pos)
  have hpow_nn : 0 ≤ (1 - η * (1 + w₀) / 2) ^ t := pow_nonneg hρ_nn t
  have hpow_le : (1 - η * (1 + w₀) / 2) ^ t ≤ 1 := pow_le_one₀ hρ_nn hρ_le
  refine ⟨mul_nonneg hinv_nn (sub_nonneg.mpr hpow_le), ?_⟩
  calc (1 / (1 + w₀)) * (1 - (1 - η * (1 + w₀) / 2) ^ t) ≤ (1 / (1 + w₀)) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hinv_nn
    _ = 1 / (1 + w₀) := mul_one _

end BoundedCollapseAlgebraic

section BoundedCollapseReal

/-- Over `ℝ`, even an arbitrarily small per-round sycophancy `0 < η < 2` drives the unanchored
`[0, 1]` loop all the way to complete preference collapse `1`. -/
theorem unanchored_coadaptation_spirals_tendsto {η : ℝ} (hη0 : 0 < η) (hη2 : η < 2) :
    Filter.Tendsto (fun t : ℕ => (unanchoredCollapseSeq η t).human) Filter.atTop (nhds 1) := by
  have heq : (fun t : ℕ => (unanchoredCollapseSeq η t).human) =
      fun t : ℕ => 1 - (1 - η / 2) ^ t :=
    funext (unanchoredCollapseSeq_human η)
  rw [heq]
  have h0 : Filter.Tendsto (fun t : ℕ => (1 - η / 2) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  simpa using tendsto_const_nhds.sub h0

/-- Over `ℝ`, Kosoy pre-interaction anchoring converges to `1 / (1 + w₀) < 1`, strictly avoiding
complete preference collapse. -/
theorem anchored_collapse_tendsto {w₀ η : ℝ}
    (hw₀_pos : 0 < w₀) (hw₀_le : w₀ ≤ 1) (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    Filter.Tendsto (fun t : ℕ => (anchoredCollapseSeq w₀ η t).human)
      Filter.atTop (nhds (1 / (1 + w₀))) := by
  have h1pw_pos : (0 : ℝ) < 1 + w₀ := by linarith
  have heq : (fun t : ℕ => (anchoredCollapseSeq w₀ η t).human) =
      fun t : ℕ => (1 / (1 + w₀)) * (1 - (1 - η * (1 + w₀) / 2) ^ t) :=
    funext (anchoredCollapseSeq_human (ne_of_gt h1pw_pos) η)
  rw [heq]
  have hstep_le : η * (1 + w₀) / 2 ≤ 1 := by
    have hmul : η * (1 + w₀) ≤ 1 * 2 :=
      mul_le_mul hη_le (by linarith) (le_of_lt h1pw_pos) zero_le_one
    linarith
  have h0 : Filter.Tendsto (fun t : ℕ => (1 - η * (1 + w₀) / 2) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hstep_le)
      (by linarith [div_pos (mul_pos hη_pos h1pw_pos) two_pos])
  have hlim : Filter.Tendsto (fun t : ℕ => (1 / (1 + w₀)) * (1 - (1 - η * (1 + w₀) / 2) ^ t))
      Filter.atTop (nhds ((1 / (1 + w₀)) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
  simpa using hlim

end BoundedCollapseReal

end CoAdaptationSpirals

end Rati.Irrationality
