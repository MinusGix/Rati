/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FiniteSample

/-!
# Joint `(θ, ψ)` Parameter Extraction, Confounding Chain Rules, and Multi-Environment Probing

General statistical theory for inferring both reward parameters `θ ∈ Θ` and irrationality /
nuisance parameters `ψ ∈ Ψ` from behavior, and breaking confounding via multi-environment probes:

## Main definitions & results

1. **`ℝ`-free Multi-Environment Channels & Confounding**:
   * `Channel.sliceTheta`, `Channel.marginalizeTheta`: symmetric companions to `slicePsi` /
     `marginalizePsi`.
   * `Channel.piProd`: simultaneous observation across an arbitrary finite family of probe
     environments `{Y i}_{i : ι}`, proved to Blackwell-dominate every single environment
     (`piProd_blackwellDominates_eval`) and achieve joint identifiability whenever the family
     separates every distinct pair (`piProd_identifiable_of_separating`).
   * `Channel.Confounded` & `Channel.not_confounded_of_identifiable`.
2. **Exact Joint `(Θ, Ψ)` Chain Rules & Confounding Bounds (`R := ℝ`)**:
   * `condMutualInfoGivenTheta`: `I(Ψ; Y | Θ) = ∑ θ, μ(θ) * I(Ψ; Y | Θ = θ)`.
   * **`joint_mutualInfo_eq_psi_add_theta_given_psi`**: `I(Θ, Ψ; Y) = I(Ψ; Y) + I(Θ; Y | Ψ)`.
   * **`joint_mutualInfo_eq_theta_add_psi_given_theta`**: `I(Θ, Ψ; Y) = I(Θ; Y) + I(Ψ; Y | Θ)`.
   * **`condMutualInfoThetaPsiGivenY`** (`I(Θ; Ψ | Y)`): proved nonnegative and equal to the exact
     confounding loss **`confounding_chain_rule`**:
     `I(Θ; Y | Ψ) - I(Θ; Y) = I(Θ; Ψ | Y)`.
   * **`confounding_gap_le_entropy_psi`**: unknown `ψ` costs at most `H(Ψ)` nats of information
     about `θ`.
   * **`confounding_gap_eq_zero_of_psi_extracted`**: whenever observations fully extract `ψ`
     (`I(Ψ; Y) = H(Ψ)`), the confounding gap vanishes completely (`I(Θ; Y) = I(Θ; Y | Ψ)`).
   * **`piProd_mutualInfo_ge`**: multi-environment probing monotonically increases mutual
     information (`∀ i, I(Θ; Y_i) ≤ I(Θ; (Y_j)_j)`).
-/

namespace Rati.Learning

section MultiEnvAlgebra

variable {Θ Ψ Y Z R : Type*} [Fintype Y] [Fintype Z]
variable [Field R] [LinearOrder R]

/-- Slice a joint `(θ, ψ)` channel at a fixed reward parameter `θ`. -/
def Channel.sliceTheta (K : Channel (Θ × Ψ) Y R) (θ : Θ) : Channel Ψ Y R where
  kernel ψ := K (θ, ψ)

@[simp]
lemma Channel.sliceTheta_apply (K : Channel (Θ × Ψ) Y R) (θ : Θ) (ψ : Ψ) (y : Y) :
    K.sliceTheta θ ψ y = K (θ, ψ) y := rfl

/-- A joint `(θ, ψ)` channel is reward-confounded if two distinct rewards `θ₁ ≠ θ₂` produce the
identical observation law under (possibly different) bias parameters `ψ₁, ψ₂`. -/
def Channel.Confounded (K : Channel (Θ × Ψ) Y R) : Prop :=
  ∃ (θ₁ θ₂ : Θ) (ψ₁ ψ₂ : Ψ), θ₁ ≠ θ₂ ∧ K (θ₁, ψ₁) = K (θ₂, ψ₂)

lemma Channel.not_confounded_of_identifiable {K : Channel (Θ × Ψ) Y R}
    (hid : K.Identifiable) : ¬ K.Confounded := by
  rintro ⟨θ₁, θ₂, ψ₁, ψ₂, hne, hEq⟩
  exact hne (congrArg Prod.fst (hid hEq))

section Ordered

variable [IsStrictOrderedRing R]

/-- Marginalize a joint `(θ, ψ)` channel over `θ ∼ prior`, yielding the marginal channel on `Ψ`. -/
def Channel.marginalizeTheta [Fintype Θ] (K : Channel (Θ × Ψ) Y R) (prior : ProbDist Θ R) :
    Channel Ψ Y R where
  kernel ψ := prior.bind fun θ => K (θ, ψ)

@[simp]
lemma Channel.marginalizeTheta_apply [Fintype Θ] (K : Channel (Θ × Ψ) Y R) (prior : ProbDist Θ R)
    (ψ : Ψ) (y : Y) :
    K.marginalizeTheta prior ψ y = ∑ θ : Θ, prior θ * K (θ, ψ) y := rfl

/-- Multi-environment independent product channel across a finite family of probe environments
`ι`, observing `y : ∀ i, Y i` simultaneously. -/
def Channel.piProd {ι : Type*} [Fintype ι] [DecidableEq ι] {Yf : ι → Type*}
    [∀ i, Fintype (Yf i)] (Ks : ∀ i : ι, Channel Θ (Yf i) R) : Channel Θ (∀ i, Yf i) R where
  kernel θ :=
    { prob := fun y => ∏ i : ι, Ks i θ (y i)
      nonneg := fun y => Finset.prod_nonneg fun i _ => (Ks i θ).nonneg (y i)
      sum_eq_one := by
        rw [← Fintype.prod_sum]
        exact Finset.prod_eq_one fun i _ => (Ks i θ).sum_eq_one }

@[simp]
lemma Channel.piProd_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {Yf : ι → Type*}
    [∀ i, Fintype (Yf i)] (Ks : ∀ i : ι, Channel Θ (Yf i) R) (θ : Θ) (y : ∀ i, Yf i) :
    Channel.piProd Ks θ y = ∏ i : ι, Ks i θ (y i) := rfl

/-- Observing a multi-environment family `Channel.piProd Ks` Blackwell-dominates observing any
single probe environment `Ks i`. -/
theorem Channel.piProd_blackwellDominates_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Yf : ι → Type*} [∀ i, Fintype (Yf i)]
    (Ks : ∀ i : ι, Channel Θ (Yf i) R) (i₀ : ι) :
    (Channel.piProd Ks).BlackwellDominates (Ks i₀) := by
  classical
  refine ⟨Channel.ofDet (fun y : ∀ i, Yf i => y i₀), ?_⟩
  ext θ y₀
  simp only [Channel.comp_apply, Channel.ofDet_apply, Channel.piProd_apply]
  let e : (∀ i, Yf i) ≃ Yf i₀ × (∀ j : {j : ι // j ≠ i₀}, Yf j.1) :=
    { toFun := fun f => (f i₀, fun j => f j.1)
      invFun := fun pair i => if h : i = i₀ then h ▸ pair.1 else pair.2 ⟨i, h⟩
      left_inv := fun f => by
        funext i
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨v, g⟩ => by
        ext
        · simp
        · rename_i j
          simp [j.2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (v : Yf i₀) (g : ∀ j : {j : ι // j ≠ i₀}, Yf j.1),
      (∏ i : ι, Ks i θ (e.symm (v, g) i)) * (if y₀ = e.symm (v, g) i₀ then 1 else 0) =
        if v = y₀ then Ks i₀ θ y₀ * ∏ j : {j : ι // j ≠ i₀}, Ks j.1 θ (g j) else 0 := by
    intro v g
    have he0 : e.symm (v, g) i₀ = v := by simp [e]
    rw [he0]
    by_cases hv : v = y₀
    · subst hv
      simp only [↓reduceIte, mul_one]
      rw [← Finset.mul_prod_erase Finset.univ (fun i => Ks i θ (e.symm (v, g) i))
        (Finset.mem_univ i₀), he0]
      congr 1
      refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => congrArg Subtype.val h)
        (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi => by simp [e, (Finset.mem_erase.mp hi).1])
    · have hne : y₀ ≠ v := Ne.symm hv
      simp [hv, hne]
  simp_rw [hterm]
  rw [Finset.sum_eq_single y₀]
  · simp only [↓reduceIte, ← Finset.mul_sum, ← Fintype.prod_sum,
      Finset.prod_eq_one (fun (j : {j : ι // j ≠ i₀}) _ => (Ks j.1 θ).sum_eq_one), mul_one]
  · intro v _ hv
    simp [hv]
  · intro h; exact absurd (Finset.mem_univ y₀) h

/-- **Multi-Environment Joint Identifiability**:
If every pair of distinct parameters `θ₁ ≠ θ₂` is separated by at least one probe environment `i`,
then the multi-environment product channel `Channel.piProd Ks` is identifiable. -/
theorem Channel.piProd_identifiable_of_separating {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Yf : ι → Type*} [∀ i, Fintype (Yf i)]
    (Ks : ∀ i : ι, Channel Θ (Yf i) R)
    (hsep : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → ∃ i : ι, Ks i θ₁ ≠ Ks i θ₂) :
    (Channel.piProd Ks).Identifiable := by
  intro θ₁ θ₂ hEq
  by_contra hne
  rcases hsep θ₁ θ₂ hne with ⟨i, hne_i⟩
  rcases Channel.piProd_blackwellDominates_eval Ks i with ⟨G, hG⟩
  apply hne_i
  have h1 : (G.comp (Channel.piProd Ks)) θ₁ = (G.comp (Channel.piProd Ks)) θ₂ := by
    ext y
    simp [Channel.comp_apply, hEq]
  rwa [hG] at h1

/-- Two-environment identifiability: if `K₁` and `K₂` jointly separate every distinct pair,
then `K₁.prod K₂` is identifiable. -/
theorem Channel.prod_identifiable_of_separating
    (K₁ : Channel Θ Y R) (K₂ : Channel Θ Z R)
    (hsep : ∀ θ₁ θ₂ : Θ, θ₁ ≠ θ₂ → K₁ θ₁ ≠ K₁ θ₂ ∨ K₂ θ₁ ≠ K₂ θ₂) :
    (K₁.prod K₂).Identifiable := by
  intro θ₁ θ₂ hEq
  by_contra hne
  rcases hsep θ₁ θ₂ hne with h1 | h2
  · apply h1
    ext y
    have hsum := congrArg (fun d : ProbDist (Y × Z) R => ∑ z : Z, d (y, z)) hEq
    simpa [Channel.prod_apply, ← Finset.mul_sum, (K₂ _).sum_eq_one] using hsum
  · apply h2
    ext z
    have hsum := congrArg (fun d : ProbDist (Y × Z) R => ∑ y : Y, d (y, z)) hEq
    simpa [Channel.prod_apply, ← Finset.sum_mul, (K₁ _).sum_eq_one] using hsum

end Ordered

end MultiEnvAlgebra

/-! ### §2 Joint `(Θ, Ψ)` Chain Rules & Exact Confounding Identity (`R := ℝ`) -/

section ConfoundingTheory

variable {Θ Ψ Y : Type*} [Fintype Θ] [Fintype Ψ] [Fintype Y]

/-- Conditional mutual information about bias `ψ` given known reward `θ`:
`I(Ψ; Y | Θ) = ∑ θ, prior θ * I(Ψ; Y | Θ = θ)`. -/
noncomputable def condMutualInfoGivenTheta (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) : ℝ :=
  ∑ θ : Θ, prior θ * mutualInfo ν (K.sliceTheta θ)

lemma joint_marginal_eq_marginalizePsi (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) :
    K.marginal (prior.prod ν) = (K.marginalizePsi ν).marginal prior := by
  ext y
  simp only [Channel.marginal_apply, ProbDist.prod_apply, Channel.marginalizePsi_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun ψ _ => by ring

lemma joint_marginal_eq_marginalizeTheta (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) :
    K.marginal (prior.prod ν) = (K.marginalizeTheta prior).marginal ν := by
  ext y
  simp only [Channel.marginal_apply, ProbDist.prod_apply, Channel.marginalizeTheta_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun θ _ => by ring

omit [Fintype Ψ] in
lemma slicePsi_marginal_eq_marginalizeTheta (prior : ProbDist Θ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (ψ : Ψ) :
    (K.slicePsi ψ).marginal prior = K.marginalizeTheta prior ψ := by
  ext y
  simp [Channel.marginal_apply, Channel.slicePsi_apply, Channel.marginalizeTheta_apply]

omit [Fintype Θ] in
lemma sliceTheta_marginal_eq_marginalizePsi (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) (θ : Θ) :
    (K.sliceTheta θ).marginal ν = K.marginalizePsi ν θ := by
  ext y
  simp [Channel.marginal_apply, Channel.sliceTheta_apply, Channel.marginalizePsi_apply]

/-- **Joint Mutual Information Chain Rule (Bias-First Form)**:
Under independent `(Θ, Ψ) ∼ prior ⊗ ν`:
`I(Θ, Ψ; Y) = I(Ψ; Y) + I(Θ; Y | Ψ)`. -/
theorem joint_mutualInfo_eq_psi_add_theta_given_psi (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) :
    mutualInfo (prior.prod ν) K =
      mutualInfo ν (K.marginalizeTheta prior) + condMutualInfoGivenPsi prior ν K := by
  set m := K.marginal (prior.prod ν)
  have hm_th : (K.marginalizeTheta prior).marginal ν = m :=
    (joint_marginal_eq_marginalizeTheta prior ν K).symm
  rw [mutualInfo_eq_klDiv_joint_prod, mutualInfo_eq_klDiv_joint_prod]
  unfold condMutualInfoGivenPsi
  simp_rw [mutualInfo_eq_klDiv_joint_prod]
  unfold klDiv
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  -- Rewrite each of the three sums as a triple sum over `(θ, ψ, y)`.
  have hL :
      ∑ θ : Θ, ∑ ψ : Ψ, ∑ y : Y,
        K.joint (prior.prod ν) ((θ, ψ), y) *
          Real.log (K.joint (prior.prod ν) ((θ, ψ), y) / ((prior.prod ν).prod m) ((θ, ψ), y)) =
      ∑ θ : Θ, ∑ ψ : Ψ, ∑ y : Y,
        (prior θ * ν ψ * K (θ, ψ) y) * Real.log (K (θ, ψ) y / m y) := by
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun ψ _ =>
      Finset.sum_congr rfl fun y _ => ?_
    simp only [Channel.joint_apply, ProbDist.prod_apply]
    by_cases hp : prior θ * ν ψ = 0
    · simp [hp]
    · rw [mul_div_mul_left _ _ hp]
  have hR1 :
      ∑ ψ : Ψ, ∑ y : Y,
        (K.marginalizeTheta prior).joint ν (ψ, y) *
          Real.log ((K.marginalizeTheta prior).joint ν (ψ, y) /
            (ν.prod ((K.marginalizeTheta prior).marginal ν)) (ψ, y)) =
      ∑ θ : Θ, ∑ ψ : Ψ, ∑ y : Y,
        (prior θ * ν ψ * K (θ, ψ) y) * Real.log (K.marginalizeTheta prior ψ y / m y) := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Channel.joint_apply, ProbDist.prod_apply, hm_th]
    by_cases hν : ν ψ = 0
    · simp [hν]
    · rw [mul_div_mul_left _ _ hν, Channel.marginalizeTheta_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ _ => by ring
  have hR2 :
      ∑ ψ : Ψ, ν ψ * ∑ x : Θ × Y,
        (K.slicePsi ψ).joint prior x *
          Real.log ((K.slicePsi ψ).joint prior x /
            (prior.prod ((K.slicePsi ψ).marginal prior)) x) =
      ∑ θ : Θ, ∑ ψ : Ψ, ∑ y : Y,
        (prior θ * ν ψ * K (θ, ψ) y) * Real.log (K (θ, ψ) y / K.marginalizeTheta prior ψ y) := by
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun ψ _ =>
      Finset.sum_congr rfl fun y _ => ?_
    simp only [Channel.joint_apply, ProbDist.prod_apply, Channel.slicePsi_apply,
      slicePsi_marginal_eq_marginalizeTheta]
    by_cases hp : prior θ = 0
    · simp [hp]
    · rw [mul_div_mul_left _ _ hp]
      ring
  rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : prior θ * ν ψ * K (θ, ψ) y = 0
  · simp [h0]
  · have hp : prior θ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
    have hν : ν ψ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
    have hk : K (θ, ψ) y ≠ 0 := right_ne_zero_of_mul h0
    have hm_ne : m y ≠ 0 := joint_absCont_marginal (prior.prod ν) K (θ, ψ) y h0
    have hmt_ne : K.marginalizeTheta prior ψ y ≠ 0 := by
      have := joint_absCont_marginal prior (K.slicePsi ψ) θ y (mul_ne_zero hp hk)
      rwa [slicePsi_marginal_eq_marginalizeTheta] at this
    rw [Real.log_div hk hm_ne, Real.log_div hmt_ne hm_ne, Real.log_div hk hmt_ne]
    ring

/-- **Joint Mutual Information Chain Rule (Reward-First Form)**:
Under independent `(Θ, Ψ) ∼ prior ⊗ ν`:
`I(Θ, Ψ; Y) = I(Θ; Y) + I(Ψ; Y | Θ)`. -/
theorem joint_mutualInfo_eq_theta_add_psi_given_theta (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) :
    mutualInfo (prior.prod ν) K =
      mutualInfo prior (K.marginalizePsi ν) + condMutualInfoGivenTheta prior ν K := by
  set m := K.marginal (prior.prod ν)
  have hm_ps : (K.marginalizePsi ν).marginal prior = m :=
    (joint_marginal_eq_marginalizePsi prior ν K).symm
  rw [mutualInfo_eq_klDiv_joint_prod, mutualInfo_eq_klDiv_joint_prod]
  unfold condMutualInfoGivenTheta
  simp_rw [mutualInfo_eq_klDiv_joint_prod]
  unfold klDiv
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hL :
      ∑ θ : Θ, ∑ ψ : Ψ, ∑ y : Y,
        K.joint (prior.prod ν) ((θ, ψ), y) *
          Real.log (K.joint (prior.prod ν) ((θ, ψ), y) / ((prior.prod ν).prod m) ((θ, ψ), y)) =
      ∑ θ : Θ, ∑ ψ : Ψ, ∑ y : Y,
        (prior θ * ν ψ * K (θ, ψ) y) * Real.log (K (θ, ψ) y / m y) := by
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun ψ _ =>
      Finset.sum_congr rfl fun y _ => ?_
    simp only [Channel.joint_apply, ProbDist.prod_apply]
    by_cases hp : prior θ * ν ψ = 0
    · simp [hp]
    · rw [mul_div_mul_left _ _ hp]
  have hR1 :
      ∑ θ : Θ, ∑ y : Y,
        (K.marginalizePsi ν).joint prior (θ, y) *
          Real.log ((K.marginalizePsi ν).joint prior (θ, y) /
            (prior.prod ((K.marginalizePsi ν).marginal prior)) (θ, y)) =
      ∑ θ : Θ, ∑ ψ : Ψ, ∑ y : Y,
        (prior θ * ν ψ * K (θ, ψ) y) * Real.log (K.marginalizePsi ν θ y / m y) := by
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Channel.joint_apply, ProbDist.prod_apply, hm_ps]
    by_cases hp : prior θ = 0
    · simp [hp]
    · rw [mul_div_mul_left _ _ hp, Channel.marginalizePsi_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ψ _ => by ring
  have hR2 :
      ∑ θ : Θ, prior θ * ∑ x : Ψ × Y,
        (K.sliceTheta θ).joint ν x *
          Real.log ((K.sliceTheta θ).joint ν x /
            (ν.prod ((K.sliceTheta θ).marginal ν)) x) =
      ∑ θ : Θ, ∑ ψ : Ψ, ∑ y : Y,
        (prior θ * ν ψ * K (θ, ψ) y) * Real.log (K (θ, ψ) y / K.marginalizePsi ν θ y) := by
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun ψ _ =>
      Finset.sum_congr rfl fun y _ => ?_
    simp only [Channel.joint_apply, ProbDist.prod_apply, Channel.sliceTheta_apply,
      sliceTheta_marginal_eq_marginalizePsi]
    by_cases hν : ν ψ = 0
    · simp [hν]
    · rw [mul_div_mul_left _ _ hν]
      ring
  rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : prior θ * ν ψ * K (θ, ψ) y = 0
  · simp [h0]
  · have hp : prior θ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
    have hν : ν ψ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
    have hk : K (θ, ψ) y ≠ 0 := right_ne_zero_of_mul h0
    have hm_ne : m y ≠ 0 := joint_absCont_marginal (prior.prod ν) K (θ, ψ) y h0
    have hmp_ne : K.marginalizePsi ν θ y ≠ 0 := by
      have := joint_absCont_marginal ν (K.sliceTheta θ) ψ y (mul_ne_zero hν hk)
      rwa [sliceTheta_marginal_eq_marginalizePsi] at this
    rw [Real.log_div hk hm_ne, Real.log_div hmp_ne hm_ne, Real.log_div hk hmp_ne]
    ring

/-- Explaining-away conditional mutual information `I(Θ; Ψ | Y)` induced between reward `θ` and
irrationality `ψ` after conditioning on observation `Y`. -/
noncomputable def condMutualInfoThetaPsiGivenY (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) : ℝ :=
  ∑ y : Y, if hy : 0 < K.marginal (prior.prod ν) y then
    K.marginal (prior.prod ν) y *
      klDiv (K.posterior (prior.prod ν) y hy)
        (((K.marginalizePsi ν).posterior prior y
            (by rwa [← joint_marginal_eq_marginalizePsi])).prod
         ((K.marginalizeTheta prior).posterior ν y
            (by rwa [← joint_marginal_eq_marginalizeTheta])))
  else 0

lemma condMutualInfoThetaPsiGivenY_nonneg (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) :
    0 ≤ condMutualInfoThetaPsiGivenY prior ν K := by
  unfold condMutualInfoThetaPsiGivenY
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs with hy
  · refine mul_nonneg (le_of_lt hy) (klDiv_nonneg fun x hne => ?_)
    simp only [Channel.posterior_apply, ProbDist.prod_apply] at hne ⊢
    have hnum : prior x.1 * ν x.2 * K x y ≠ 0 := fun h => hne (by simp [h])
    have hp : prior x.1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnum)
    have hν : ν x.2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hnum)
    have hk : K x y ≠ 0 := right_ne_zero_of_mul hnum
    have hmp : K.marginalizePsi ν x.1 y ≠ 0 := by
      have := joint_absCont_marginal ν (K.sliceTheta x.1) x.2 y (mul_ne_zero hν hk)
      rwa [sliceTheta_marginal_eq_marginalizePsi] at this
    have hmt : K.marginalizeTheta prior x.2 y ≠ 0 := by
      have := joint_absCont_marginal prior (K.slicePsi x.2) x.1 y (mul_ne_zero hp hk)
      rwa [slicePsi_marginal_eq_marginalizeTheta] at this
    have hm1 : (K.marginalizePsi ν).marginal prior y ≠ 0 := by
      rw [← joint_marginal_eq_marginalizePsi]; exact ne_of_gt hy
    have hm2 : (K.marginalizeTheta prior).marginal ν y ≠ 0 := by
      rw [← joint_marginal_eq_marginalizeTheta]; exact ne_of_gt hy
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hp hmp) hm1)
      (div_ne_zero (mul_ne_zero hν hmt) hm2)
  · exact le_rfl

/-- **Exact Confounding Chain Rule**:
Under independent `(Θ, Ψ) ∼ prior ⊗ ν`, the information about `θ` lost by not knowing the
irrationality parameter `ψ` equals *exactly* the explaining-away mutual information `I(Θ; Ψ | Y)`:
`I(Θ; Y | Ψ) - I(Θ; Y) = I(Θ; Ψ | Y)`. -/
theorem confounding_chain_rule (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) :
    condMutualInfoGivenPsi prior ν K - mutualInfo prior (K.marginalizePsi ν) =
      condMutualInfoThetaPsiGivenY prior ν K := by
  set m := K.marginal (prior.prod ν)
  have hm_ps : (K.marginalizePsi ν).marginal prior = m :=
    (joint_marginal_eq_marginalizePsi prior ν K).symm
  have hm_th : (K.marginalizeTheta prior).marginal ν = m :=
    (joint_marginal_eq_marginalizeTheta prior ν K).symm
  -- Rewrite LHS as triple sum over `(y, θ, ψ)`.
  have hLHS :
      condMutualInfoGivenPsi prior ν K - mutualInfo prior (K.marginalizePsi ν) =
      ∑ y : Y, ∑ θ : Θ, ∑ ψ : Ψ,
        (prior θ * ν ψ * K (θ, ψ) y) *
          (Real.log (K (θ, ψ) y / K.marginalizeTheta prior ψ y) -
            Real.log (K.marginalizePsi ν θ y / m y)) := by
    unfold condMutualInfoGivenPsi
    rw [mutualInfo_eq_klDiv_joint_prod]
    simp_rw [mutualInfo_eq_klDiv_joint_prod]
    unfold klDiv
    rw [Fintype.sum_prod_type]
    have h1 :
        ∑ ψ : Ψ, ν ψ * ∑ x : Θ × Y,
          (K.slicePsi ψ).joint prior x *
            Real.log ((K.slicePsi ψ).joint prior x /
              (prior.prod ((K.slicePsi ψ).marginal prior)) x) =
        ∑ y : Y, ∑ θ : Θ, ∑ ψ : Ψ,
          (prior θ * ν ψ * K (θ, ψ) y) *
            Real.log (K (θ, ψ) y / K.marginalizeTheta prior ψ y) := by
      simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext ψ
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun ψ _ => ?_
      simp only [Channel.joint_apply, ProbDist.prod_apply, Channel.slicePsi_apply,
        slicePsi_marginal_eq_marginalizeTheta]
      by_cases hp : prior θ = 0
      · simp [hp]
      · rw [mul_div_mul_left _ _ hp]; ring
    have h2 :
        ∑ θ : Θ, ∑ y : Y,
          (K.marginalizePsi ν).joint prior (θ, y) *
            Real.log ((K.marginalizePsi ν).joint prior (θ, y) /
              (prior.prod ((K.marginalizePsi ν).marginal prior)) (θ, y)) =
        ∑ y : Y, ∑ θ : Θ, ∑ ψ : Ψ,
          (prior θ * ν ψ * K (θ, ψ) y) * Real.log (K.marginalizePsi ν θ y / m y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun θ _ => ?_
      simp only [Channel.joint_apply, ProbDist.prod_apply, hm_ps]
      by_cases hp : prior θ = 0
      · simp [hp]
      · rw [mul_div_mul_left _ _ hp, Channel.marginalizePsi_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ψ _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ψ _ => by ring
  rw [hLHS]
  unfold condMutualInfoThetaPsiGivenY
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · unfold klDiv
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    simp only [Channel.posterior_apply, ProbDist.prod_apply, hm_ps, hm_th]
    by_cases h0 : prior θ * ν ψ * K (θ, ψ) y = 0
    · simp [h0]
    · have hp : prior θ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
      have hν : ν ψ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
      have hk : K (θ, ψ) y ≠ 0 := right_ne_zero_of_mul h0
      have hm_ne : m y ≠ 0 := ne_of_gt hy
      have hmp : K.marginalizePsi ν θ y ≠ 0 := by
        have := joint_absCont_marginal ν (K.sliceTheta θ) ψ y (mul_ne_zero hν hk)
        rwa [sliceTheta_marginal_eq_marginalizePsi] at this
      have hmt : K.marginalizeTheta prior ψ y ≠ 0 := by
        have := joint_absCont_marginal prior (K.slicePsi ψ) θ y (mul_ne_zero hp hk)
        rwa [slicePsi_marginal_eq_marginalizeTheta] at this
      have hratio :
          ((prior θ * ν ψ * K (θ, ψ) y) / m y) /
            ((prior θ * K.marginalizePsi ν θ y / m y) *
              (ν ψ * K.marginalizeTheta prior ψ y / m y)) =
          (K (θ, ψ) y / K.marginalizeTheta prior ψ y) / (K.marginalizePsi ν θ y / m y) := by
        field_simp [hp, hν, hm_ne, hmp, hmt]
      rw [hratio, Real.log_div (div_ne_zero hk hmt) (div_ne_zero hmp hm_ne)]
      have hmul : m y * (prior θ * ν ψ * K (θ, ψ) y / m y) = prior θ * ν ψ * K (θ, ψ) y :=
        mul_div_cancel₀ _ hm_ne
      rw [← mul_assoc, hmul]
  · have hm0 : m y = 0 := le_antisymm (not_lt.mp hy) (m.nonneg y)
    refine Finset.sum_eq_zero fun θ _ => Finset.sum_eq_zero fun ψ _ => ?_
    have h0 : prior θ * ν ψ * K (θ, ψ) y = 0 := by
      by_contra hne
      exact joint_absCont_marginal (prior.prod ν) K (θ, ψ) y hne hm0
    simp [h0]

/-- **Confounding Upper Bound**:
Not knowing the irrationality parameter `ψ ∼ ν` reduces mutual information about the reward `θ`
by at most `H(Ψ)`:
`I(Θ; Y | Ψ) - I(Θ; Y) ≤ H(Ψ)`. -/
theorem confounding_gap_le_entropy_psi (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ) :
    condMutualInfoGivenPsi prior ν K - mutualInfo prior (K.marginalizePsi ν) ≤ entropy ν := by
  have h1 := joint_mutualInfo_eq_psi_add_theta_given_psi prior ν K
  have h2 := joint_mutualInfo_eq_theta_add_psi_given_theta prior ν K
  have hpsi_nn : 0 ≤ mutualInfo ν (K.marginalizeTheta prior) := mutualInfo_nonneg _ _
  have hcond_le : condMutualInfoGivenTheta prior ν K ≤ entropy ν := by
    unfold condMutualInfoGivenTheta
    calc ∑ θ : Θ, prior θ * mutualInfo ν (K.sliceTheta θ)
        ≤ ∑ θ : Θ, prior θ * entropy ν :=
          Finset.sum_le_sum fun θ _ =>
            mul_le_mul_of_nonneg_left (mutualInfo_le_entropy_prior _ _) (prior.nonneg θ)
      _ = entropy ν := by rw [← Finset.sum_mul, prior.sum_eq_one, one_mul]
  linarith

/-- **Zero-Confounding Extraction Theorem**:
Whenever observations extract the irrationality parameter completely (`I(Ψ; Y) = H(Ψ)`),
marginalizing over unknown `ψ` incurs **zero** information loss on `θ`:
`I(Θ; Y) = I(Θ; Y | Ψ)`. -/
theorem confounding_gap_eq_zero_of_psi_extracted (prior : ProbDist Θ ℝ) (ν : ProbDist Ψ ℝ)
    (K : Channel (Θ × Ψ) Y ℝ)
    (hfull : mutualInfo ν (K.marginalizeTheta prior) = entropy ν) :
    mutualInfo prior (K.marginalizePsi ν) = condMutualInfoGivenPsi prior ν K := by
  have h1 := joint_mutualInfo_eq_psi_add_theta_given_psi prior ν K
  have h2 := joint_mutualInfo_eq_theta_add_psi_given_theta prior ν K
  have hle := mutualInfo_marginalizePsi_le_condMutualInfoGivenPsi prior ν K
  have hcond_le : condMutualInfoGivenTheta prior ν K ≤ entropy ν := by
    unfold condMutualInfoGivenTheta
    calc ∑ θ : Θ, prior θ * mutualInfo ν (K.sliceTheta θ)
        ≤ ∑ θ : Θ, prior θ * entropy ν :=
          Finset.sum_le_sum fun θ _ =>
            mul_le_mul_of_nonneg_left (mutualInfo_le_entropy_prior _ _) (prior.nonneg θ)
      _ = entropy ν := by rw [← Finset.sum_mul, prior.sum_eq_one, one_mul]
  linarith

/-- Multi-environment probing monotonically increases mutual information over every individual
probe environment `i`. -/
theorem piProd_mutualInfo_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Yf : ι → Type*} [∀ i, Fintype (Yf i)]
    (prior : ProbDist Θ ℝ) (Ks : ∀ i : ι, Channel Θ (Yf i) ℝ) (i : ι) :
    mutualInfo prior (Ks i) ≤ mutualInfo prior (Channel.piProd Ks) :=
  mutualInfo_le_of_blackwellDominates prior (Channel.piProd_blackwellDominates_eval Ks i)

end ConfoundingTheory

end Rati.Learning
