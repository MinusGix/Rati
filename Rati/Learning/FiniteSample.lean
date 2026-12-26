/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Information
import Rati.Learning.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Compact

/-!
# Finite-Sample Learning Bounds, Bhattacharyya Rates, and U-Curve Interior Optima

General finite-sample information-theoretic bounds for repeated (`T`-fold i.i.d.) statistical
channels `Channel.iid`, independent of Bellman internals:

## Main definitions & results

1. **`ℝ`-free i.i.d. repetitions (`ProbDist.iid`, `Channel.iid`)**:
   * `ProbDist.iid p T`: `T`-fold independent product distribution on `Fin T → Y`.
   * `Channel.iid K T`: `T`-fold i.i.d. observation channel.
   * `Channel.iid_blackwellDominates_of_le`: monotonicity in sample size `T₁ ≤ T₂` via
     Blackwell projection garbling (`mutualInfo_iid_mono`).
2. **Product Subadditivity & Pairwise KL Bounds**:
   * `mutualInfo_prod_le_add`: for any conditionally independent product channel `K₁.prod K₂`,
     `I(Θ; Y₁, Y₂) ≤ I(Θ; Y₁) + I(Θ; Y₂)` (with exact gap `D_KL(P_{Y₁,Y₂} ‖ P_{Y₁} ⊗ P_{Y₂})`).
   * `mutualInfo_iid_le_mul`: `I(Θ; Y^T) ≤ T * I(Θ; Y)`.
   * `klDiv_iid`: exact KL additivity `D_KL(p^{\otimes T} ‖ q^{\otimes T}) = T * D_KL(p ‖ q)`.
   * `mutualInfo_le_pairwise_kl`: `I(Θ; Y) ≤ ∑_{θ₁, θ₂} μ(θ₁) μ(θ₂) D_KL(K(θ₁) ‖ K(θ₂))`.
3. **Bhattacharyya Coefficient & Exponential Finite-`T` Lower Bound**:
   * `bhattacharyya p q := ∑ y, √(p y * q y)`, proved in `[0, 1]`, strictly `< 1` iff `p ≠ q`
     (`bhattacharyya_lt_one_of_ne`), and multiplicative (`bhattacharyya_iid`).
   * `condEntropy_bool_bound` gives the sharp coefficient for a binary prior, with equality
     exactly when each output determines the input or gives a fair posterior.
   * `mutualInfo_iid_bool_uniform_bound` gives `log 2 * (1 - BC^T) ≤ I(Θ; Y^T)`.
     The information tends to `log 2` whenever `K false ≠ K true`.
4. **General U-Curve / Interior Optimum Existence Theorem (`exists_interior_max_of_vanish_ends`)**:
   * Any continuous `f : ℝ → ℝ` with `f 0 = 0`, `f(β) → 0` as `β → ∞`, and `∃ β₀ > 0, f β₀ > 0`
     attains a strictly positive global maximum `β* ∈ (0, ∞)`.
   * Instantiated on the 2-hypothesis Boltzmann-Bernoulli channel (`boltz_iid_u_curve`),
     formally explaining the U-shaped finite-`T` log-loss curves in Chan–Critch–Dragan Figs. 3–4.
-/

namespace Rati.Learning

open Filter Topology

section IIDDefs

variable {Θ Y R : Type*} [Fintype Y] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `T`-fold independent product distribution `p^{\otimes T}` on `Fin T → Y`. -/
def ProbDist.iid (p : ProbDist Y R) (T : ℕ) : ProbDist (Fin T → Y) R where
  prob ξ := ∏ t : Fin T, p (ξ t)
  nonneg ξ := Finset.prod_nonneg fun t _ => p.nonneg (ξ t)
  sum_eq_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ => p.sum_eq_one

@[simp]
lemma ProbDist.iid_apply (p : ProbDist Y R) (T : ℕ) (ξ : Fin T → Y) :
    p.iid T ξ = ∏ t : Fin T, p (ξ t) := rfl

/-- `T`-fold conditionally i.i.d. observation channel `K^{\otimes T}`. -/
def Channel.iid (K : Channel Θ Y R) (T : ℕ) : Channel Θ (Fin T → Y) R where
  kernel θ := (K θ).iid T

@[simp]
lemma Channel.iid_apply (K : Channel Θ Y R) (T : ℕ) (θ : Θ) (ξ : Fin T → Y) :
    K.iid T θ ξ = ∏ t : Fin T, K θ (ξ t) := rfl

/-- Pushforward of `p.iid (T + 1)` along `Fin.init` (dropping the last sample) is `p.iid T`. -/
lemma ProbDist.iid_succ_map_init [DecidableEq Y] (p : ProbDist Y R) (T : ℕ) :
    (p.iid (T + 1)).map (fun ξ : Fin (T + 1) → Y => fun t : Fin T => ξ t.castSucc) = p.iid T := by
  ext η
  simp only [ProbDist.map_apply, ProbDist.iid_apply]
  let e : (Fin (T + 1) → Y) ≃ (Fin T → Y) × Y :=
    { toFun := fun ξ => (fun t => ξ t.castSucc, ξ (Fin.last T))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun ξ => by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun ⟨ξ, y⟩ => by
        ext
        · simp
        · simp }
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (ξ : Fin T → Y) (y : Y),
      (if (fun t : Fin T => e.symm (ξ, y) t.castSucc) = η then
          ∏ t : Fin (T + 1), p (e.symm (ξ, y) t)
        else 0) =
      if ξ = η then (∏ t : Fin T, p (ξ t)) * p y else 0 := by
    intro ξ y
    have hinit : (fun t : Fin T => e.symm (ξ, y) t.castSucc) = ξ := by
      funext t; simp [e]
    rw [hinit]
    split_ifs
    · rw [Fin.prod_univ_castSucc]
      simp [e]
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_eq_single η]
  · simp only [↓reduceIte, ← Finset.mul_sum, p.sum_eq_one, mul_one]
  · intro ξ _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ η) h

/-- Observing `T + 1` i.i.d. samples Blackwell-dominates observing `T` samples. -/
theorem Channel.iid_succ_blackwellDominates (K : Channel Θ Y R) (T : ℕ) :
    (K.iid (T + 1)).BlackwellDominates (K.iid T) := by
  classical
  refine ⟨Channel.ofDet (fun ξ : Fin (T + 1) → Y => fun t : Fin T => ξ t.castSucc), ?_⟩
  ext θ η
  have hmap := congrArg (fun d => d η) ((K θ).iid_succ_map_init T)
  simpa [Channel.comp_apply, Channel.ofDet_apply, ProbDist.map_apply, eq_comm] using hmap

/-- Monotonicity of Blackwell dominance in i.i.d. sample size `T₁ ≤ T₂`. -/
theorem Channel.iid_blackwellDominates_of_le (K : Channel Θ Y R) {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    (K.iid T₂).BlackwellDominates (K.iid T₁) := by
  induction h with
  | refl => exact Channel.BlackwellDominates.refl _
  | step _ ih => exact (K.iid_succ_blackwellDominates _).trans ih

end IIDDefs

/-! ### §2 Product Subadditivity, KL Additivity, and Pairwise KL Bounds -/

section SubadditivityAndKL

variable {Θ Y Z : Type*} [Fintype Θ] [Fintype Y] [Fintype Z]

/-- Monotonicity of mutual information in i.i.d. sample size `T₁ ≤ T₂`. -/
theorem mutualInfo_iid_mono (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ)
    {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    mutualInfo prior (K.iid T₁) ≤ mutualInfo prior (K.iid T₂) :=
  mutualInfo_le_of_blackwellDominates prior (K.iid_blackwellDominates_of_le h)

/-- Mutual information is invariant under a bijection on the observation alphabet. -/
theorem mutualInfo_equiv (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (e : Y ≃ Z) :
    mutualInfo prior ⟨fun θ =>
      { prob := fun z => K θ (e.symm z)
        nonneg := fun z => (K θ).nonneg (e.symm z)
        sum_eq_one := by
          rw [Equiv.sum_comp e.symm (K θ).prob]
          exact (K θ).sum_eq_one }⟩ = mutualInfo prior K := by
  classical
  let K' : Channel Θ Z ℝ :=
    ⟨fun θ =>
      { prob := fun z => K θ (e.symm z)
        nonneg := fun z => (K θ).nonneg (e.symm z)
        sum_eq_one := by
          rw [Equiv.sum_comp e.symm (K θ).prob]
          exact (K θ).sum_eq_one }⟩
  have h1 : K.BlackwellDominates K' := by
    refine ⟨Channel.ofDet e, ?_⟩
    ext θ z
    simp only [Channel.comp_apply, Channel.ofDet_apply, K']
    rw [Finset.sum_eq_single (e.symm z)]
    · simp
    · intro y _ hy
      have hne : z ≠ e y := fun h => hy ((e.eq_symm_apply).mpr h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : K'.BlackwellDominates K := by
    refine ⟨Channel.ofDet e.symm, ?_⟩
    ext θ y
    simp only [Channel.comp_apply, Channel.ofDet_apply, K']
    rw [Finset.sum_eq_single (e y)]
    · simp
    · intro z _ hz
      have hne : y ≠ e.symm z := fun h => hz ((e.symm_apply_eq).mp h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact le_antisymm (mutualInfo_le_of_blackwellDominates prior h1)
    (mutualInfo_le_of_blackwellDominates prior h2)

/-- **Product Channel Subadditivity**:
For any conditionally independent channels `K₁ : Θ → Δ(Y)` and `K₂ : Θ → Δ(Z)`,
`I(Θ; Y, Z) ≤ I(Θ; Y) + I(Θ; Z)`. -/
theorem mutualInfo_prod_le_add (prior : ProbDist Θ ℝ)
    (K₁ : Channel Θ Y ℝ) (K₂ : Channel Θ Z ℝ) :
    mutualInfo prior (K₁.prod K₂) ≤ mutualInfo prior K₁ + mutualInfo prior K₂ := by
  set m₁ := K₁.marginal prior
  set m₂ := K₂.marginal prior
  set m₁₂ := (K₁.prod K₂).marginal prior
  have hmarg_ac : AbsCont m₁₂ (m₁.prod m₂) := by
    intro yz hne
    have hnot : ¬ ∀ θ : Θ, prior θ * (K₁ θ yz.1 * K₂ θ yz.2) = 0 := by
      intro hall
      exact hne (by simp [m₁₂, Channel.marginal_apply, hall])
    push Not at hnot
    rcases hnot with ⟨θ, hθ⟩
    have h1 : prior θ * K₁ θ yz.1 ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul hθ) (left_ne_zero_of_mul (right_ne_zero_of_mul hθ))
    have h2 : prior θ * K₂ θ yz.2 ≠ 0 :=
      mul_ne_zero (left_ne_zero_of_mul hθ) (right_ne_zero_of_mul (right_ne_zero_of_mul hθ))
    exact mul_ne_zero (joint_absCont_marginal prior K₁ θ yz.1 h1)
      (joint_absCont_marginal prior K₂ θ yz.2 h2)
  have hkl_nn : 0 ≤ klDiv m₁₂ (m₁.prod m₂) := klDiv_nonneg hmarg_ac
  -- Exact identity: `I(Θ; Y) + I(Θ; Z) - I(Θ; Y, Z) = D_KL(m₁₂ ‖ m₁ ⊗ m₂)`.
  have hdiff :
      mutualInfo prior K₁ + mutualInfo prior K₂ - mutualInfo prior (K₁.prod K₂) =
        klDiv m₁₂ (m₁.prod m₂) := by
    rw [mutualInfo_eq_klDiv_joint_prod, mutualInfo_eq_klDiv_joint_prod,
      mutualInfo_eq_klDiv_joint_prod]
    unfold klDiv
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    -- Lift `K₁` sum and `K₂` sum to triple sums over `(θ, y, z)`.
    have h1_lift :
        ∑ θ : Θ, ∑ y : Y,
          (K₁.joint prior (θ, y)) * Real.log (K₁.joint prior (θ, y) / (prior.prod m₁) (θ, y)) =
        ∑ θ : Θ, ∑ y : Y, ∑ z : Z,
          (prior θ * K₁ θ y * K₂ θ z) * Real.log (K₁ θ y / m₁ y) := by
      refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun y _ => ?_
      have hr : ∑ z : Z, (prior θ * K₁ θ y * K₂ θ z) * Real.log (K₁ θ y / m₁ y) =
          (prior θ * K₁ θ y) * Real.log (K₁ θ y / m₁ y) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, (K₂ θ).sum_eq_one, mul_one]
      rw [hr]
      simp only [Channel.joint_apply, ProbDist.prod_apply]
      by_cases hp : prior θ = 0
      · simp [hp]
      · rw [mul_div_mul_left _ _ hp]
    have h2_lift :
        ∑ θ : Θ, ∑ z : Z,
          (K₂.joint prior (θ, z)) * Real.log (K₂.joint prior (θ, z) / (prior.prod m₂) (θ, z)) =
        ∑ θ : Θ, ∑ y : Y, ∑ z : Z,
          (prior θ * K₁ θ y * K₂ θ z) * Real.log (K₂ θ z / m₂ z) := by
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hr : ∑ y : Y, (prior θ * K₁ θ y * K₂ θ z) * Real.log (K₂ θ z / m₂ z) =
          (prior θ * K₂ θ z) * Real.log (K₂ θ z / m₂ z) := by
        have hrew : ∀ y : Y, (prior θ * K₁ θ y * K₂ θ z) * Real.log (K₂ θ z / m₂ z) =
            K₁ θ y * ((prior θ * K₂ θ z) * Real.log (K₂ θ z / m₂ z)) := fun y => by ring
        simp_rw [hrew, ← Finset.sum_mul, (K₁ θ).sum_eq_one, one_mul]
      rw [hr]
      simp only [Channel.joint_apply, ProbDist.prod_apply]
      by_cases hp : prior θ = 0
      · simp [hp]
      · rw [mul_div_mul_left _ _ hp]
    have h12_lift :
        ∑ θ : Θ, ∑ yz : Y × Z,
          ((K₁.prod K₂).joint prior (θ, yz)) *
            Real.log (((K₁.prod K₂).joint prior (θ, yz)) / (prior.prod m₁₂) (θ, yz)) =
        ∑ θ : Θ, ∑ y : Y, ∑ z : Z,
          (prior θ * K₁ θ y * K₂ θ z) * Real.log ((K₁ θ y * K₂ θ z) / m₁₂ (y, z)) := by
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      simp only [Channel.joint_apply, Channel.prod_apply, ProbDist.prod_apply]
      by_cases hp : prior θ = 0
      · simp [hp]
      · rw [mul_div_mul_left _ _ hp]
        ring
    have hkl_lift :
        ∑ y : Y, ∑ z : Z, m₁₂ (y, z) * Real.log (m₁₂ (y, z) / (m₁.prod m₂) (y, z)) =
        ∑ θ : Θ, ∑ y : Y, ∑ z : Z,
          (prior θ * K₁ θ y * K₂ θ z) * Real.log (m₁₂ (y, z) / (m₁ y * m₂ z)) := by
      conv_rhs =>
        rw [Finset.sum_comm]
        arg 2; ext y
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      simp only [m₁₂, Channel.marginal_apply, Channel.prod_apply, ProbDist.prod_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ _ => by ring
    rw [h1_lift, h2_lift, h12_lift, hkl_lift, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h0 : prior θ * K₁ θ y * K₂ θ z = 0
    · simp [h0]
    · have hp : prior θ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h0)
      have hk1 : K₁ θ y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
      have hk2 : K₂ θ z ≠ 0 := right_ne_zero_of_mul h0
      have hm1 : m₁ y ≠ 0 := joint_absCont_marginal prior K₁ θ y (mul_ne_zero hp hk1)
      have hm2 : m₂ z ≠ 0 := joint_absCont_marginal prior K₂ θ z (mul_ne_zero hp hk2)
      have hm12 : m₁₂ (y, z) ≠ 0 :=
        joint_absCont_marginal prior (K₁.prod K₂) θ (y, z) (mul_ne_zero hp (mul_ne_zero hk1 hk2))
      rw [Real.log_div hk1 hm1, Real.log_div hk2 hm2,
        Real.log_div (mul_ne_zero hk1 hk2) hm12, Real.log_mul hk1 hk2,
        Real.log_div hm12 (mul_ne_zero hm1 hm2), Real.log_mul hm1 hm2]
      ring
  linarith

/-- **Finite-Sample Subadditivity**:
`T` i.i.d. observations carry at most `T` times the mutual information of a single observation:
`I(Θ; Y^T) ≤ T * I(Θ; Y)`. -/
theorem mutualInfo_iid_le_mul (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    ∀ T : ℕ, mutualInfo prior (K.iid T) ≤ (T : ℝ) * mutualInfo prior K
  | 0 => by
      have hle : mutualInfo prior (K.iid 0) ≤ Real.log (Fintype.card (Fin 0 → Y)) :=
        le_trans (mutualInfo_le_entropy_marginal prior _) (entropy_le_log_card _)
      simp only [Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one, Real.log_one,
        Nat.cast_zero, zero_mul] at hle ⊢
      exact hle
  | T + 1 => by
      let e : (Y × (Fin T → Y)) ≃ (Fin (T + 1) → Y) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun ξ => (ξ 0, fun t => ξ t.succ)
          left_inv := fun ⟨y, r⟩ => by
            ext
            · simp
            · simp
          right_inv := fun ξ => by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j; simp }
      have heq : K.iid (T + 1) =
          ⟨fun θ =>
            { prob := fun ξ => (K.prod (K.iid T)) θ (e.symm ξ)
              nonneg := fun ξ => ((K.prod (K.iid T)) θ).nonneg (e.symm ξ)
              sum_eq_one := by
                rw [Equiv.sum_comp e.symm ((K.prod (K.iid T)) θ).prob]
                exact ((K.prod (K.iid T)) θ).sum_eq_one }⟩ := by
        ext θ ξ
        simp only [Channel.iid_apply, Channel.prod_apply, e, Equiv.coe_fn_symm_mk]
        exact Fin.prod_univ_succ (fun t => K θ (ξ t))
      have hinv : mutualInfo prior (K.iid (T + 1)) = mutualInfo prior (K.prod (K.iid T)) := by
        rw [heq]
        exact mutualInfo_equiv prior (K.prod (K.iid T)) e
      rw [hinv]
      have hsub := mutualInfo_prod_le_add prior K (K.iid T)
      have hih := mutualInfo_iid_le_mul prior K T
      push_cast
      linarith

/-- **Exact KL Additivity for i.i.d. distributions**:
`D_KL(p^{\otimes T} ‖ q^{\otimes T}) = T * D_KL(p ‖ q)` under `AbsCont p q`. -/
theorem klDiv_iid {p q : ProbDist Y ℝ} (hac : AbsCont p q) (T : ℕ) :
    klDiv (p.iid T) (q.iid T) = (T : ℝ) * klDiv p q := by
  unfold klDiv
  have hterm : ∀ ξ : Fin T → Y,
      p.iid T ξ * Real.log (p.iid T ξ / q.iid T ξ) =
        ∑ t : Fin T, (∏ s : Fin T, p (ξ s)) * Real.log (p (ξ t) / q (ξ t)) := by
    intro ξ
    by_cases h0 : p.iid T ξ = 0
    · simp only [ProbDist.iid_apply] at h0 ⊢
      rw [h0, zero_mul]
      symm
      exact Finset.sum_eq_zero fun _ _ => by simp
    · simp only [ProbDist.iid_apply] at h0 ⊢
      have hall : ∀ t : Fin T, p (ξ t) ≠ 0 := fun t ht =>
        h0 (Finset.prod_eq_zero (Finset.mem_univ t) ht)
      rw [← Finset.prod_div_distrib, Real.log_prod (fun t _ =>
        div_ne_zero (hall t) (hac (ξ t) (hall t))), Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcoord : ∀ t : Fin T,
      ∑ ξ : Fin T → Y, (∏ s : Fin T, p (ξ s)) * Real.log (p (ξ t) / q (ξ t)) =
        ∑ y : Y, p y * Real.log (p y / q y) := by
    intro t
    let e : (Fin T → Y) ≃ Y × ({s : Fin T // s ≠ t} → Y) :=
      { toFun := fun ξ => (ξ t, fun s => ξ s.1)
        invFun := fun pair s => if h : s = t then pair.1 else pair.2 ⟨s, h⟩
        left_inv := fun ξ => by
          funext s
          by_cases h : s = t
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨y, f⟩ => by
          ext
          · simp
          · rename_i s
            simp [s.2] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hprod : ∀ f : {s : Fin T // s ≠ t} → Y,
        (∏ s : Fin T, p (e.symm (y, f) s)) * Real.log (p (e.symm (y, f) t) / q (e.symm (y, f) t)) =
        (∏ s : {s : Fin T // s ≠ t}, p (f s)) * (p y * Real.log (p y / q y)) := by
      intro f
      have het : e.symm (y, f) t = y := by simp [e]
      rw [het]
      have hsplit : ∏ s : Fin T, p (e.symm (y, f) s) =
          p y * ∏ s : {s : Fin T // s ≠ t}, p (f s) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun s => p (e.symm (y, f) s)) (Finset.mem_univ t)]
        rw [het]
        congr 1
        refine Finset.prod_bij (fun s hs => ⟨s, (Finset.mem_erase.mp hs).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun s₁ _ s₂ _ h => congrArg Subtype.val h)
          (fun s _ => ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
          (fun s hs => by simp [e, (Finset.mem_erase.mp hs).1])
      rw [hsplit]
      ring
    simp_rw [hprod, ← Finset.sum_mul, ← Fintype.prod_sum,
      Finset.prod_eq_one (fun _ _ => p.sum_eq_one), one_mul]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Pairwise KL Upper Bound on Mutual Information**:
`I(Θ; Y) ≤ ∑ θ₁, ∑ θ₂, prior θ₁ * prior θ₂ * D_KL(K θ₁ ‖ K θ₂)`. -/
theorem mutualInfo_le_pairwise_kl (prior : ProbDist Θ ℝ) (K : Channel Θ Y ℝ)
    (hac : ∀ θ₁ θ₂, AbsCont (K θ₁) (K θ₂)) :
    mutualInfo prior K ≤
      ∑ θ₁ : Θ, ∑ θ₂ : Θ, prior θ₁ * prior θ₂ * klDiv (K θ₁) (K θ₂) := by
  rw [mutualInfo_eq_klDiv_joint_prod]
  unfold klDiv
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun θ₁ _ => ?_
  have hterm : ∀ y : Y,
      K.joint prior (θ₁, y) *
          Real.log (K.joint prior (θ₁, y) / (prior.prod (K.marginal prior)) (θ₁, y)) ≤
        ∑ θ₂ : Θ, prior θ₁ * prior θ₂ * (K θ₁ y * Real.log (K θ₁ y / K θ₂ y)) := by
    intro y
    by_cases hp1 : prior θ₁ = 0
    · simp [hp1]
    · simp only [Channel.joint_apply, ProbDist.prod_apply, mul_div_mul_left _ _ hp1]
      have hA : prior θ₁ * K θ₁ y = ∑ θ₂ : Θ, prior θ₁ * prior θ₂ * K θ₁ y := by
        have hrew : ∀ θ₂ : Θ, prior θ₁ * prior θ₂ * K θ₁ y = prior θ₂ * (prior θ₁ * K θ₁ y) :=
          fun _ => by ring
        simp_rw [hrew, ← Finset.sum_mul, prior.sum_eq_one, one_mul]
      have hB : prior θ₁ * K.marginal prior y = ∑ θ₂ : Θ, prior θ₁ * prior θ₂ * K θ₂ y := by
        simp only [Channel.marginal_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ₂ _ => by ring
      have hdiv : K θ₁ y / K.marginal prior y =
          (prior θ₁ * K θ₁ y) / (prior θ₁ * K.marginal prior y) :=
        (mul_div_mul_left _ _ hp1).symm
      rw [hdiv, hA, hB]
      calc (∑ θ₂ : Θ, prior θ₁ * prior θ₂ * K θ₁ y) *
            Real.log ((∑ θ₂ : Θ, prior θ₁ * prior θ₂ * K θ₁ y) /
              (∑ θ₂ : Θ, prior θ₁ * prior θ₂ * K θ₂ y))
          ≤ ∑ θ₂ : Θ, (prior θ₁ * prior θ₂ * K θ₁ y) *
              Real.log ((prior θ₁ * prior θ₂ * K θ₁ y) / (prior θ₁ * prior θ₂ * K θ₂ y)) := by
            refine log_sum_ineq Finset.univ
              (fun θ₂ => prior θ₁ * prior θ₂ * K θ₁ y)
              (fun θ₂ => prior θ₁ * prior θ₂ * K θ₂ y)
              (fun θ₂ _ => mul_nonneg (mul_nonneg (prior.nonneg θ₁) (prior.nonneg θ₂))
                ((K θ₁).nonneg y))
              (fun θ₂ _ => mul_nonneg (mul_nonneg (prior.nonneg θ₁) (prior.nonneg θ₂))
                ((K θ₂).nonneg y))
              (fun θ₂ _ hne => mul_ne_zero (left_ne_zero_of_mul hne)
                (hac θ₁ θ₂ y (right_ne_zero_of_mul hne)))
        _ = ∑ θ₂ : Θ, prior θ₁ * prior θ₂ * (K θ₁ y * Real.log (K θ₁ y / K θ₂ y)) := by
            refine Finset.sum_congr rfl fun θ₂ _ => ?_
            by_cases h12 : prior θ₁ * prior θ₂ = 0
            · simp [h12]
            · rw [mul_div_mul_left _ _ h12, mul_assoc]
  calc ∑ y : Y, K.joint prior (θ₁, y) *
          Real.log (K.joint prior (θ₁, y) / (prior.prod (K.marginal prior)) (θ₁, y))
      ≤ ∑ y : Y, ∑ θ₂ : Θ, prior θ₁ * prior θ₂ * (K θ₁ y * Real.log (K θ₁ y / K θ₂ y)) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = ∑ θ₂ : Θ, prior θ₁ * prior θ₂ * ∑ y : Y, K θ₁ y * Real.log (K θ₁ y / K θ₂ y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun θ₂ _ => (Finset.mul_sum _ _ _).symm

end SubadditivityAndKL

/-! ### §3 Bhattacharyya Coefficient & Exponential Finite-`T` Lower Bound -/

section Bhattacharyya

variable {Y : Type*} [Fintype Y]

/-- Bhattacharyya coefficient (fidelity) `BC(p, q) = ∑ y, √(p y * q y)`. -/
noncomputable def bhattacharyya (p q : ProbDist Y ℝ) : ℝ :=
  ∑ y : Y, Real.sqrt (p y * q y)

lemma bhattacharyya_nonneg (p q : ProbDist Y ℝ) : 0 ≤ bhattacharyya p q :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- Exact Hellinger identity: `∑ (√(p y) - √(q y))^2 = 2 - 2 * BC(p, q)`. -/
lemma sum_sq_sqrt_sub_eq (p q : ProbDist Y ℝ) :
    ∑ y : Y, (Real.sqrt (p y) - Real.sqrt (q y)) ^ 2 = 2 - 2 * bhattacharyya p q := by
  unfold bhattacharyya
  have hterm : ∀ y : Y,
      (Real.sqrt (p y) - Real.sqrt (q y)) ^ 2 = p y + q y - 2 * Real.sqrt (p y * q y) := by
    intro y
    rw [sub_sq, Real.sq_sqrt (p.nonneg y), Real.sq_sqrt (q.nonneg y),
      Real.sqrt_mul (p.nonneg y)]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    p.sum_eq_one, q.sum_eq_one]
  ring

lemma bhattacharyya_le_one (p q : ProbDist Y ℝ) : bhattacharyya p q ≤ 1 := by
  have hnn : 0 ≤ ∑ y : Y, (Real.sqrt (p y) - Real.sqrt (q y)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_sq_sqrt_sub_eq] at hnn
  linarith

/-- Distinct distributions have strictly sub-unit Bhattacharyya coefficient `BC(p, q) < 1`. -/
lemma bhattacharyya_lt_one_of_ne {p q : ProbDist Y ℝ} (hne : p ≠ q) :
    bhattacharyya p q < 1 := by
  have hex : ∃ y : Y, p y ≠ q y := by
    by_contra hall
    push Not at hall
    exact hne (ProbDist.ext (funext hall))
  rcases hex with ⟨y₀, hy₀⟩
  have hsq_pos : 0 < (Real.sqrt (p y₀) - Real.sqrt (q y₀)) ^ 2 := by
    have hne_sq : Real.sqrt (p y₀) ≠ Real.sqrt (q y₀) := fun h =>
      hy₀ ((Real.sqrt_inj (p.nonneg y₀) (q.nonneg y₀)).mp h)
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne_sq)
  have hsum_pos : 0 < ∑ y : Y, (Real.sqrt (p y) - Real.sqrt (q y)) ^ 2 :=
    lt_of_lt_of_le hsq_pos
      (Finset.single_le_sum (f := fun y => (Real.sqrt (p y) - Real.sqrt (q y)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ y₀))
  rw [sum_sq_sqrt_sub_eq] at hsum_pos
  linarith

/-- Multiplicativity of the Bhattacharyya coefficient under i.i.d. repetitions:
`BC(p^{\otimes T}, q^{\otimes T}) = BC(p, q)^T`. -/
theorem bhattacharyya_iid (p q : ProbDist Y ℝ) (T : ℕ) :
    bhattacharyya (p.iid T) (q.iid T) = (bhattacharyya p q) ^ T := by
  unfold bhattacharyya
  have hterm : ∀ ξ : Fin T → Y,
      Real.sqrt (p.iid T ξ * q.iid T ξ) = ∏ t : Fin T, Real.sqrt (p (ξ t) * q (ξ t)) := by
    intro ξ
    simp only [ProbDist.iid_apply, ← Finset.prod_mul_distrib]
    exact Real.sqrt_prod Finset.univ (fun t _ => mul_nonneg (p.nonneg (ξ t)) (q.nonneg (ξ t)))
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin T) (y : Y) => Real.sqrt (p y * q y))]
  simp

/-- Preserve the elementary version for uses where the scale is immaterial. -/
lemma binary_entropy_le_two_sqrt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.negMulLog t + Real.negMulLog (1 - t) ≤ 2 * Real.sqrt (t * (1 - t)) := by
  rw [← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hi : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (binary_entropy_le_log_two_sqrt ht0 ht1).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hi]) (Real.sqrt_nonneg _))

open Real in
private lemma binary_cell_entropy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -(a * log (a / (a + b)) + b * log (b / (a + b))) =
      negMulLog a + negMulLog b - negMulLog (a + b) := by
  rcases ha.eq_or_lt with h|p
  · simp [← h]
  rcases hb.eq_or_lt with h|q
  · simp [← h]
  rw [log_div p.ne' (add_pos p q).ne',log_div q.ne' (add_pos p q).ne']
  unfold negMulLog
  ring

open Real in
/-- Use the joint masses at each output directly, even when both vanish. -/
theorem condEntropy_bool_sum (prior : ProbDist Bool ℝ) (K : Channel Bool Y ℝ) :
    condEntropy prior K = ∑ y,
      let a := prior false * K false y
      let b := prior true * K true y
      negMulLog a + negMulLog b - negMulLog (a + b) := by
  rw [condEntropy,Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool,add_comm,Channel.marginal_apply,Fintype.sum_bool,
    add_comm (prior true * K true y)]
  exact binary_cell_entropy (mul_nonneg (prior.nonneg _) ((K false).nonneg y))
    (mul_nonneg (prior.nonneg _) ((K true).nonneg y))

open Real in
/-- For a binary prior the exact coefficient is 2 log(2) times the
geometric mean of the prior weights. Equality requires every output
to determine the bit or give equal posterior weights. -/
theorem condEntropy_bool_bound (prior : ProbDist Bool ℝ) (K : Channel Bool Y ℝ) :
    let cap := 2 * log 2 * √(prior false * prior true) * bhattacharyya (K false) (K true)
    condEntropy prior K ≤ cap ∧ (condEntropy prior K = cap ↔ ∀ y,
      prior false * K false y = 0 ∨ prior true * K true y = 0 ∨
        prior false * K false y = prior true * K true y) := by
  let a (y : Y) := prior false * K false y
  let b (y : Y) := prior true * K true y
  have p (y : Y) : 0 ≤ a y := mul_nonneg (prior.nonneg _) ((K false).nonneg _)
  have q (y : Y) : 0 ≤ b y := mul_nonneg (prior.nonneg _) ((K true).nonneg _)
  have e : 2 * log 2 * √(prior false * prior true) * bhattacharyya (K false) (K true) =
      ∑ y, 2 * log 2 * √(a y * b y) := by
    rw [bhattacharyya,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [show a y * b y = prior false * prior true * (K false y * K true y) by unfold a b; ring,
      sqrt_mul (mul_nonneg (prior.nonneg _) (prior.nonneg _)),mul_assoc (2 * log 2)]
  dsimp only
  rw [condEntropy_bool_sum,e]
  have step (y : Y) (_ : y ∈ Finset.univ) := (binary_mass_entropy (p y) (q y)).1
  refine ⟨Finset.sum_le_sum step,?_⟩
  rw [Finset.sum_eq_sum_iff_of_le step]
  exact ⟨fun same y => (binary_mass_entropy (p y) (q y)).2.mp (same y (Finset.mem_univ _)),
    fun same y _ => (binary_mass_entropy (p y) (q y)).2.mpr (same y)⟩

/-- The sharp uniform-prior bound, including the erasure equality case. -/
theorem condEntropy_bool_uniform_bound (K : Channel Bool Y ℝ) :
    let cap := Real.log 2 * bhattacharyya (K false) (K true)
    condEntropy ProbDist.uniform K ≤ cap ∧ (condEntropy ProbDist.uniform K = cap ↔
      ∀ y, K false y = 0 ∨ K true y = 0 ∨ K false y = K true y) := by
  have h := condEntropy_bool_bound ProbDist.uniform K
  have e : 2 * Real.log 2 * 2⁻¹ = Real.log 2 := by ring
  simpa [ProbDist.uniform_apply,e] using h

theorem condEntropy_bool_uniform_le_bhattacharyya (K : Channel Bool Y ℝ) :
    condEntropy ProbDist.uniform K ≤ bhattacharyya (K false) (K true) :=
  (condEntropy_bool_uniform_bound K).1.trans
    (mul_le_of_le_one_left (bhattacharyya_nonneg _ _)
      (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))

/-- A uniform bit yields at least this much information from T independent
samples. The bound is exact for an erasure channel, including at T = 0. -/
theorem mutualInfo_iid_bool_uniform_bound (K : Channel Bool Y ℝ) (T : ℕ) :
    Real.log 2 * (1 - (bhattacharyya (K false) (K true)) ^ T) ≤
      mutualInfo ProbDist.uniform (K.iid T) := by
  have h := (condEntropy_bool_uniform_bound (K.iid T)).1
  have hbc : bhattacharyya (K.iid T false) (K.iid T true) =
      (bhattacharyya (K false) (K true)) ^ T :=
    bhattacharyya_iid (K false) (K true) T
  rw [mutualInfo,entropy_uniform,Fintype.card_bool,Nat.cast_ofNat]
  rw [hbc] at h
  linarith only [h]

/-- Equality at any positive sample size has the same characterization
as at one sample. Every outcome either reveals the bit or has equal
likelihood under the two hypotheses. -/
theorem mutualInfo_iid_bool_uniform_eq_iff (K : Channel Bool Y ℝ) {T : ℕ} (pos : 0 < T) :
    mutualInfo ProbDist.uniform (K.iid T) =
      Real.log 2 * (1 - (bhattacharyya (K false) (K true)) ^ T) ↔
      ∀ y, K false y = 0 ∨ K true y = 0 ∨ K false y = K true y := by
  have hbc : bhattacharyya (K.iid T false) (K.iid T true) =
      (bhattacharyya (K false) (K true)) ^ T :=
    bhattacharyya_iid (K false) (K true) T
  rw [mutualInfo,entropy_uniform,Fintype.card_bool,Nat.cast_ofNat,mul_sub,mul_one,
    sub_right_inj,← hbc,(condEntropy_bool_uniform_bound _).2]
  constructor
  · intro eq y
    have k := eq (fun _ => y)
    simpa [Channel.iid_apply,pos.ne',pow_left_inj₀ ((K false).nonneg y)
      ((K true).nonneg y) pos.ne'] using k
  intro eq w
  rw [Channel.iid_apply,Channel.iid_apply]
  by_cases l : ∃ t, K false (w t) = 0
  · obtain ⟨t,e⟩ := l
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ t) e)
  by_cases r : ∃ t, K true (w t) = 0
  · obtain ⟨t,e⟩ := r
    exact Or.inr (Or.inl (Finset.prod_eq_zero (Finset.mem_univ t) e))
  push Not at l r
  exact Or.inr (Or.inr (Finset.prod_congr rfl fun t _ =>
    ((eq (w t)).resolve_left (l t)).resolve_left (r t)))

/-- The prior finite-sample estimate follows from the sharp bound. -/
theorem mutualInfo_iid_bool_uniform_ge (K : Channel Bool Y ℝ) (T : ℕ) :
    Real.log 2 - (bhattacharyya (K false) (K true)) ^ T ≤
      mutualInfo ProbDist.uniform (K.iid T) := by
  refine le_trans ?_ (mutualInfo_iid_bool_uniform_bound K T)
  linarith only [mul_le_of_le_one_left (pow_nonneg (bhattacharyya_nonneg (K false) (K true)) T)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)] :
      Real.log 2 ≤ 1)]

/-- Any two-hypothesis channel with `K false ≠ K true` converges exponentially to full capacity
`log 2` as `T → ∞`. -/
theorem tendsto_mutualInfo_iid_bool_uniform {K : Channel Bool Y ℝ} (hne : K false ≠ K true) :
    Tendsto (fun T : ℕ => mutualInfo ProbDist.uniform (K.iid T)) atTop (nhds (Real.log 2)) := by
  have hbc_nn : 0 ≤ bhattacharyya (K false) (K true) := bhattacharyya_nonneg _ _
  have hbc_lt : bhattacharyya (K false) (K true) < 1 := bhattacharyya_lt_one_of_ne hne
  have hpow : Tendsto (fun T : ℕ => (bhattacharyya (K false) (K true)) ^ T) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbc_nn hbc_lt
  have hlow : Tendsto (fun T : ℕ => Real.log 2 - (bhattacharyya (K false) (K true)) ^ T)
      atTop (nhds (Real.log 2)) := by
    simpa using tendsto_const_nhds.sub hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun T => mutualInfo_iid_bool_uniform_ge K T) (fun T => ?_)
  have hent : entropy (ProbDist.uniform (α := Bool) (R := ℝ)) = Real.log 2 := by
    simpa using entropy_uniform (α := Bool)
  exact hent ▸ mutualInfo_le_entropy_prior _ _

end Bhattacharyya

/-! ### §4 General U-Curve / Interior-Optimum Existence & Finite-`T` Boltzmann U-Curve -/

section UCurve

/-- **General Interior-Optimum (Inverted-U) Theorem**:
Any continuous function `f : ℝ → ℝ` on `[0, ∞)` that vanishes at `0`, tends to `0` as `β → ∞`,
and is strictly positive at some `β₀ > 0` attains a strictly positive global maximum on `[0, ∞)`
at an interior point `β* ∈ (0, ∞)`. -/
theorem exists_interior_max_of_vanish_ends {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hzero : f 0 = 0)
    (hinf : Tendsto f atTop (nhds 0))
    (hpos : ∃ β₀ : ℝ, 0 < β₀ ∧ 0 < f β₀) :
    ∃ β_star : ℝ, 0 < β_star ∧ 0 < f β_star ∧ ∀ β : ℝ, 0 ≤ β → f β ≤ f β_star := by
  rcases hpos with ⟨β₀, hβ₀_pos, hfβ₀_pos⟩
  -- Pick `M ≥ β₀` such that `f β < f β₀` for all `β ≥ M`.
  have hev : ∀ᶠ β in atTop, f β < f β₀ := hinf.eventually (gt_mem_nhds hfβ₀_pos)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M₀, hM₀⟩
  let M := max β₀ M₀
  have hM_nn : 0 ≤ M := le_trans (le_of_lt hβ₀_pos) (le_max_left _ _)
  have hcomp : IsCompact (Set.Icc (0 : ℝ) M) := isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) M).Nonempty := ⟨0, le_rfl, hM_nn⟩
  have hcont_Icc : ContinuousOn f (Set.Icc 0 M) :=
    hcont.mono fun x hx => hx.1
  rcases hcomp.exists_isMaxOn hne hcont_Icc with ⟨β_star, hmem, hmax⟩
  have hβ₀_mem : β₀ ∈ Set.Icc (0 : ℝ) M := ⟨le_of_lt hβ₀_pos, le_max_left _ _⟩
  have hge : f β₀ ≤ f β_star := hmax hβ₀_mem
  have hstar_pos_val : 0 < f β_star := lt_of_lt_of_le hfβ₀_pos hge
  have hstar_pos : 0 < β_star := by
    refine lt_of_le_of_ne hmem.1 ?_
    intro h0
    rw [← h0, hzero] at hstar_pos_val
    exact lt_irrefl 0 hstar_pos_val
  refine ⟨β_star, hstar_pos, hstar_pos_val, fun β hβ => ?_⟩
  by_cases hle : β ≤ M
  · exact hmax ⟨hβ, hle⟩
  · have hM₀_le : M₀ ≤ β := le_trans (le_max_right _ _) (le_of_lt (not_le.mp hle))
    exact le_trans (le_of_lt (hM₀ β hM₀_le)) hge

/-- 2-hypothesis Bernoulli–Boltzmann channel (`θ = false ↦ reward 1`, `θ = true ↦ reward 2`),
matching `oneStateURMDP 1` at rationality constant `β`. -/
noncomputable def boltzBernoulliChannel (β : ℝ) : Channel Bool Bool ℝ where
  kernel θ :=
    let r : ℝ := if θ then 2 else 1
    { prob := fun a => if a then Real.exp (β * r) / (Real.exp (β * r) + 1)
        else 1 / (Real.exp (β * r) + 1)
      nonneg := fun a => by cases a <;> positivity
      sum_eq_one := by
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        have hd : Real.exp (β * r) + 1 ≠ 0 := by positivity
        field_simp [hd] }

/-- **Finite-Horizon Boltzmann U-Curve Theorem** (theoretical explanation of Chan et al. Figs. 3–4):
For every fixed finite horizon `T ≥ 1`, let `I_T(β) = I(Θ; Y^T)` under `boltzBernoulliChannel β`.
1. At `β = 0` (uniform noise): `I_T(0) = 0`.
2. As `β → ∞` (rational limit): `I_T(β) → 0` (exponential saturation destroys finite-`T` signal!).
3. For every `β > 0`: `0 < I_T(β)` (strictly beats both `β = 0` and the rational limit!).
4. There exists a strictly interior global maximizer `β* ∈ (0, ∞)` of `I_T(β)` over `[0, ∞)`. -/
theorem boltz_iid_u_curve {T : ℕ} (hT : 1 ≤ T) :
    let I_T : ℝ → ℝ := fun β => mutualInfo ProbDist.uniform ((boltzBernoulliChannel β).iid T)
    I_T 0 = 0 ∧
    Tendsto I_T atTop (nhds 0) ∧
    (∀ β : ℝ, 0 < β → 0 < I_T β) ∧
    ∃ β_star : ℝ, 0 < β_star ∧ 0 < I_T β_star ∧ ∀ β : ℝ, 0 ≤ β → I_T β ≤ I_T β_star := by
  intro I_T
  -- Helper: `boltzBernoulliChannel 0` is constant `1/2`, so `I_T 0 = 0`.
  have hzero : I_T 0 = 0 := by
    have hconst : (boltzBernoulliChannel 0).iid T =
        ⟨fun _ => (boltzBernoulliChannel 0 false).iid T⟩ := by
      ext θ ξ
      simp only [Channel.iid_apply, boltzBernoulliChannel]
      refine Finset.prod_congr rfl fun t _ => ?_
      cases θ <;> cases ξ t <;> simp
    dsimp only [I_T]
    rw [hconst]
    exact mutualInfo_const_eq_zero _ _
  -- Helper: for `β > 0`, `K false ≠ K true` so `I_T β > 0`.
  have hstrict : ∀ β : ℝ, 0 < β → 0 < I_T β := by
    intro β hβ
    have hI1_pos : 0 < mutualInfo ProbDist.uniform (boltzBernoulliChannel β) := by
      have hne : boltzBernoulliChannel β false ≠ boltzBernoulliChannel β true := by
        intro hEq
        have ht := congrArg (fun d => d true) hEq
        simp only [boltzBernoulliChannel, ↓reduceIte, Bool.false_eq_true, mul_one] at ht
        have hd1 : 0 < Real.exp β + 1 := by positivity
        have hd2 : 0 < Real.exp (β * 2) + 1 := by positivity
        have hcross : Real.exp β * (Real.exp (β * 2) + 1) =
            Real.exp (β * 2) * (Real.exp β + 1) :=
          (div_eq_div_iff (ne_of_gt hd1) (ne_of_gt hd2)).mp ht
        have hexp_eq : Real.exp β = Real.exp (β * 2) := by linarith
        have harg := Real.exp_injective hexp_eq
        linarith
      have hbc_lt := bhattacharyya_lt_one_of_ne hne
      -- Also note `mutualInfo > 0` directly from `klDiv_eq_zero_iff`!
      rw [mutualInfo_eq_klDiv_joint_prod]
      refine lt_of_le_of_ne (klDiv_nonneg (joint_absCont_prod _ _)) (Ne.symm ?_)
      intro h0
      have hprod := (klDiv_eq_zero_iff (joint_absCont_prod _ _)).mp h0
      have htf : ∀ θ a, boltzBernoulliChannel β θ a =
          (boltzBernoulliChannel β).marginal ProbDist.uniform a := by
        intro θ a
        have he := congrArg (fun d => d (θ, a)) hprod
        simp only [Channel.joint_apply, ProbDist.prod_apply, ProbDist.uniform_apply,
          Fintype.card_bool, Nat.cast_ofNat] at he
        linarith
      apply hne
      ext a
      rw [htf false a, htf true a]
    exact lt_of_lt_of_le hI1_pos (by
      have h1 := mutualInfo_iid_mono ProbDist.uniform (boltzBernoulliChannel β) hT
      have heq1 : mutualInfo ProbDist.uniform ((boltzBernoulliChannel β).iid 1) =
          mutualInfo ProbDist.uniform (boltzBernoulliChannel β) := by
        let e1 : Bool ≃ (Fin 1 → Bool) :=
          { toFun := fun b _ => b
            invFun := fun f => f 0
            left_inv := fun _ => rfl
            right_inv := fun f => by funext i; fin_cases i; rfl }
        have hch : (boltzBernoulliChannel β).iid 1 =
            ⟨fun θ =>
              { prob := fun ξ => boltzBernoulliChannel β θ (e1.symm ξ)
                nonneg := fun ξ => (boltzBernoulliChannel β θ).nonneg (e1.symm ξ)
                sum_eq_one := by
                  rw [Equiv.sum_comp e1.symm (boltzBernoulliChannel β θ).prob]
                  exact (boltzBernoulliChannel β θ).sum_eq_one }⟩ := by
          ext θ ξ
          simp [Channel.iid_apply, e1]
        rw [hch]
        exact mutualInfo_equiv _ _ e1
      linarith)
  -- Helper: as `β → ∞`, `I_T(β) → 0` via `I_T(β) ≤ T * H(Y_1) → 0`.
  have hinf : Tendsto I_T atTop (nhds 0) := by
    -- Marginal probability of `true` tends to `1` as `β → ∞`, so `H(Y_1) → 0`!
    have hprob_true : ∀ θ : Bool,
        Tendsto (fun β : ℝ => boltzBernoulliChannel β θ true) atTop (nhds 1) := by
      intro θ
      let r : ℝ := if θ then 2 else 1
      have hr : 0 < r := by cases θ <;> norm_num [r]
      have hrew : ∀ β : ℝ,
          boltzBernoulliChannel β θ true = 1 / (1 + Real.exp (-(β * r))) := by
        intro β
        simp only [boltzBernoulliChannel, ↓reduceIte]
        change Real.exp (β * r) / (Real.exp (β * r) + 1) = 1 / (1 + Real.exp (-(β * r)))
        rw [Real.exp_neg]
        have hp : Real.exp (β * r) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have hd1 : Real.exp (β * r) + 1 ≠ 0 := by positivity
        have hd2 : 1 + (Real.exp (β * r))⁻¹ ≠ 0 := by positivity
        field_simp [hp, hd1, hd2]
      simp_rw [hrew]
      have hexp0 : Tendsto (fun β : ℝ => Real.exp (-(β * r))) atTop (nhds 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        exact tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_mul_const hr tendsto_id)
      have hden : Tendsto (fun β : ℝ => 1 + Real.exp (-(β * r))) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add hexp0
      have hdiv : Tendsto (fun β : ℝ => (1 : ℝ) / (1 + Real.exp (-(β * r))))
          atTop (nhds (1 / 1)) :=
        tendsto_const_nhds.div hden (by norm_num)
      simpa using hdiv
    have hmarg_true :
        Tendsto (fun β : ℝ => (boltzBernoulliChannel β).marginal ProbDist.uniform true)
          atTop (nhds 1) := by
      have hrew : ∀ β : ℝ,
          (boltzBernoulliChannel β).marginal ProbDist.uniform true =
            (1 / 2) * boltzBernoulliChannel β true true +
              (1 / 2) * boltzBernoulliChannel β false true := by
        intro β
        simp [Channel.marginal_apply, ProbDist.uniform_apply]
      simp_rw [hrew]
      have h := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hprob_true true)).add
        ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hprob_true false))
      convert h using 1
      norm_num
    have hmarg_false :
        Tendsto (fun β : ℝ => (boltzBernoulliChannel β).marginal ProbDist.uniform false)
          atTop (nhds 0) := by
      have hrew : ∀ β : ℝ,
          (boltzBernoulliChannel β).marginal ProbDist.uniform false =
            1 - (boltzBernoulliChannel β).marginal ProbDist.uniform true := by
        intro β
        have hsum := ((boltzBernoulliChannel β).marginal ProbDist.uniform).sum_eq_one
        rw [Fintype.sum_bool] at hsum
        linarith
      simp_rw [hrew]
      have hsub : Tendsto (fun β : ℝ => (1 : ℝ) -
          (boltzBernoulliChannel β).marginal ProbDist.uniform true) atTop (nhds (1 - 1)) :=
        tendsto_const_nhds.sub hmarg_true
      simpa using hsub
    have hent0 :
        Tendsto (fun β : ℝ => entropy ((boltzBernoulliChannel β).marginal ProbDist.uniform))
          atTop (nhds 0) := by
      have hrew : ∀ β : ℝ,
          entropy ((boltzBernoulliChannel β).marginal ProbDist.uniform) =
            Real.negMulLog ((boltzBernoulliChannel β).marginal ProbDist.uniform true) +
            Real.negMulLog ((boltzBernoulliChannel β).marginal ProbDist.uniform false) :=
        fun _ => by unfold entropy; rw [Fintype.sum_bool]
      simp_rw [hrew]
      have h1 : Tendsto (fun β => Real.negMulLog
          ((boltzBernoulliChannel β).marginal ProbDist.uniform true)) atTop (nhds 0) := by
        have ht := (Real.continuous_negMulLog.continuousAt (x := 1)).tendsto.comp hmarg_true
        rw [Real.negMulLog_one] at ht
        exact ht
      have h2 : Tendsto (fun β => Real.negMulLog
          ((boltzBernoulliChannel β).marginal ProbDist.uniform false)) atTop (nhds 0) := by
        have ht := (Real.continuous_negMulLog.continuousAt (x := 0)).tendsto.comp hmarg_false
        rw [Real.negMulLog_zero] at ht
        exact ht
      simpa using h1.add h2
    have hupper : Tendsto
        (fun β : ℝ => (T : ℝ) * entropy ((boltzBernoulliChannel β).marginal ProbDist.uniform))
        atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hent0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun β => mutualInfo_nonneg _ _) (fun β => ?_)
    calc I_T β ≤ (T : ℝ) * mutualInfo ProbDist.uniform (boltzBernoulliChannel β) :=
          mutualInfo_iid_le_mul _ _ T
      _ ≤ (T : ℝ) * entropy ((boltzBernoulliChannel β).marginal ProbDist.uniform) :=
          mul_le_mul_of_nonneg_left (mutualInfo_le_entropy_marginal _ _) (Nat.cast_nonneg T)
  -- Continuity of `I_T` on `ℝ` (every probability in `(boltzBernoulliChannel β).iid T` is
  -- continuous and strictly positive for all `β`).
  have hcont : Continuous I_T := by
    have hcoord_cont : ∀ (θ : Bool) (a : Bool),
        Continuous (fun β : ℝ => boltzBernoulliChannel β θ a) := by
      intro θ a
      let r : ℝ := if θ then 2 else 1
      cases a
      · change Continuous (fun β : ℝ => 1 / (Real.exp (β * r) + 1))
        exact continuous_const.div
          ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).add continuous_const)
          (fun β => ne_of_gt (by positivity : (0 : ℝ) < Real.exp (β * r) + 1))
      · change Continuous (fun β : ℝ => Real.exp (β * r) / (Real.exp (β * r) + 1))
        exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).div
          ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).add continuous_const)
          (fun β => ne_of_gt (by positivity : (0 : ℝ) < Real.exp (β * r) + 1))
    have hiid_cont : ∀ (θ : Bool) (ξ : Fin T → Bool),
        Continuous (fun β : ℝ => ((boltzBernoulliChannel β).iid T) θ ξ) := by
      intro θ ξ
      simp only [Channel.iid_apply]
      exact continuous_finsetProd _ fun t _ => hcoord_cont θ (ξ t)
    have hmarg_cont : ∀ ξ : Fin T → Bool,
        Continuous (fun β : ℝ =>
          ((boltzBernoulliChannel β).iid T).marginal ProbDist.uniform ξ) := by
      intro ξ
      simp only [Channel.marginal_apply]
      exact continuous_finsetSum _ fun θ _ => continuous_const.mul (hiid_cont θ ξ)
    have hmarg_pos : ∀ (β : ℝ) (ξ : Fin T → Bool),
        0 < ((boltzBernoulliChannel β).iid T).marginal ProbDist.uniform ξ := by
      intro β ξ
      have hterm_pos : ∀ θ : Bool, 0 < ((boltzBernoulliChannel β).iid T) θ ξ := fun θ => by
        simp only [Channel.iid_apply]
        refine Finset.prod_pos fun t _ => ?_
        cases ξ t <;> dsimp only [boltzBernoulliChannel] <;> positivity
      simp only [Channel.marginal_apply, Fintype.sum_bool, ProbDist.uniform_apply,
        Fintype.card_bool, Nat.cast_ofNat]
      have h1 := hterm_pos true
      have h2 := hterm_pos false
      positivity
    have hcond_cont : Continuous (fun β : ℝ =>
        condEntropy ProbDist.uniform ((boltzBernoulliChannel β).iid T)) := by
      have hinner : Continuous (fun β : ℝ =>
          ∑ θ : Bool, ∑ ξ : Fin T → Bool,
            (ProbDist.uniform θ * ((boltzBernoulliChannel β).iid T) θ ξ) *
              Real.log ((ProbDist.uniform θ * ((boltzBernoulliChannel β).iid T) θ ξ) /
                ((boltzBernoulliChannel β).iid T).marginal ProbDist.uniform ξ)) := by
        refine continuous_finsetSum Finset.univ fun θ _ =>
          continuous_finsetSum Finset.univ fun ξ _ => ?_
        have hnum_cont : Continuous (fun β : ℝ =>
            ProbDist.uniform θ * ((boltzBernoulliChannel β).iid T) θ ξ) :=
          continuous_const.mul (hiid_cont θ ξ)
        have hdiv_cont : Continuous (fun β : ℝ =>
            (ProbDist.uniform θ * ((boltzBernoulliChannel β).iid T) θ ξ) /
              ((boltzBernoulliChannel β).iid T).marginal ProbDist.uniform ξ) :=
          hnum_cont.div (hmarg_cont ξ) (fun β => ne_of_gt (hmarg_pos β ξ))
        have hnum_pos : ∀ β : ℝ,
            0 < ProbDist.uniform θ * ((boltzBernoulliChannel β).iid T) θ ξ := fun β => by
          have h1 : (0 : ℝ) < ProbDist.uniform (α := Bool) (R := ℝ) θ := by
            simp [ProbDist.uniform_apply]
          have h2 : 0 < ((boltzBernoulliChannel β).iid T) θ ξ := by
            simp only [Channel.iid_apply]
            refine Finset.prod_pos fun t _ => ?_
            cases ξ t <;> dsimp only [boltzBernoulliChannel] <;> positivity
          exact mul_pos h1 h2
        have hlog_cont : Continuous (fun β : ℝ =>
            Real.log ((ProbDist.uniform θ * ((boltzBernoulliChannel β).iid T) θ ξ) /
              ((boltzBernoulliChannel β).iid T).marginal ProbDist.uniform ξ)) :=
          Continuous.log hdiv_cont (fun β => ne_of_gt (div_pos (hnum_pos β) (hmarg_pos β ξ)))
        exact hnum_cont.mul hlog_cont
      exact hinner.neg
    exact continuous_const.sub hcond_cont
  refine ⟨hzero, hinf, hstrict,
    exists_interior_max_of_vanish_ends hcont.continuousOn hzero hinf
      ⟨1, zero_lt_one, hstrict 1 zero_lt_one⟩⟩

end UCurve

end Rati.Learning
