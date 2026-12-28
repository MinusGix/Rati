/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FeatureControl

/-! # Covering a finite-dimensional score expansion

On the shell j ≤ K < j+1, each coefficient has modulus at most √(j+1).
Rounding the coefficients into cubes of side one costs polynomially many
representatives. They lie in the original model. Thus a moment bound at
each parameter remains usable without any extension off the model.
-/

noncomputable section
namespace Rati.SLT.ScoreCover

open MeasureTheory Filter
open scoped ENNReal

variable {ι W Ω : Type*} [Fintype ι]

private theorem cube_mem {x : ℝ} {j : ℕ} (hx : x ^ 2 < j + (1 : ℝ)) :
    ⌊x⌋ ∈ Finset.Icc (-(j : ℤ) - 2) (j + 2) := by
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]
    push_cast
    nlinarith [sq_nonneg (x + 1 / 2)]
  · have h : (⌊x⌋ : ℝ) ≤ (j : ℝ) + 2 := by
      nlinarith [Int.floor_le x, sq_nonneg (x - 1 / 2)]
    exact_mod_cast h

/-- The representatives can be chosen separately on every shell. No
compactness or measurability assumption on the parameter space is needed. -/
theorem representatives (S : Set W) (K : W → ℝ) (a : W → ι → ℝ)
    (ha : ∀ w ∈ S, ∑ i, a w i ^ 2 ≤ K w) (j : ℕ) :
    ∃ N : Finset W, N.card ≤ (2 * j + 5) ^ Fintype.card ι ∧
      (∀ v ∈ N, v ∈ S) ∧
      ∀ w ∈ S, j ≤ K w → K w < j + (1 : ℝ) →
        ∃ v ∈ N, K v ≤ K w + 1 ∧ ∀ i, |a w i - a v i| ≤ 1 := by
  classical
  let G : Finset (ι → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(j : ℤ) - 2) (j + 2)
  let cell (k : ι → ℤ) (v : W) :=
    v ∈ S ∧ K v < j + (1 : ℝ) ∧ ∀ i, ⌊a v i⌋ = k i
  let keys := G.filter fun k => ∃ v, cell k v
  have hv (k : ↥keys) : ∃ v, cell k.val v := (Finset.mem_filter.mp k.property).2
  choose v h using hv
  refine ⟨keys.attach.image v, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach]
    refine (Finset.card_filter_le _ _).trans ?_
    have hcard : (Finset.Icc (-(j : ℤ) - 2) (j + 2)).card = 2 * j + 5 := by
      rw [Int.card_Icc]
      omega
    simp [G, Fintype.card_piFinset, hcard]
  · intro w hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    exact (h k).1
  · intro w hw hj hj'
    have hk : (fun i => ⌊a w i⌋) ∈ keys := by
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, w, hw, hj', fun _ => rfl⟩
      intro i
      have hi : a w i ^ 2 ≤ ∑ i, a w i ^ 2 :=
        Finset.single_le_sum (f := fun i => a w i ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ _)
      exact cube_mem ((hi.trans (ha w hw)).trans_lt hj')
    let k : ↥keys := ⟨_, hk⟩
    obtain ⟨_, h₁, h₂⟩ := h k
    refine ⟨v k, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), by linarith, fun i => ?_⟩
    have he : ⌊a (v k) i⌋ = ⌊a w i⌋ := h₂ i
    have hl := Int.floor_le (a (v k) i)
    have hu := Int.lt_floor_add_one (a (v k) i)
    rw [he] at hl hu
    exact abs_le.mpr ⟨by linarith [Int.floor_le (a w i)],
      by linarith [Int.lt_floor_add_one (a w i)]⟩

/-- Cost of replacing a score vector by another vector in the same cube. -/
theorem nearby {a b z : ι → ℝ} {K L η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hL : L ≤ K + 1) (ha : ∀ i, |a i - b i| ≤ 1) :
    η * ((∑ i, z i * a i) - K) ≤ η * ((∑ i, z i * b i) - L) +
      δ * (∑ i, z i ^ 2) + (η + Fintype.card ι * (η ^ 2 / (4 * δ))) := by
  have h (i : ι) : η * (z i * a i - z i * b i) ≤ δ * z i ^ 2 + η ^ 2 / (4 * δ) := by
    rw [← mul_sub, ← mul_assoc]
    have hu := (le_abs_self (η * z i * (a i - b i))).trans
      ((abs_mul _ _).le.trans (mul_le_of_le_one_right (abs_nonneg _) (ha i)))
    refine hu.trans ?_
    have he : δ * (η ^ 2 / (4 * δ)) * 4 = η ^ 2 := by field_simp
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow]
    nlinarith only [sq_nonneg (δ * z i ^ 2 - η ^ 2 / (4 * δ)),
      congrArg (· * z i ^ 2) he]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  linarith only [hu, mul_le_mul_of_nonneg_left hL hη.le]

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- A summable sequence of expected costs pays for domination of all
members by one integrable random variable. -/
theorem common_bound {F : ℕ → Ω → ℝ} {M : ℕ → ℝ}
    (h₀ : ∀ j ω, 0 ≤ F j ω) (hi : ∀ j, Integrable (F j) P)
    (hu : ∀ j, (∫ ω, F j ω ∂P) ≤ M j) (hm : Summable M) :
    ∃ R : Ω → ℝ, (∀ ω, 0 ≤ R ω) ∧ Integrable R P ∧
      (∫ ω, R ω ∂P) ≤ ∑' j, M j ∧ ∀ᵐ ω ∂P, ∀ j, F j ω ≤ R ω := by
  let G (j : ℕ) (ω : Ω) := ENNReal.ofReal (F j ω)
  let H (ω : Ω) := ∑' j, G j ω
  have hG (j : ℕ) : AEMeasurable (G j) P := (hi j).aemeasurable.ennreal_ofReal
  have hH : AEMeasurable H P := AEMeasurable.tsum hG
  have hM (j : ℕ) := (integral_nonneg (μ := P) (h₀ j)).trans (hu j)
  have h₁ : (∫⁻ ω, H ω ∂P) ≤ ENNReal.ofReal (∑' j, M j) := by
    unfold H
    rw [lintegral_tsum hG, ENNReal.ofReal_tsum_of_nonneg hM hm]
    refine tsum_le_tsum fun j => ?_
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ (h₀ j))]
    exact ENNReal.ofReal_le_ofReal (hu j)
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁
  have h₂ := ae_lt_top' hH hf
  refine ⟨fun ω => (H ω).toReal, fun _ => ENNReal.toReal_nonneg,
    integrable_toReal_of_lintegral_ne_top hH hf, ?_, ?_⟩
  · rw [integral_toReal hH h₂]
    simpa only [ENNReal.toReal_ofReal (tsum_nonneg hM)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
  · filter_upwards [h₂] with ω hω
    intro j
    have hb : G j ω ≤ H ω := le_tsum (fun i => G i ω) j
    simpa only [G, ENNReal.toReal_ofReal (h₀ j ω)] using ENNReal.toReal_mono hω.ne hb

def price (d : ℕ) (δ : ℝ) (j : ℕ) : ℝ :=
  (5 : ℝ) ^ d * ((↑(j + 1) : ℝ) ^ d * Real.exp (-δ * (↑(j + 1) : ℝ)))

theorem price_summable (d : ℕ) {δ : ℝ} (hδ : 0 < δ) : Summable (price d δ) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul d hδ)).mul_left _

theorem price_bound (d j : ℕ) (δ : ℝ) :
    Real.exp (-δ * (↑(j + 1) : ℝ)) * ((2 * j + 5 : ℕ) : ℝ) ^ d ≤ price d δ j := by
  rw [price, ← mul_assoc, ← mul_pow, mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (Real.exp_pos _).le
  push_cast
  linarith

end Rati.SLT.ScoreCover
