/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreCover

/-! # From a pointwise exponential bound to a simultaneous one

An integrable mixture pays for one model representative per occupied
cube in each loss shell. Its expectation depends only on dimension,
the central exponent and a freely chosen positive tolerance.
-/

noncomputable section
namespace Rati.SLT.ScoreCover

open MeasureTheory Filter

variable {ι W Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  {S : Set W} {K : W → ℝ} {Y : Ω → W → ℝ} {η δ : ℝ}

def overhead (d : ℕ) (η δ : ℝ) : ℝ := η + d * (η ^ 2 / (4 * δ)) + δ

def cost (d : ℕ) (η δ : ℝ) : ℝ :=
  Real.exp (overhead d η δ) * ∑' j, price d δ j

theorem cost_nonneg (d : ℕ) (η δ : ℝ) : 0 ≤ cost d η δ :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => by unfold price; positivity)

/-- The logarithm Y of the likelihood ratio is linear in the scores
up to a deterministic population loss K. The bound on the right hand
side is independent of the size and geometry of S. -/
theorem dominate (hη : 0 < η) (hδ : 0 < δ)
    (a : W → ι → ℝ) (z : Ω → ι → ℝ)
    (ha : ∀ w ∈ S, ∑ i, a w i ^ 2 ≤ K w)
    (hy : ∀ᵐ ω ∂P, ∀ w ∈ S, Y ω w = (∑ i, z ω i * a w i) - K w)
    (hc : ∀ w ∈ S, Integrable (fun ω => Real.exp (η * Y ω w)) P ∧
      (∫ ω, Real.exp (η * Y ω w) ∂P) ≤ 1) :
    ∃ R : Ω → ℝ, (∀ ω, 0 ≤ R ω) ∧ Integrable R P ∧
      (∫ ω, R ω ∂P) ≤ cost (Fintype.card ι) η δ ∧
      ∀ᵐ ω ∂P, ∀ w ∈ S, Real.exp (η * Y ω w - δ * (K w + ∑ i, z ω i ^ 2)) ≤ R ω := by
  classical
  choose N hcard hmem hclose using representatives S K a ha
  let J (j : ℕ) := Real.exp (-δ * (↑(j + 1) : ℝ))
  let F (j : ℕ) (ω : Ω) := J j * ∑ v ∈ N j, Real.exp (η * Y ω v)
  have h₀ (j : ℕ) (ω : Ω) : 0 ≤ F j ω := by unfold F J; positivity
  have hi (j : ℕ) : Integrable (F j) P :=
    (integrable_finsetSum (N j) (fun v hv => (hc v (hmem j v hv)).1)).const_mul _
  have hu (j : ℕ) : (∫ ω, F j ω ∂P) ≤ price (Fintype.card ι) δ j := by
    unfold F
    rw [integral_const_mul, integral_finsetSum _ (fun v hv => (hc v (hmem j v hv)).1)]
    refine le_trans ?_ (price_bound _ _ _)
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hb := Finset.sum_le_card_nsmul (N j) _ _ fun v hv => (hc v (hmem j v hv)).2
    rw [nsmul_eq_mul, mul_one] at hb
    exact hb.trans (by exact_mod_cast hcard j)
  obtain ⟨R, hR, hiR, hM, he⟩ := common_bound h₀ hi hu (price_summable _ hδ)
  let C := overhead (Fintype.card ι) η δ
  refine ⟨fun ω => Real.exp C * R ω, fun ω => mul_nonneg (Real.exp_pos _).le (hR ω),
    hiR.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
  filter_upwards [he, hy] with ω hω hY
  intro w hw
  let j := ⌊K w⌋₊
  have hj : (j : ℝ) ≤ K w :=
    Nat.floor_le ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (ha w hw))
  obtain ⟨v, hv, hk, hc'⟩ := hclose j w hw hj (Nat.lt_floor_add_one _)
  have hh : J j * Real.exp (η * Y ω v) ≤ R ω :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun u => Real.exp (η * Y ω u)) (fun _ _ => (Real.exp_pos _).le) hv)
        (Real.exp_pos _).le).trans (hω j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
  unfold J C overhead
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add, Nat.cast_one,
    hY w hw, hY v (hmem j v hv)]
  linarith only [nearby (z := z ω) hη hδ hk hc', mul_le_mul_of_nonneg_left hj hδ.le]

end Rati.SLT.ScoreCover
