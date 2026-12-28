/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FiniteCentral

/-! # Second moment of normalized finite-alphabet likelihood ratios

A finite alphabet bounds each ratio on the data support by the
reciprocal data probability. The relative variance hypothesis then
makes the order-two Rényi divergence at most a constant times K.
-/

noncomputable section
namespace Rati.SLT.Spike
open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbabilityTheory
open scoped ENNReal

variable {Ω X W : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {q : Measure X} {Xs : ℕ → Ω → X} {f : X → ℝ}

theorem iid_moment [IsFiniteMeasure P] (hiid : IsIIDSample q Xs P) (hm : Measurable f)
    {a : ℝ} (hi : Integrable (fun x => Real.exp (a * -f x)) q) {n : ℕ} (hn : 0 < n) :
    let F := fun ω => Real.exp (a * -((n : ℝ) * ((∑ i ∈ Finset.range n, f (Xs i ω)) / n)))
    Integrable F P ∧ (∫ ω, F ω ∂P) = (∫ x, Real.exp (a * -f x) ∂q) ^ n := by
  let Y (i : ℕ) (ω : Ω) := -f (Xs i ω)
  have hy (i : ℕ) : Measurable (Y i) := (hm.comp (hiid.measurePreserving i).measurable).neg
  have hd : iIndepFun Y P := hiid.indep.comp (fun _ x => -f x) fun _ => hm.neg
  have hY (i : ℕ) : Integrable (fun ω => Real.exp (a * Y i ω)) P :=
    (hiid.measurePreserving i).integrable_comp_of_integrable hi
  have he (i : ℕ) : mgf (Y i) P a = ∫ x, Real.exp (a * -f x) ∂q := by
    have hj := hiid.measurePreserving i
    rw [← hj.map_eq] at hi ⊢
    rw [integral_map hj.measurable.aemeasurable hi.aestronglyMeasurable]
    rfl
  have hsum (ω : Ω) : -(n * ((∑ i ∈ Finset.range n, f (Xs i ω)) / n)) =
      (∑ i ∈ Finset.range n, Y i) ω := by
    rw [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Finset.sum_apply]
    simp [Y]
  dsimp only
  simp_rw [hsum]
  refine ⟨hd.integrable_exp_mul_sum hy (fun i _ => hY i), ?_⟩
  change mgf _ _ _ = _
  rw [hd.mgf_sum hy]
  simp only [he, Finset.prod_const, Finset.card_range]

private theorem exp_square {x A : ℝ} (ha : 1 ≤ A) (hu : Real.exp (-x) ≤ A) :
    Real.exp (2 * -x) ≤ A ^ 2 * x ^ 2 + (2 * Real.exp (-x) - 1) := by
  have hl : |Real.exp (-x) - 1| ≤ A * |x| := by
    rw [abs_le]
    constructor
    · linarith only [Real.add_one_le_exp (-x), le_abs_self x,
        le_mul_of_one_le_left (abs_nonneg x) ha]
    · have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      linarith only [he, mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le,
        mul_le_mul_of_nonneg_left (neg_le_abs x) (Real.exp_pos (-x)).le,
        mul_le_mul_of_nonneg_right hu (abs_nonneg x)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs, mul_pow, sq_abs] at hs
  rw [two_mul, Real.exp_add]
  linarith only [hs]

variable [Fintype X] [MeasurableSingletonClass X] {Q : ProbDist X ℝ}
  {S : Set W} {L : X → W → ℝ} {K : W → ℝ} {C : ℝ}

theorem second_bound (hC : 0 < C)
    (hr : ∀ w ∈ S, C * (∫ x, L x w ^ 2 ∂Q.toPMF.toMeasure) ≤ K w)
    (he : ∀ w ∈ S, (∫ x, Real.exp (-L x w) ∂Q.toPMF.toMeasure) ≤ 1) :
    ∃ B > (0 : ℝ), ∀ w ∈ S, (∫ x, Real.exp (2 * -L x w) ∂Q.toPMF.toMeasure) ≤
      Real.exp (B * K w) := by
  obtain ⟨b, hb⟩ := Set.finite_range (fun x => (Q x)⁻¹) |>.bddAbove
  let A := max 1 b
  have ha : 1 ≤ A := le_max_left _ _
  have hp : 0 < A := zero_lt_one.trans_le ha
  refine ⟨A ^ 2 / C, by positivity, fun w hw => ?_⟩
  have h : ∀ᵐ x ∂Q.toPMF.toMeasure, Real.exp (2 * -L x w) ≤
      A ^ 2 * L x w ^ 2 + (2 * Real.exp (-L x w) - 1) := by
    filter_upwards [ae_support Q] with x hx
    refine exp_square ha (le_trans ?_ ((hb (Set.mem_range_self x)).trans (le_max_right _ _)))
    rw [← one_div, le_div_iff₀ (lt_of_le_of_ne (Q.nonneg x) hx.symm), mul_comm]
    have hu := he w hw
    rw [ProbDist.integral_toPMF, ProbDist.expect] at hu
    exact le_trans (Finset.single_le_sum (f := fun i => Q i * Real.exp (-L i w))
      (fun i _ => mul_nonneg (Q.nonneg i) (Real.exp_pos _).le) (Finset.mem_univ x)) hu
  have hi := integral_mono_ae Integrable.of_finite Integrable.of_finite h
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const,
    probReal_univ, one_smul] at hi
  refine hi.trans (le_trans ?_ (Real.add_one_le_exp _))
  apply add_le_add _ (by linarith only [he w hw])
  rw [div_mul_eq_mul_div, le_div_iff₀ hC, mul_assoc, mul_comm _ C]
  exact mul_le_mul_of_nonneg_left (hr w hw) (sq_nonneg _)

end Rati.SLT.Spike
