/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CoinScore

/-!
# Bounded scores near every state, without a support condition

Mix a small amount of a fixed covering law into each reference
state. This gives a uniform bound on the scores. Their variances
at the reference states incur arbitrarily small additive slack.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget

variable {Θ A : Type*} [Fintype A] {K : Channel Θ A ℝ} {U : Channel Θ Bool ℝ}
    {r v δ η : ℝ}

theorem transfer_second (P Z : ProbDist A ℝ) (f : A → ℝ) (hr : 0 ≤ r)
    {u t : ℝ} (hu : coinVar u ≤ coinVar t + η) (he : 0 < η) (hl : η < 1)
    (hd : η * (2 * r + δ) ≤ δ) (hz : ∀ i, (1 - η) * P i ≤ Z i)
    (hs : Z.expect (fun i => f i ^ 2) ≤ r * coinVar u) :
    P.expect (fun i => f i ^ 2) ≤ r * coinVar t + δ := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  have hh : (1 - η) * P.expect (fun i => f i ^ 2) ≤ Z.expect (fun i => f i ^ 2) := by
    rw [ProbDist.expect, ProbDist.expect, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hz i) (sq_nonneg _)
  linarith only [hh, hs, hd, mul_le_mul_of_nonneg_left hu hr,
    mul_le_mul_of_nonneg_left (coinVar_le t) (mul_nonneg he.le hr)]

theorem Comparison.uniform [Nonempty Θ] (h : Comparison K U r) (ha : JointlyAffine K U)
    (hr : 0 ≤ r) (hv : 0 < v) (hu : ∀ x, v ≤ coinVar (U x true)) (hd : 0 < δ) :
    ∃ c : ℝ, ∀ x, ∃ f : A → ℝ, (∀ y, (K y).expect f = U y true) ∧
      spread (K x) f ≤ r * coinVar (U x true) + δ ∧ ∀ i, |f i| ≤ c := by
  obtain ⟨w,hw⟩ := covers_anchor ha
  obtain ⟨u,he,hl⟩ := exists_between (lt_min zero_lt_one
    (div_pos hd (by positivity : 0 < 2 * r + δ)))
  obtain ⟨hl,hδ⟩ := lt_min_iff.mp hl
  let g i := √(r / (u * K w i))
  refine ⟨2 * magnitude g + 1, fun x => ?_⟩
  obtain ⟨z,hz,hz'⟩ := ha x w u ⟨he.le,hl.le⟩
  have h₁ (i) : (1-u) * K x i ≤ K z i :=
    (le_add_of_nonneg_right (mul_nonneg he.le ((K w).nonneg i))).trans_eq (hz i).symm
  have h₂ (i) : u * K w i ≤ K z i :=
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hl.le) ((K x).nonneg i))).trans_eq
      (hz i).symm
  have hzC : Covers K z := by
    intro i hi
    have hq := (h₂ i).trans_eq hi
    apply hw i
    exact (nonpos_of_mul_nonpos_right hq he).antisymm ((K w).nonneg i)
  obtain ⟨f,hf,hv',hf'⟩ := h.direction ha hr hv hu hzC
  have hp (y) : U y true ∈ Icc (0 : ℝ) 1 := ⟨(U y).nonneg _,(U y).le_one _⟩
  have hm := move_coin (hp x) (hp w) (hp z) he.le (hz' true)
  have ht := transfer_second (K x) (K z) f hr hm he hl
    ((lt_div_iff₀ (by positivity : 0 < 2 * r + δ)).mp hδ).le h₁ hv'
  refine ⟨centerScore (K z) f (U z true), ?_, (shift_spread _ _ _ _).trans ht, ?_⟩
  · intro y
    rw [centerScore_mean, hf, sub_add_cancel]
  refine centerScore_bound _ _ (fun i => ?_) (hp z)
  have hu' := hv'.trans (mul_le_of_le_one_right hr (coinVar_le _))
  refine (coordinate_bound he hu' h₂ (fun j hj => hf' _ (hw j hj _)) i).trans ?_
  exact (le_abs_self (g i)).trans (mag_le g i)

end Rati.Learning.SampleConversion
