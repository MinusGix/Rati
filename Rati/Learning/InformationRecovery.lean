/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BayesReverse
import Rati.Learning.SimulationKL

/-! # Recovering an experiment from a garbling

Reversing the garbling under the observation marginal gives one
simulator for all states. Its expected KL error under the chosen
prior is at most the mutual information lost. The prior may vanish
on some states for average bounds. Full support also gives uniform
recovery and a test for Blackwell equivalence.
-/

noncomputable section
namespace Rati.Learning.Channel
open Real (log)

variable {Θ X Y Z A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {G : Channel Y Z ℝ}
  {p q : ProbDist Y ℝ} {π : ProbDist Θ ℝ}

theorem row_absCont_marginal (K : Channel Θ Y ℝ) {θ : Θ} (h : π θ ≠ 0) :
    AbsCont (K θ) (K.marginal π) :=
  fun y hy => joint_absCont_marginal π K θ y (mul_ne_zero h hy)

theorem klDiv_joint_rows (π : ProbDist Θ ℝ) (K H : Channel Θ Y ℝ) :
    klDiv (K.joint π) (H.joint π) = ∑ θ, π θ * klDiv (K θ) (H θ) := by
  simp only [klDiv, Fintype.sum_prod_type, joint_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : π θ = 0
  · simp [h]
  rw [mul_div_mul_left _ _ h, mul_assoc]

theorem tvDist_joint_rows (π : ProbDist Θ ℝ) (K H : Channel Θ Y ℝ) :
    tvDist (K.joint π) (H.joint π) = ∑ θ, π θ * tvDist (K θ) (H θ) := by
  simp only [tvDist, Fintype.sum_prod_type, joint_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (π.nonneg _), ← Finset.mul_sum]
  simp only [Finset.mul_sum, mul_left_comm (1 / 2 : ℝ)]

theorem mutualInfo_rows (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) :
    mutualInfo π K = ∑ θ, π θ * klDiv (K θ) (K.marginal π) := by
  rw [mutualInfo_eq_klDiv_joint_prod]
  exact klDiv_joint_rows π K ⟨fun _ => K.marginal π⟩

/-- The reconstruction first observes the garbling, then draws a
possible original observation from its posterior. -/
def recovered (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) :=
  (G.reversal (K.marginal π)).comp (G.comp K)

theorem recovered_marginal (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) :
    (recovered π K G).marginal π = K.marginal π := by
  rw [recovered, marginal_comp, marginal_comp, reversal_marginal]

theorem recovered_absCont (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) {θ : Θ} (h : π θ ≠ 0) :
    AbsCont (K θ) (recovered π K G θ) :=
  G.recovery_absCont (K.row_absCont_marginal h)

theorem recovered_joint_absCont (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) :
    AbsCont (K.joint π) ((recovered π K G).joint π) :=
  fun x h => mul_ne_zero (left_ne_zero_of_mul h)
    (K.recovered_absCont G (left_ne_zero_of_mul h) x.2 (right_ne_zero_of_mul h))

theorem recovered_klDiv (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) :
    klDiv (K.joint π) ((recovered π K G).joint π) ≤
      mutualInfo π K - mutualInfo π (G.comp K) := by
  rw [klDiv_joint_rows, mutualInfo_rows, mutualInfo_rows, marginal_comp,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun θ _ => ?_
  rw [← mul_sub]
  by_cases h : π θ = 0
  · simp only [h, zero_mul, le_refl]
  exact mul_le_mul_of_nonneg_left (G.recovery_klDiv (K.row_absCont_marginal h))
    (π.nonneg θ)

theorem recovered_meanError (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ) :
    (G.comp K).meanError K (G.reversal (K.marginal π)) π ≤
      √((mutualInfo π K - mutualInfo π (G.comp K)) / 2) := by
  have h := tvDist_le_sqrt_klDiv _ _ (recovered_joint_absCont π K G)
  rw [tvDist_joint_rows] at h
  exact h.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (recovered_klDiv π K G)
    zero_le_two))

theorem BlackwellDominates.simulatesKL (h : K.BlackwellDominates L)
    (hp : ∀ θ, 0 < π θ) :
    L.SimulatesKL K π (mutualInfo π K - mutualInfo π L) := by
  obtain ⟨G, rfl⟩ := h
  refine ⟨G.reversal (K.marginal π), fun θ => K.recovered_absCont G (hp θ).ne', ?_⟩
  have h := recovered_klDiv π K G
  rwa [klDiv_joint_rows] at h

theorem BlackwellDominates.bayes_le_info [Nonempty A] (h : K.BlackwellDominates L)
    (π : ProbDist Θ ℝ) {u : Θ → A → ℝ} (hu : UnitPayoff u) :
    K.bayesValue π u ≤ L.bayesValue π u +
      √((mutualInfo π K - mutualInfo π L) / 2) := by
  obtain ⟨G, rfl⟩ := h
  have he : (G.comp K).SimulatesRows K (fun θ => tvDist (K θ) (recovered π K G θ)) :=
    ⟨G.reversal (K.marginal π), fun _ => le_rfl⟩
  have hθ : ∀ θ a, weighted π u θ a ∈ Set.Icc 0 (π θ) :=
    fun θ a => ⟨mul_nonneg (π.nonneg θ) (hu θ a).1,
      mul_le_of_le_one_right (π.nonneg θ) (hu θ a).2⟩
  exact (he.optimum_le hθ).trans (add_le_add le_rfl (recovered_meanError π K G))

theorem BlackwellDominates.bayes_sq_le_info [Nonempty A] (h : K.BlackwellDominates L)
    (π : ProbDist Θ ℝ) {u : Θ → A → ℝ} (hu : UnitPayoff u) :
    2 * (K.bayesValue π u - L.bayesValue π u) ^ 2 ≤ mutualInfo π K - mutualInfo π L := by
  have hn : 0 ≤ K.bayesValue π u - L.bayesValue π u := by
    have hb := (simulates_zero.mpr h).bayes le_rfl π hu
    exact sub_nonneg.mpr (by rwa [add_zero] at hb)
  have he := sub_le_iff_le_add'.mpr (h.bayes_le_info π hu)
  have hs := (sq_le_sq₀ hn (Real.sqrt_nonneg _)).mpr he
  rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr
    (mutualInfo_le_of_blackwellDominates π h)) zero_le_two)] at hs
  linarith only [hs]

theorem BlackwellDominates.equivalent_iff_info (h : K.BlackwellDominates L)
    (hp : ∀ θ, 0 < π θ) :
    L.BlackwellDominates K ↔ mutualInfo π K = mutualInfo π L := by
  refine ⟨fun hr => (mutualInfo_le_of_blackwellDominates π hr).antisymm
    (mutualInfo_le_of_blackwellDominates π h), fun he => ?_⟩
  apply simulates_zero.mp
  apply (h.simulatesKL hp).uniform hp le_rfl
  simp [he]

theorem recovered_eq_iff_info (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ)
    (hp : ∀ θ, 0 < π θ) :
    recovered π K G = K ↔ mutualInfo π K = mutualInfo π (G.comp K) := by
  refine ⟨fun he =>
    (BlackwellDominates.equivalent_iff_info
      (show K.BlackwellDominates (G.comp K) from ⟨G, rfl⟩) hp).mp
      ⟨G.reversal (K.marginal π), he⟩, fun he => ?_⟩
  have h := recovered_klDiv π K G
  rw [he, sub_self] at h
  have ha := recovered_joint_absCont π K G
  have hj := (klDiv_eq_zero_iff ha).mp (h.antisymm (klDiv_nonneg ha))
  ext θ y
  apply mul_left_cancel₀ (hp θ).ne'
  exact congrArg (fun D : ProbDist (Θ × Y) ℝ => D (θ, y)) hj.symm

end Rati.Learning.Channel
