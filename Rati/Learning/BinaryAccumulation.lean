/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryHistory
import Rati.Learning.AffineEstimation

/-!
# Estimation from one common bit per panel

Sum the individual channel scores and divide by the square root
of the total link strength, with value zero on a useless panel.
The variance is at most two even with arbitrarily different links.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open ProbDist Real Experiments

section
variable {Y : Type*} [Fintype Y] {n : ℕ}
    (K : Fin n → Channel Bool Y ℝ) (p : ProbDist Bool ℝ)

def signedMean (p : ProbDist Bool ℝ) := 2 * p true - 1

def panelScore (w : Fin n → Y) := (√(total K))⁻¹ * ∑ j, score (K j) (w j)

theorem panelScore_mean :
    (replies K p).expect (panelScore K) = √(total K) * signedMean p := by
  have h : (replies K p).expect (fun w => ∑ j, score (K j) (w j)) =
      signedMean p * total K := by
    rw [ProbDist.expect_sum (replies K p)
      (fun (j : Fin n) (w : Fin n → Y) => score (K j) (w j)), total, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [replies, ProbDist.expect_pi_eval (fun i => p.bind (K i).kernel) j (score (K j)),
      expect_score]
    rfl
  unfold panelScore
  rw [expect_const_mul, h, mul_left_comm, inv_mul_eq_div,
    Real.div_sqrt, mul_comm]

theorem panelScore_variance :
    (replies K p).expect (fun w => (panelScore K w - √(total K) * signedMean p)^2) ≤ 2 := by
  let f := fun j y => score (K j) y - signedMean p * strength (K j)
  have hz (j) : (p.bind (K j).kernel).expect (f j) = 0 := by
    simp [f, ProbDist.expect_sub, ProbDist.expect_const, expect_score, signedMean]
  have hf (j) : (p.bind (K j).kernel).expect (fun y => f j y ^ 2) ≤ 2 * strength (K j) := by
    unfold f
    rw [centered_second, expect_score, signedMean, sub_self]
    linarith only [score_moment (K j) p, sq_nonneg ((2 * p true - 1) * strength (K j))]
  have he (w : Fin n → Y) : (panelScore K w - √(total K) * signedMean p)^2 =
      (√(total K))⁻¹ ^ 2 * (∑ j, f j (w j))^2 := by
    rw [← mul_pow, panelScore]
    simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    rw [← total, mul_left_comm _ (signedMean p), inv_mul_eq_div _ (total K),
      Real.div_sqrt, mul_comm _ (√_)]
  simp_rw [he]
  rw [ProbDist.expect_const_mul, replies,
    ProbDist.expect_pi_sum_sq _ f hz, inv_pow, Real.sq_sqrt (total_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hf j)
    (inv_nonneg.mpr (total_nonneg K))).trans ?_
  rw [← Finset.mul_sum, ← total, mul_left_comm]
  rcases (total_nonneg K).eq_or_lt with h | h
  · simp [← h]
  rw [inv_mul_cancel₀ h.ne', mul_one]

end

variable {Θ : Type*} {U Y : ℕ → Type*} [∀ i, Fintype (U i)] [∀ i, Fintype (Y i)]
    {N : ℕ → ℕ} {p : Sequence Θ U} {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {b : ∀ i, Channel (U i) Bool ℝ} {F : Θ → ℝ}

def signal (p : Sequence Θ U) (b : ∀ i, Channel (U i) Bool ℝ) (i : ℕ) (x : Θ) :=
  signedMean ((p i x).bind (b i).kernel)

/-- The weighted squared difference of signed input means must
accumulate for every pair with distinct target values. -/
theorem retained_estimate [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    (hm : ∀ i, Continuous (signal p b i)) (hf : Continuous F)
    (hc : ∀ x y : Θ, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u + v = 1 →
      ∃ z, F z = u * F x + v * F y ∧ ∀ i,
        signal p b i z = u * signal p b i x + v * signal p b i y)
    (hd : ∀ x y, F x ≠ F y → ¬ Summable (fun i =>
      total (K i) * (signal p b i x - signal p b i y)^2)) :
    Estimable (retained K p b) F := by
  let P := fun i x => replies (K i) ((p i x).bind (b i).kernel)
  let m := fun i x => √(total (K i)) * signal p b i x
  suffices ∃ a : (n : ℕ) → Fin n → ℝ, ∃ c : ℕ → ℝ, Uniform (accumulated P) F
      (fun n w => (∑ i, a n i * panelScore (K i.val) (w i)) + c n) from
    this.elim fun _ h => h.elim fun _ h' => ⟨_, h'⟩
  apply estimable_accumulated (P := P) (t := fun i => panelScore (K i)) (m := m)
    (by norm_num : (0:ℝ) ≤ 2)
    (fun i x => panelScore_mean (K i) ((p i x).bind (b i).kernel))
    (fun i x => panelScore_variance (K i) ((p i x).bind (b i).kernel))
    (fun i => continuous_const.mul (hm i)) hf
  · intro x y u v hu hv he
    obtain ⟨z, hz, ha⟩ := hc x y u v hu hv he
    refine ⟨z, hz, fun i => ?_⟩
    simp only [m, ha]
    ring
  intro x y he hs
  apply hd x y he
  refine hs.congr fun i => ?_
  simp only [m, ← mul_sub, mul_pow, Real.sq_sqrt (total_nonneg _)]

end Rati.Learning.BinaryLink
