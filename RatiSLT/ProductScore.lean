/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuadraticScore

/-! # A common quadratic score for independent experiments

Scores, information and remainder budgets add. The proof
allows different alphabets, sample sizes and designs in
each experiment and includes empty products.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)]
    {P : ∀ i, unitInterval → ProbDist (Y i) ℝ} {Z : ∀ i, Y i → ℝ} {J H : I → ℝ}

theorem logEvidence_pi (h : ∀ i, QuadraticScore (P i) (Z i) (J i) (H i))
    (s : unitInterval) :
    logEvidence (fun v => ProbDist.pi fun i => P i v) s =
      fun x => ∑ i, logEvidence (P i) s (x i) := by
  funext x
  simp only [logEvidence, logRatio, ProbDist.pi_apply, ← prod_div_distrib]
  exact Real.log_prod (fun i _ => (div_pos ((h i).positive _ _) ((h i).positive _ _)).ne')

theorem QuadraticScore.pi (h : ∀ i, QuadraticScore (P i) (Z i) (J i) (H i)) :
    QuadraticScore (fun v => ProbDist.pi fun i => P i v) (fun x => ∑ i, Z i (x i))
      (∑ i, J i) (∑ i, H i) := by
  constructor
  · intro v x
    exact prod_pos fun i _ => (h i).positive v _
  · exact sum_nonneg fun i _ => (h i).budget
  · rw [ProbDist.expect_pi_sum _ Z]
    exact sum_eq_zero fun i _ => (h i).mean
  · rw [ProbDist.expect_pi_sum_sq _ Z (fun i => (h i).mean)]
    exact sum_congr rfl fun i _ => (h i).second
  · rw [ProbDist.fourthCumulant_pi _ Z]
    exact sum_le_sum fun i _ => (h i).fourth
  · intro v s hs
    rw [logEvidence_pi h, ProbDist.expect_pi_sum _ (fun i => logEvidence (P i) s),
      sum_mul, sum_mul, ← sum_sub_distrib, sum_mul, sum_mul]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (h i).bias v s hs)
  · intro v s hs
    rw [logEvidence_pi h, ProbDist.centralSecond_pi _ (fun i => logEvidence (P i) s),
      sum_mul]
    exact sum_le_sum fun i _ => (h i).spread v s hs
  · intro v s hs
    rw [logEvidence_pi h, ProbDist.fourthCumulant_pi _ (fun i => logEvidence (P i) s),
      sum_mul]
    exact sum_le_sum fun i _ => (h i).tails v s hs
  intro v
  choose c hc using fun i => (h i).coupled v
  refine ⟨ProbDist.Coupling.tensor c, fun s hs => ?_⟩
  unfold scoreError
  rw [logEvidence_pi h, ProbDist.Coupling.tensor_error c Z (fun i => logEvidence (P i) s),
    sum_mul, sum_mul]
  exact sum_le_sum fun i _ => hc i s hs

end Rati.SLT.Switch
