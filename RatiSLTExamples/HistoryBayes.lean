/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorTransfer
import RatiSLTExamples.HistoryRisk

/-!
# Learning with the posterior after recording only two counts

For every joint prior on reward and speed in the identifiable rectangle,
even with atoms or dependence, exact conditioning on the two integers
preserves the uniform order for integrated squared error. The same bound
holds for any Lipschitz cost of reward and for the complete record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Rati.Learning MeasureTheory Set PosteriorRisk

def experiment (n : ℕ) (w : ℝ × ℝ) := BinaryRegression.law (predictor n w)

theorem compact_domain : IsCompact domain := isCompact_Icc.prod isCompact_Icc

theorem continuous_experiment (n : ℕ) (a : Fin n → Bool) :
    Continuous fun w => experiment n w a := by
  refine (BinaryRegression.continuous_law a).comp (f := predictor n) (continuous_pi fun i => ?_)
  have hn : (0 : ℝ) < ↑(i.val + 1) := by positivity
  exact ((Real.continuous_const_rpow hn.ne').comp continuous_snd.neg).mul continuous_fst

abbrev Code (n : ℕ) := Bool → Icc (-((n : ℤ) + 1)) (n + 1)

theorem card_code (n : ℕ) : Fintype.card (Code n) = (2 * n + 3) ^ 2 := by
  rw [Fintype.card_fun, Fintype.card_bool]
  have h := Int.card_fintype_Icc_of_le (a := -((n : ℤ) + 1)) (b := n + 1) (by omega)
  congr 1
  omega

def pack (n : ℕ) (a : Fin n → Bool) : Code n :=
  fun j => ⟨encode n a j, abs_le.mp (encode_mem n a j)⟩

def compressed (n : ℕ) (w : ℝ × ℝ) := (experiment n w).map (pack n)

theorem continuous_compressed (n : ℕ) (b : Code n) :
    Continuous fun w => compressed n w b := by
  simp only [compressed, ProbDist.map_apply]
  refine continuous_finsetSum _ fun a _ => ?_
  by_cases h : pack n a = b
  · simpa only [ite_eq_left h] using continuous_experiment n a
  · simp [h, continuous_const]

variable {n : ℕ} (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
  {g : ℝ × ℝ → ℝ} {L : ℝ} (hg : Continuous g)
  (h : ∀ u ∈ domain, ∀ v ∈ domain, |g u - g v| ≤ L * |u.1 - v.1|)
  (hn : 1 ≤ n) (hl : 4 ≤ logSize n)

def bound (n : ℕ) (L : ℝ) := L ^ 2 * (144 / curvature ^ 2 / logSize n)

include hg h hl in
private theorem transfer {Y : Type} [Fintype Y] (p : ℝ × ℝ → ProbDist Y ℝ)
    (hp : ∀ y, Continuous (fun w => p w y)) (est : Y → ℝ)
    (he : ∀ w ∈ domain, (p w).expect (fun y => (est y - w.1) ^ 2) ≤
      144 / curvature ^ 2 / logSize n) :
    PosteriorRisk.risk μ domain g p (report μ domain g p) ≤ bound n L ∧
      drawRisk μ domain g p ≤ 2 * bound n L := by
  have h₁ : 0 < logSize n := by linarith
  exact of_uniform_risk
    (fun y => Moments.of_compact compact_domain continuous_fst (hp y) (fun w => (p w).nonneg _))
    (fun y => Moments.of_compact compact_domain hg (hp y) (fun w => (p w).nonneg _))
    compact_domain.measurableSet h (by positivity) est he

include hg h hn hl

theorem full_bayes :
    PosteriorRisk.risk μ domain g (experiment n) (report μ domain g (experiment n)) ≤ bound n L ∧
      drawRisk μ domain g (experiment n) ≤ 2 * bound n L :=
  transfer μ hg h hl _ (continuous_experiment n) (rule n) fun _ hw => rule_upper hn hl hw

theorem compressed_bayes :
    PosteriorRisk.risk μ domain g (compressed n) (report μ domain g (compressed n)) ≤ bound n L ∧
      drawRisk μ domain g (compressed n) ≤ 2 * bound n L := by
  refine transfer μ hg h hl _ (continuous_compressed n)
    (fun b => decode n fun j => (b j).val) (fun w hw => ?_)
  rw [compressed, ProbDist.expect_map]
  exact rule_upper hn hl hw

omit hg h hn hl in
theorem square_lipschitz (u : ℝ × ℝ) (hu : u ∈ domain) (v : ℝ × ℝ) (hv : v ∈ domain) :
    |u.1 ^ 2 - v.1 ^ 2| ≤ 2 * |u.1 - v.1| := by
  rw [sq_sub_sq, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (abs_add_le _ _).trans ((add_le_add (abs_le.mpr hu.1)
    (abs_le.mpr hv.1)).trans_eq (by norm_num))

omit hg h in
theorem compressed_square :
    let g : ℝ × ℝ → ℝ := fun w => w.1 ^ 2
    PosteriorRisk.risk μ domain g (compressed n) (report μ domain g (compressed n)) ≤ bound n 2 ∧
      drawRisk μ domain g (compressed n) ≤ 2 * bound n 2 :=
  compressed_bayes μ (continuous_fst.pow 2) square_lipschitz hn hl

end Rati.SLT.DiscountProbe.Ages
