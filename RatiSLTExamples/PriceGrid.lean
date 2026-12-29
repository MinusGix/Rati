/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportGrid
import RatiSLTExamples.PriceQuestions

/-!
# How precise must the private coin be to make the right prediction?

With two observations per person, a single question known in advance
can support asymmetric costs. Its private uniform seed must grow at
a rate determined by the price. The link condition is independent
of the seed condition.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

namespace SignPrediction
open TwoReports BinaryLink

variable {N M : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {c : ℝ}
    {Q : ℕ → Question} {μ ν : Population}

def priceWeight (c : ℝ) := (1 - c) / (2 * (1 + c))

theorem priceWeight_zero (hc : 0 < c) : priceWeight c = 0 ↔ c = 1 := by
  rw [priceWeight, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero, eq_comm]

theorem priceWeight_abs (hc : 0 < c) : |priceWeight c| = |c - 1| / (2 * (1 + c)) := by
  rw [priceWeight, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < 2 * (1 + c))]

theorem weighted_gap (hc : 0 < c) (μ : Population) :
    gap c μ = 2 * (1 + c) * weightedMoments (priceWeight c) μ + (1 - c) := by
  rw [gap_eq, weightedMoments, priceWeight]
  field_simp
  ring

theorem weighted_profile (hc : 0 < c) (μ ν : Population) :
    weightedMoments (priceWeight c) μ = weightedMoments (priceWeight c) ν ↔
      gapProfile (prices fun _ : Unit => c) μ = gapProfile (prices fun _ : Unit => c) ν := by
  rw [price_gaps (p := fun _ : Unit => c) (fun _ => hc)]
  simp only [forall_const, weighted_gap hc, add_left_inj,
    mul_right_inj' (show 2 * (1 + c) ≠ 0 by positivity)]

theorem changing_mix (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (d : ℕ → ℝ) (Q : ℕ → Question) :
    SimulatesMix (changing L d Q) (changing L d Q) (mixtures Signal) :=
  simulate_questions (affine_individual (design N d)) L
    (fun i (_ : Unit) => Q i) (fun _ _ => ())

local instance : Nonempty Population := ⟨neutral⟩

/-- The same table and the same replies are used in both directions. -/
theorem table_choice (hc : 0 < c) :
    (∃ R, Acts (changing L d Q) (actionRegret (utility c)) R) ↔
      ∃ T, Consistent (changing L d Q) (weightedMoments (priceWeight c)) T := by
  have h := (changing_mix L d Q).factor_pointwise
    (u := prices fun _ : Unit => c) (fun _ _ => polynomialAverage_continuous _)
    (fun _ _ => polynomialAverage_affine _) (continuous_weighted _) (weighted_profile hc)
  exact ⟨fun e => h.mp (fun _ => e), fun e => h.mpr e ()⟩

theorem table_choice_uniform (hc : 0 < c) :
    (∃ R, ActsUniformly (changing L d Q) (actionRegret (utility c)) R) ↔
      Estimable (changing L d Q) (weightedMoments (priceWeight c)) := by
  have h := (changing_mix L d Q).factor_uniform
    (u := prices fun _ : Unit => c) (fun _ _ => polynomialAverage_continuous _)
    (fun _ _ => polynomialAverage_affine _) (continuous_weighted _) (weighted_profile hc)
  exact ⟨fun e => h.mp (fun _ => e), fun e => h.mpr e ()⟩

theorem no_finite_tables (hc : 0 < c) (hn : c ≠ 1) (hs : Vanishing (design N d))
    {I : Type*} [Finite I] (U : I → Question) (j : ℕ → I) :
    ¬ ∃ R, Acts (changing L d (U ∘ j)) (actionRegret (utility c)) R := by
  rw [table_choice hc]
  exact weighted_no_finite (mt (priceWeight_zero hc).mp hn) hs U j

theorem price_grid (hc : 0 < c) (hs : Vanishing (design N d)) (hm : ∀ i, 0 < M i) :
    (∃ Q : ℕ → Question, (∀ i, Grid (M i) (Q i)) ∧
      ∃ R, Acts (changing L d Q) (actionRegret (utility c)) R) ↔
      GridEnough M d (priceWeight c) ∧
        LinkEnough (design N d) L (if c = 1 then 1 else 2) := by
  simp_rw [table_choice hc]
  rw [weighted_grid_iff hs hm]
  simp only [priceWeight_zero hc]

theorem price_grid_uniform (hc : 0 < c) (hs : Vanishing (design N d)) (hm : ∀ i, 0 < M i) :
    (∃ Q : ℕ → Question, (∀ i, Grid (M i) (Q i)) ∧
      ∃ R, ActsUniformly (changing L d Q) (actionRegret (utility c)) R) ↔
      GridEnough M d (priceWeight c) ∧
        LinkEnough (design N d) L (if c = 1 then 1 else 2) := by
  simp_rw [table_choice_uniform hc]
  simp only [← priceWeight_zero hc]
  refine ⟨?_, fun h => weighted_grid_uniform hs hm h.1 h.2⟩
  rintro ⟨Q, hg, R, hr⟩
  exact (weighted_grid_iff hs hm).mp ⟨Q, hg, R, hr.consistent⟩

theorem price_precision (hc : 0 < c) (hm : ∀ i, 0 < M i) :
    (∃ Q : ℕ → Question, (∀ i, Grid (M i) (Q i)) ∧
      ∃ R, ActsUniformly (changing direct twoActions.d Q) (actionRegret (utility c)) R) ↔
      let a := |c - 1| / (2 * (1 + c))
      Tendsto (fun i => min a ((M i : ℝ) / (i + 1))) atTop (𝓝 a) := by
  rw [price_grid_uniform (d := twoActions.d) (N := twoActions.N) hc twoActions_vanish hm]
  refine (and_iff_left (direct_enough _)).trans ?_
  simp only [GridEnough, priceWeight_abs hc, twoActions, mul_one_div]

/-- At a threefold cost, a quarter as many seed outcomes as for the
sum of the moments suffices, rounding the denominator upwards. -/
theorem quarter_grid :
    ∃ Q : ℕ → Question, (∀ i, Grid (i / 4 + 1) (Q i)) ∧
      ∃ R, ActsUniformly (changing direct twoActions.d Q) (actionRegret (utility 3)) R := by
  apply (price_precision (by norm_num : (0 : ℝ) < 3)
    (M := fun i => i / 4 + 1) (fun _ => Nat.succ_pos _)).mpr
  refine tendsto_const_nhds.congr fun i => (min_eq_left ?_).symm
  have h : (i : ℝ) + 1 ≤ ((i / 4 + 1 : ℕ) : ℝ) * 4 := by exact_mod_cast
    (show i + 1 ≤ (i / 4 + 1) * 4 by omega)
  rw [le_div_iff₀ (by positivity)]
  norm_num at h ⊢
  linarith only [h]

end SignPrediction

end Rati.SLT.DiscountProbe.FreshPanel
