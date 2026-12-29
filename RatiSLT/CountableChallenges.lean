/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryBaseline

/-! # One prior for countably many decision problems

Keep a common state with prescribed mass. At each index a single
challenger in the remaining part of the prior suffices for a
two-point lower bound. Challengers may repeat.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory ProbabilityTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {x : W} {y : ℕ → W} {s : ℝ}

def challengeWeight (s : ℝ) (j : ℕ) := (1 - s) / 2 / 2 ^ j

theorem challengeWeight_pos (hs : s < 1) (j : ℕ) : 0 < challengeWeight s j :=
  div_pos (half_pos (sub_pos.mpr hs)) (by positivity)

theorem countable_challenges (hs : s ∈ Ioo (0 : ℝ) 1) (hy : ∀ j, y j ≠ x) :
    ∃ ρ : ProbabilityMeasure W, (ρ : Measure W).real {x} = s ∧
      ∀ j, ENNReal.ofReal s • Measure.dirac x +
        ENNReal.ofReal (challengeWeight s j) • Measure.dirac (y j) ≤ (ρ : Measure W) := by
  let m := fun j => ENNReal.ofReal (challengeWeight s j) • Measure.dirac (y j)
  let ρ := ENNReal.ofReal s • Measure.dirac x + Measure.sum m
  have hi : IsProbabilityMeasure ρ := by
    constructor
    have he : (∑' j, ENNReal.ofReal (challengeWeight s j)) = ENNReal.ofReal (1 - s) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (challengeWeight_pos hs.2 j).le)
        (summable_geometric_two' (1 - s)), show (∑' j, challengeWeight s j) = 1 - s from
          tsum_geometric_two' _]
    simp only [ρ, add_apply, Measure.sum_apply _ MeasurableSet.univ, m,
      smul_apply, smul_eq_mul, measure_univ, mul_one, he]
    rw [← ENNReal.ofReal_add hs.1.le (sub_nonneg.mpr hs.2.le)]
    simp
  refine ⟨⟨ρ, hi⟩, ?_, fun j => add_le_add le_rfl (Measure.le_sum m j)⟩
  change (ρ {x}).toReal = s
  have hz : ∀ j, m j {x} = 0 := by
    intro j
    simp [m, Measure.dirac_apply', hy j]
  simp [ρ, Measure.sum_apply, hz, ENNReal.toReal_ofReal hs.1.le]

variable {B Y : Type*} [Fintype B] [Nonempty B] [Fintype Y] {L : W → B → ℝ}
    {ρ : Measure W} [IsProbabilityMeasure ρ] {z : W} {q r : ℝ}

theorem risk_of_two_atoms (P : LawFamily W Y) (hl : BoundedLoss L)
    (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hp : ENNReal.ofReal s • Measure.dirac x + ENNReal.ofReal q • Measure.dirac z ≤ ρ)
    (h : ∀ b, r ≤ s * L x b + q * L z b) :
    r * (1 - tvDist (P.law x) (P.law z)) ≤ P.optimalRisk ρ L := by
  let d := P.posteriorAction ρ L
  let f := fun w => (P.law w).expect (fun a => L w (d a))
  have hi := P.actionLoss_integrable (π := ρ) hl d
  have hn : 0 ≤ᵐ[ρ] f := .of_forall fun w => Finset.sum_nonneg fun a _ =>
    mul_nonneg ((P.law w).nonneg a) (hl.nonneg w (d a))
  refine le_trans ?_ (integral_mono_measure hp hn hi)
  have hj (w : W) : Integrable f (Measure.dirac w) := integrable_dirac (by simp)
  rw [integral_add_measure ((hj x).smul_measure ENNReal.ofReal_ne_top)
    ((hj z).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal hq]
  have hh := two_point_loss (P.law x) (P.law z)
    (fun i => mul_nonneg hs (hl.nonneg x (d i)))
    (fun i => mul_nonneg hq (hl.nonneg z (d i))) (fun i => h (d i))
  rwa [ProbDist.expect_const_mul, ProbDist.expect_const_mul] at hh

end Rati.SLT.LawFamily
