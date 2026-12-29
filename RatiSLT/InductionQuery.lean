/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionOptimum
import RatiSLT.InductionSearch

/-!
# An exact exchange rate between query complexity and market capital

At horizon n, a fresh draw from the prior passes the likelihood test
with probability z n / z 0. Its expected query complexity at arbitrarily
high confidence equals the largest surviving market capital from one
dollar of risk. This measures access to the sampling oracle.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Filter MeasureTheory SingularLearningTheory Asymptotics
open scoped ENNReal

def effort (z : Pay) (n : ℕ) := z 0 / z n

namespace Evidence

variable {z : Pay} (h : Evidence z)

def oracle (n : ℕ) : Search.Source Unit where
  prob _ := z n / z 0
  price _ := 1
  unit _ :=
    ⟨(div_pos (h.pos n) (h.pos 0)).le, (div_le_one (h.pos 0)).mpr
      (antitone_nat_of_succ_le h.step (Nat.zero_le n))⟩
  nonneg _ := zero_le_one

include h in
theorem effort_pos (n : ℕ) : 0 < effort z n := div_pos (h.pos _) (h.pos _)

theorem query (n : ℕ) (B : ℝ) : (h.oracle n).Can B ↔ effort z n ≤ B := by
  have eq (i : Unit) : effort z n * (h.oracle n).prob i = (h.oracle n).price i := by
    change z 0 / z n * (z n / z 0) = 1
    have := (h.pos 0).ne'
    have := (h.pos n).ne'
    field_simp
  exact (h.oracle n).optimal (i := ()) (div_pos (h.pos n) (h.pos 0)) (h.effort_pos n)
    (fun i => (eq i).le) (eq ()).symm B

theorem exchange (n : ℕ) (B : ℝ) : (h.oracle n).Can B ↔
    ∀ q, (∀ i, -1 ≤ profit (missing z) q (i + 1) ∧
      -1 ≤ profit (missing z) q (i + 1) - q i) →
      1 + profit (missing z) q n ≤ B := by
  rw [h.query]
  constructor
  · exact fun cap q low => ((h.optimum n).2 ⟨q, low, rfl⟩).trans cap
  · intro upper
    rw [effort, ← h.best]
    exact upper _ h.best_funded

end Evidence

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
    {K : W → ℝ} {l m : ℝ}

theorem initial (μ : Measure W) (S : Set W) (K : W → ℝ) : Z μ S K 0 = μ.real S := by
  simp [Z, laplaceIntegral, Measure.real]

namespace Volume

variable (h : Volume μ S K l m)
include h

theorem oracle_prob (n : ℕ) (i : Unit) : (h.evidence.oracle n).prob i =
    (∫ w in S, Real.exp (-((n:ℝ) * K w)) ∂μ) / μ.real S := by
  change Z μ S K n / Z μ S K 0 = _
  rw [initial]
  rfl

/-- The singularity controls sampling work with the multiplicity in
the denominator. This statement includes optimality over randomized
finite retry plans at arbitrary confidence. -/
theorem query_rate :
    effort (Z μ S K) =Θ[atTop] (fun n : ℕ => (n:ℝ)^l * Real.log n ^ (1-m)) := by
  have hZ := (h.law.laplace_isTheta h.measurable.aemeasurable
    ((ae_restrict_mem h.region).mono h.nonneg) h.finite).comp_tendsto tendsto_natCast_atTop_atTop
  unfold effort
  simp only [div_eq_mul_inv]
  refine IsTheta.const_mul_left (h.evidence.pos 0).ne' (hZ.inv.trans_eventuallyEq ?_)
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, laplaceScale, mul_inv_rev, Real.rpow_neg (Nat.cast_nonneg n),
    inv_inv, show 1-m = -(m-1) by ring, Real.rpow_neg (Real.log_pos hp).le]
  ring

end Volume

end Rati.SLT.Disclosure
