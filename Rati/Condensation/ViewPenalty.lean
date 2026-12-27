/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ViewSampleCost

/-!
# A continuous price allowance depending only on the inspected fraction
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r M N : ℕ} {t B C I : ℝ} (a : Scale n r t)

def linearCost (M N : ℕ) (C : ℝ) :=
  23 + log M + log (sampleConstant N) + 4 * log C + 3 * M

def surcharge (M N : ℕ) (B C t : ℝ) :=
  deviation B (√((2*C+4)*modulus t)) + linearCost M N C * modulus t

@[simp] theorem surcharge_zero : surcharge M N B C 0 = 0 := by
  simp [surcharge,deviation]

theorem surcharge_continuous : Continuous (surcharge M N B C) := by
  unfold surcharge deviation
  fun_prop

theorem surcharge_small (M N : ℕ) (B C : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ t ∈ Ioc (0:ℝ) δ, surcharge M N B C t < ε := by
  have p : surcharge M N B C 0 < ε := by rwa [surcharge_zero]
  obtain ⟨u,h,g⟩ := Metric.continuousAt_iff.mp surcharge_continuous.continuousAt
    (ε - surcharge M N B C 0) (sub_pos.mpr p)
  refine ⟨min (u/2) (1/2),lt_min (half_pos h) (by norm_num),min_le_right _ _,fun t m => ?_⟩
  have b : dist t 0 < u := by
    rw [Real.dist_eq,sub_zero,abs_of_pos m.1]
    exact (m.2.trans (min_le_left _ _)).trans_lt (half_lt_self h)
  have r := g b
  rw [Real.dist_eq,abs_lt] at r
  linarith only [r.2]

private theorem add_unit {x : ℝ} (p : 0 ≤ x) : log (exp x + 1) ≤ log 2 + x := by
  nth_rw 2 [← log_exp x]
  rw [← log_mul two_ne_zero (exp_pos _).ne']
  exact log_le_log (by positivity) (by linarith only [Real.one_le_exp p])

include a in
theorem Scale.capped_le {z : ℝ} (m : 0 < M) (v : 0 < N) (i : 0 ≤ I) (c : 1 ≤ C) (p : 0 ≤ z) :
    tableCost M N r n C t (exp (n * I + z)) - n * I + 3 * listCost M n r ≤
      z + linearCost M N C * (n * modulus t) := by
  have h := add_unit (add_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) i) p)
  unfold tableCost linearCost
  linarith only [a.sample_le c v,a.reserve_le m,a.list_le M,a.log_two,h]

include a in
theorem Scale.table_le (m : 0 < M) (v : 0 < N) (i : 0 ≤ I) (c : 1 ≤ C) :
    tableCost M N r n C t (exp (n * (I + deviation B (tilt r n C t)))) -
      n * I + 3 * listCost M n r ≤ n * surcharge M N B C t := by
  have u : 0 ≤ deviation B (tilt r n C t) := by unfold deviation tilt; positivity
  have h := a.capped_le m v i c (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) u)
  have j : n * deviation B (tilt r n C t) ≤ n * deviation B (√((2*C+4)*modulus t)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (a.tilt_le c) (by positivity))
      (Nat.cast_nonneg _)
  rw [mul_add (n:ℝ) I]
  unfold surcharge
  linarith only [h,j]

end Rati.Condensation.Law.Marginal
