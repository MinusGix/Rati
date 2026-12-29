/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryStream

/-!
# Square-summable differences preserve the almost sure theory

Reflection and Cauchy–Schwarz give a comparison on every event of
the infinite stream. There is no boundedness hypothesis on the logits.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression DiscountProbe MeasureTheory Filter Set

variable {u v : ℕ → ℝ}

theorem chance_compare {E : Type*} [Fintype E] {p q r : ProbDist E ℝ}
    {C : ℝ} (A : Set E) (h : ∀ x ∈ A, p x ^ 2 * C ^ 2 ≤ q x * r x) :
    p.chance (· ∈ A) * C ≤ Real.sqrt (q.chance (· ∈ A)) := by
  classical
  let f x := Real.sqrt (q x * if x ∈ A then 1 else 0)
  let g x := Real.sqrt (r x)
  have he : p.chance (· ∈ A) * C ≤ ∑ x, f x * g x := by
    rw [ProbDist.chance, ProbDist.expect, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ A
    · simp only [hx, ite_true, mul_one, f, g]
      rw [← Real.sqrt_mul (q.nonneg _)]
      exact Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact h x hx)
    simp [hx, f]
  refine he.trans (Real.le_sqrt_of_sq_le ?_)
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ f g).trans_eq ?_
  have ht x : f x ^ 2 = q x * if x ∈ A then 1 else 0 :=
    Real.sq_sqrt (mul_nonneg (q.nonneg _) (by split <;> norm_num))
  have hi x : g x ^ 2 = r x := Real.sq_sqrt (r.nonneg _)
  simp only [ht, hi, r.sum_eq_one, mul_one]
  rfl

def energyGap (u v : ℕ → ℝ) := ∑' i, (v i - u i) ^ 2

theorem prefix_compare (hs : Summable fun i => (v i - u i) ^ 2) (n : ℕ) (A : Set (Row n)) :
    (streamLaw u).real (ProbDist.samplePrefix n ⁻¹' A) ≤
      Real.sqrt ((streamLaw v).real (ProbDist.samplePrefix n ⁻¹' A)) *
        Real.exp (energyGap u v / 2) := by
  let a (i : Fin n) := u i
  let b (i : Fin n) := v i
  have hh : strength (b-a) ≤ energyGap u v := by
    rw [show strength (b-a) = ∑ i ∈ Finset.range n, (v i - u i) ^ 2 from
      Fin.sum_univ_eq_sum_range (fun i => (v i - u i) ^ 2) n]
    exact hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  rw [stream_chance, stream_chance, ← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv,
    ← Real.exp_neg]
  refine chance_compare (r := law (fun i => 2 * a i - b i)) A ?_
  intro x _
  refine le_trans ?_ (mirror_point a b x)
  rw [sq (Real.exp _), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hh])) (sq_nonneg _)

theorem stream_compare (hs : Summable fun i => (v i - u i) ^ 2)
    {S : Set Stream} (hS : MeasurableSet S) :
    (streamLaw u).real S ≤ Real.sqrt ((streamLaw v).real S) * Real.exp (energyGap u v / 2) :=
  ProbDist.stream_comparison (φ := fun t => Real.sqrt t * Real.exp (energyGap u v / 2))
    (by fun_prop) (fun _ _ h => mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h)
      (Real.exp_pos _).le) (fun n A _ => prefix_compare hs n A) hS

theorem stream_ac (hs : Summable fun i => (v i - u i) ^ 2) :
    streamLaw u ≪ streamLaw v := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h => ?_
  have hh := stream_compare hs hS
  simp only [measureReal_def, h, ENNReal.toReal_zero, Real.sqrt_zero, zero_mul] at hh
  rw [← ofReal_measureReal (μ := streamLaw u) (s := S), ENNReal.ofReal_eq_zero]
  exact hh

theorem same_null_events (hs : Summable fun i => (v i - u i) ^ 2) :
    ae (streamLaw u) = ae (streamLaw v) := by
  apply le_antisymm (stream_ac hs).ae_le
  exact (stream_ac (u := v) (v := u) (by simpa only [sub_sq_comm (u _) (v _)] using hs)).ae_le

end Rati.SLT.BinaryEvidence
