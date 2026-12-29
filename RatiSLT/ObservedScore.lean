/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreBarrier

/-! # Observed information and simultaneous likelihood control

One array of scores represents the full realized likelihood
curve. Two moment bounds at the endpoint control atypical
curvature and every large individual score.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology
open LikelihoodOrder

variable {I : Type*} [Fintype I] {r : I → ℝ} {s t z w J R Q F ε : ℝ}
    {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ} {B U : ℝ} {f : A → Bool}
variable {X : A → I → ℝ} {H : ℝ}

def sampleFourth (r : I → ℝ) := ∑ i, r i ^ 4

theorem sampleFourth_nonneg (r : I → ℝ) : 0 ≤ sampleFourth r :=
  Finset.sum_nonneg fun _ _ => by positivity

structure ObservedScore (P : unitInterval → ProbDist A ℝ) (X : A → I → ℝ) (J H : ℝ) : Prop where
  positive : ∀ i, 0 < P 0 i
  valid : ∀ i j, -1 < X i j
  ratio : ∀ i s, P s i / P 0 i = exp (sampleLog (X i) s.val)
  variance : (P 0).expect (fun i => (observedInfo (X i) - J) ^ 2) ≤ H
  fourth : (P 0).expect (fun i => sampleFourth (X i)) ≤ H

theorem ObservedScore.mono (h : ObservedScore P X J H) (hk : H ≤ B) :
    ObservedScore P X J B :=
  ⟨h.positive, h.valid, h.ratio, h.variance.trans hk, h.fourth.trans hk⟩

theorem ObservedScore.continuous (h : ObservedScore P X J H) (i : A) :
    Continuous fun s => P s i := by
  have hl : Continuous (fun s : unitInterval => sampleLog (X i) s.val) := by
    unfold sampleLog
    refine continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.add (continuous_subtype_val.mul continuous_const)).log
      (fun s => (cell_factor (h.valid i j) s.property).ne')
  exact ((Real.continuous_exp.comp hl).mul (continuous_const (y := P 0 i))).congr
    fun s => ((div_eq_iff (h.positive i).ne').mp (h.ratio i s)).symm

theorem ObservedScore.mgf (h : ObservedScore P X J H) (s : unitInterval) :
    (P 0).expect (fun i => exp (sampleLog (X i) s.val)) = 1 := by
  refine Eq.trans ?_ (P s).sum_eq_one
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← h.ratio i s, mul_div_cancel₀ _ (h.positive i).ne']

theorem sampleFourth_test (ht : 0 < t) {i : I} (hi : t⁻¹ < |r i|) :
    1 ≤ t ^ 4 * sampleFourth r := by
  have hh : 1 < t * |r i| := by
    rw [mul_comm]
    exact (inv_lt_iff_one_lt_mul₀ ht).mp hi
  have he := one_le_pow₀ hh.le (n := 4)
  rw [mul_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ r i ^ 4)] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => r j ^ 4) (fun _ _ => by positivity)
      (Finset.mem_univ i)) (by positivity))

end Rati.SLT.Switch
