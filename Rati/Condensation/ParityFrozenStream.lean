/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenRate
import Rati.Condensation.ParityFrozenRecovery
import Rati.Learning.SampleSimulation

/-!
# Simulating a gate stream at fixed accuracy

Estimate the gate probability once and draw an entire sample at
that estimate. The samples share a random parameter. The bound is
for their joint law, including the resulting dependence.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open Rati.Math.Triangular

def trim (x : ℝ) := max (1 / 4) (min x (1 / 2))

theorem trim_mem (x : ℝ) : trim x ∈ Icc (1 / 4 : ℝ) (1 / 2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem trim_error {t : ℝ} (h : t ∈ Icc (1 / 4 : ℝ) (1 / 2)) (x : ℝ) :
    (t - trim x) ^ 2 ≤ (x - t) ^ 2 := by
  unfold trim
  rcases le_total x (1 / 2) with hx|hx
  · rw [min_eq_left hx]
    rcases le_total (1 / 4) x with hl|hl
    · rw [max_eq_right hl, sub_sq_comm]
    rw [max_eq_left hl]
    nlinarith only [hl, h.1]
  rw [min_eq_right hx, max_eq_right (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)]
  nlinarith only [hx, h.2]

def draw (x : ℝ) : ProbDist Bool ℝ :=
  ProbDist.mix (trim x) ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans (trim_mem x).1)
    ((trim_mem x).2.trans (by norm_num)) (ProbDist.dirac false) (ProbDist.dirac true)

theorem draw_yes (x : ℝ) : draw x true = trim x := by simp [draw]

theorem draw_error (P : ProbDist Bool ℝ) (h : P true ∈ Icc (1 / 4 : ℝ) (1 / 2)) (x : ℝ) :
    P.triangular (draw x) ≤ 8 / 3 * (x - P true) ^ 2 := by
  have hf (Q : ProbDist Bool ℝ) : Q false = 1 - Q true := by
    have hu := Q.sum_eq_one
    rw [Fintype.sum_bool] at hu
    linarith
  have ht := trim_mem x
  let s := P true + trim x
  have h₁ : 1 / 2 ≤ s := by unfold s; linarith only [h.1, ht.1]
  have h₂ : s ≤ 1 := by unfold s; linarith only [h.2, ht.2]
  have hs : 3 / 4 ≤ s * (2 - s) := by nlinarith only [h₁, h₂]
  have hp : 0 < s := by linarith
  have hq : 0 < 2 - s := by linarith
  rw [ProbDist.triangular, Fintype.sum_bool, hf P, hf (draw x), draw_yes, term, term,
    show 1 - P true - (1 - trim x) = -(P true - trim x) by ring, neg_sq,
    show 1 - P true + (1 - trim x) = 2 - s by unfold s; ring]
  change _ / s + _ / (2 - s) ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (trim_error h x)
    (by norm_num : (0 : ℝ) ≤ 8 / 3))
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (P true - trim x))]

namespace Device
variable (D : Device)

/-- A fixed tolerance for the entire sample costs at most
a constant times the target length. -/
theorem stream_bound {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (D.flags.iid m).Simulates (D.gates.iid n) (√(248 * n / m)) := by
  let z : (Fin m → Bool × Bool) → ℝ := ProbDist.sampleAverage inverseScore
  let G := fun i => draw (z i)
  refine ⟨⟨fun i => (G i).iid n⟩, fun w => ?_⟩
  have ht : D.gateLaw w true ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
    rw [D.gate_yes]
    constructor <;> linarith only [w.pos, w.small]
  let P := (D.flagLaw w).iid m
  let Q := D.gateLaw w
  have he : P.expect (fun i => (z i - Q true) ^ 2) ≤ 186 / m := by
    unfold Q P z
    rw [← D.inverse_average, ProbDist.variance_sampleAverage _ _ hm]
    exact div_le_div_of_nonneg_right ((sub_le_self _ (sq_nonneg _)).trans (D.inverse_second w))
      (Nat.cast_nonneg _)
  have hh := P.expect_mono (fun i => draw_error Q ht (z i))
  rw [ProbDist.expect_const_mul] at hh
  apply Real.le_sqrt_of_sq_le
  refine (P.tv_sample_le Q G n).trans ?_
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left he
    (by norm_num : (0 : ℝ) ≤ 8 / 3))) (by positivity : (0 : ℝ) ≤ n / 2)).trans_eq ?_
  ring

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
