/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNewtonResidual

/-!
# A certified precision schedule for the crossing

A full correction plus coordinate rounding costs at most 300001 times
the square of the incoming error. Spending nineteen bits on this factor
leaves forty bits that double in each round.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Rati.Condensation.Bracket Filter Topology

theorem Nearby.step_bound {b : ℕ} {ε : ℝ} {x : Point ℚ} {y : Point ℝ}
    (h : Nearby b ε x y) (e : Balanced y) :
    Close y (step b x).real (300001 * ε^2) := by
  have z := (h.coeff.good h.fromBox).stable (h.residual e)
  rw [← Rows.real_solve] at z
  have round {x v : ℚ} {t : ℝ} (hv : |(v : ℝ) - (t-x)| ≤ 150 * (2000 * ε ^ 2)) :
      |t - (chop b (x+v) : ℝ)| ≤ 300001 * ε^2 := by
    have g := (chop_error b (x+v)).trans h.accuracy
    rw [Rat.cast_add] at g
    rw [abs_le] at hv g ⊢
    constructor <;> linarith only [hv.1,hv.2,g.1,g.2]
  exact ⟨round z.1,round z.2.1,round z.2.2⟩

/-- The guaranteed radius of all three coordinates. -/
def radius (n : ℕ) := unitError (digits n)

theorem radius_zero : radius 0 = 1 / 2^59 := by norm_num [radius, digits, unitError]

theorem radius_bound (n : ℕ) : radius n ≤ 1 / 2^59 := by
  apply unitError_anti
  unfold digits
  have h : (1 : ℕ) ≤ 2^n := Nat.one_le_two_pow
  omega

theorem working_error (n : ℕ) : unitError (2 * digits n) = radius n ^ 2 := by
  rw [unitError, radius, unitError, mul_comm, pow_mul, div_pow, one_pow]

theorem radius_succ (n : ℕ) : radius (n+1) = 524288 * radius n ^ 2 := by
  have h : digits (n+1) + 19 = digits n * 2 := by unfold digits; rw [pow_succ]; ring
  rw [radius, radius, unitError, unitError, div_pow, one_pow, ← pow_mul, ← h, pow_add]
  norm_num
  ring

/-- One step of certified refinement. Round both logs and coordinates
at twice the incoming precision. -/
theorem advance {n : ℕ} {x : Point ℚ} {y : Point ℝ}
    (hx : Box x.real) (hy : Box y) (e : Balanced y) (h : Close y x.real (radius n)) :
    Close y (step (2 * digits n) x).real (radius (n+1)) := by
  have fine : unitError (2 * digits n) ≤ 0.01 := by
    rw [working_error]
    exact (pow_le_pow_left₀ (unitError_pos _).le (radius_bound n) 2).trans (by norm_num)
  have near : Nearby (2 * digits n) (radius n) x y := ⟨hx,hy,h,(working_error n).le,fine⟩
  have a := near.step_bound e
  have m : 300001 * radius n ^ 2 ≤ radius (n+1) := by
    rw [radius_succ]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact ⟨a.1.trans m,a.2.1.trans m,a.2.2.trans m⟩

theorem radius_limit : Tendsto radius atTop (𝓝 0) := by
  have h : Tendsto digits atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => 2^n) (by intro n; unfold digits; omega)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  change Tendsto (fun n => unitError (digits n)) atTop (𝓝 0)
  simpa only [Function.comp_def, unitError, div_pow, one_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).comp h

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
