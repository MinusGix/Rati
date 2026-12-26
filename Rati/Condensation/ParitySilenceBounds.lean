/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCorrelation

/-!
# Quadratic bounds for the entropy of the silent outcome

The lower estimate is uniform up to a half. The upper bound will
compare a veto with an unmodified mark.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

private theorem silence_deriv (c : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun t => negMulLog (1 - t) - (t - c * t ^ 2))
      (log (1 - x) + 2 * c * x) x := by
  have d := hasDerivAt_id' x
  apply (((hasDerivAt_negMulLog (sub_pos.mpr hx).ne').comp x (d.const_sub 1)).sub
    (d.sub ((d.pow 2).const_mul c))).congr_deriv
  ring

theorem silence_lower {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    x - 0.7 * x ^ 2 ≤ negMulLog (1 - x) := by
  let f := fun t => negMulLog (1 - t) - (t - 0.7 * t ^ 2)
  have der (t) (h : t ∈ Icc (0 : ℝ) (1 / 2)) : DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t := by
    have d := silence_deriv 0.7 (x := t) (by linarith only [h.2])
    refine ⟨d.differentiableAt,?_⟩
    unfold f
    rw [d.deriv]
    have c := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
      (show (2 : ℝ)⁻¹ ∈ Ioi (0 : ℝ) from by norm_num)
      (show 0 ≤ 1 - 2 * t by linarith only [h.2]) (show 0 ≤ 2 * t by linarith only [h.1])
      (by ring)
    simp only [smul_eq_mul,log_one,log_inv] at c
    rw [show (1 - 2 * t) * 1 + 2 * t * 2⁻¹ = 1 - t by ring] at c
    linarith only [c,h.1,mul_le_mul_of_nonneg_right ln_two.2 h.1]
  have mono : MonotoneOn f (Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t h => (der t h).1.continuousAt.continuousWithinAt)
      (fun t h => (der t (interior_subset h)).1.differentiableWithinAt)
      (fun t h => (der t (interior_subset h)).2)
  simpa [f] using mono (by norm_num) hx hx.1

theorem entropy_quadratic {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    envelope x - 0.7 * x ^ 2 ≤ binEntropy x ∧ binEntropy x ≤ envelope x - x ^ 2 / 2 := by
  let f := fun t => negMulLog (1 - t) - (t - 0.5 * t ^ 2)
  have der (t) (h : t ∈ Icc (0 : ℝ) (1 / 2)) : DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    have pos : 0 < 1 - t := by linarith only [h.2]
    have d := silence_deriv 0.5 (sub_pos.mp pos)
    refine ⟨d.differentiableAt,?_⟩
    unfold f
    rw [d.deriv]
    linarith only [log_le_sub_one_of_pos pos]
  have mono : AntitoneOn f (Icc 0 (1 / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t h => (der t h).1.continuousAt.continuousWithinAt)
      (fun t h => (der t (interior_subset h)).1.differentiableWithinAt)
      (fun t h => (der t (interior_subset h)).2)
  have k := mono (by norm_num) hx hx.1
  simp [f] at k
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,envelope]
  constructor <;> linarith only [silence_lower hx,k]

end Rati.Condensation.NoisyParity.Masks.Weak
