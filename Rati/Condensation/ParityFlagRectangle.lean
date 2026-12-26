/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagDistance
import Rati.Condensation.ParityLocalCut

/-!
# Joint cost of the most frequent label

Evaluate the likelihood test using just the four bit-conditional
retention rates. The rectangle theorem reduces their contribution to
ordinary aligned priority on the two majority-flag sizes.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

theorem ideal_cut : E.ideal.retained =
    Local.cut n E.x E.y (fun i => !E.marked i) (fun j => !E.swap.marked j) := by
  funext w
  change E.P w * (1 - E.union w) = _
  by_cases a : E.marked w.1 = true <;> by_cases b : E.swap.marked w.2 = true <;>
    simp [union,majority_eq,Local.cut,P,a,b]

theorem ideal_integrate (f : Bool → Bool → ℝ) :
    (∑ w, E.ideal.retained w * f (E.x.bit w.1) (E.y.bit w.2)) =
      Local.integrate n.p (1-E.rate false) (1-E.rate true)
        (1-E.swap.rate false) (1-E.swap.rate true) f := by
  rw [ideal_cut]
  simpa only [Local.cut,ite_mul,zero_mul,Local.rate_compl] using!
    Local.rectangle_sum n E.x E.y (fun i => !E.marked i) (fun j => !E.swap.marked j) f

theorem ideal_mass :
    Local.mass n.p (1-E.rate false) (1-E.rate true) (1-E.swap.rate false)
      (1-E.swap.rate true) = 1 - E.ideal.mass := by
  rw [← Local.integrate_one,← E.ideal_integrate,← E.ideal.retained_total]
  simp

/-- The rectangle identity holds for all mark sizes, including empty silence. -/
theorem ideal_rect : contribution E.ideal.retained =
    Local.rect n.p (1-E.rate false) (1-E.rate true)
      (1-E.swap.rate false) (1-E.swap.rate true) := by
  rw [ideal_cut,Local.cut_contribution]
  simp only [Local.rate_compl]
  rfl

/-- Exact joint cost on the silent rectangle. Here the values of the
likelihood ratio on removed cells do not matter. -/
theorem ideal_contribution :
    contribution E.ideal.retained = ∑ w, E.ideal.retained w * log (E.tilt w) := by
  apply Finset.sum_congr rfl
  intro w _
  rcases E.majority_binary w.1 with a | a <;> rcases E.swap.majority_binary w.2 with b | b
  · have d : E.ideal.d w = 0 := by change E.union w = 0; simp [union,a,b]
    rw [reference,retained_row,retained_col,retained_total,← E.ideal_swap,
      ideal_miss,ideal_miss,a,b,sub_zero,one_mul,one_mul]
    rw [retained,d,sub_zero,mul_one]
    congr 2
    change E.P w / (E.x.marginal.p w.1 * (1-E.chance w.1) *
      (E.y.marginal.p w.2 * (1-E.swap.chance w.2)) / (1-E.ideal.mass)) = _
    have l := (E.x.marginal.pos w.1).ne'
    have r := (E.y.marginal.pos w.2).ne'
    rw [P_eq,tilt,div_div_eq_mul_div,show E.x.marginal.p w.1 * (1-E.chance w.1) *
        (E.y.marginal.p w.2 * (1-E.swap.chance w.2)) =
      (E.x.marginal.p w.1 * E.y.marginal.p w.2) *
        ((1-E.chance w.1) * (1-E.swap.chance w.2)) by ring,
      mul_assoc (_ * E.y.marginal.p _),mul_div_mul_left _ _ (mul_ne_zero l r)]
  all_goals
    have d : E.ideal.d w = 1 := by change E.union w = 1; simp [union,a,b]
    simp [retained,d]

theorem ideal_log_of_small (_hx : E.size < 1 / 2) (_hy : E.swap.size < 1 / 2) :
    (∑ w, E.ideal.retained w * log (E.tilt w)) =
      Local.rect n.p (1-E.rate false) (1-E.rate true)
        (1-E.swap.rate false) (1-E.swap.rate true) :=
  E.ideal_contribution.symm.trans E.ideal_rect

theorem ideal_joint (hx : E.size < 1 / 2) (hy : E.swap.size < 1 / 2) :
    Priority.joint n.p (2 * E.size) (2 * E.swap.size) ≤ contribution E.ideal.retained := by
  rw [ideal_rect]
  have s := Local.rect_minimum n (E.rate_pos false) (E.rate_pos true)
    (by rw [rates]; linarith only [hx]) (E.swap.rate_pos false) (E.swap.rate_pos true)
    (by rw [rates]; linarith only [hy])
  rwa [E.rates,E.swap.rates] at s

variable (h : VeryHigh n) (hx : Close n E.size) (hy : Close n E.swap.size)
include h hx hy

theorem ideal_log :
    (∑ w, E.ideal.retained w * log (E.tilt w)) =
      Local.rect n.p (1-E.rate false) (1-E.rate true)
        (1-E.swap.rate false) (1-E.swap.rate true) :=
  E.ideal_log_of_small (by linarith only [hx.upper,h.small]) (by linarith only [hy.upper,h.small])

theorem rectangle_lower (small : E.mass ≤ 2 * information n) :
    Priority.joint n.p (2*E.size) (2*E.swap.size) + E.error/32 ≤ contribution E.retained := by
  have t := E.tilt_lower h hx hy small
  rw [← E.ideal_contribution] at t
  exact (add_le_add_left (E.ideal_joint (by linarith only [hx.upper,h.small])
    (by linarith only [hy.upper,h.small])) _).trans t

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
