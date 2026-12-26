/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagDistance
import Rati.Condensation.ParityLocalLikelihood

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

theorem ideal_integrate (f : Bool → Bool → ℝ) :
    (∑ w, E.ideal.retained w * f (E.x.bit w.1) (E.y.bit w.2)) =
      Local.integrate n.p (1-E.rate false) (1-E.rate true)
        (1-E.swap.rate false) (1-E.swap.rate true) f := by
  have m := Local.rectangle_sum n E.x E.y (fun i => !E.marked i)
    (fun j => !E.swap.marked j) f
  simp only [Local.rate_compl] at m
  refine Eq.trans ?_ m
  apply Finset.sum_congr rfl
  intro w _
  change E.P w * (1 - E.union w) * _ = _
  simp only [union,majority_eq]
  cases E.marked w.1 <;> cases E.swap.marked w.2 <;> simp [P]

theorem ideal_mass :
    Local.mass n.p (1-E.rate false) (1-E.rate true) (1-E.swap.rate false)
      (1-E.swap.rate true) = 1 - E.ideal.mass := by
  rw [← Local.integrate_one,← E.ideal_integrate,← E.ideal.retained_total]
  simp

private def survive (b : Bool) :=
  if b then Local.mix n.p (1-E.rate true) (1-E.rate false)
  else Local.mix n.p (1-E.rate false) (1-E.rate true)

private theorem survive_eq (i : I) :
    E.swap.survive (E.x.bit i) = 1 - E.chance i := by
  rw [chance_eq,survive,Local.mix_compl,Local.mix_compl]
  cases E.x.bit i <;> rfl

private theorem survive_pos (hx : E.size < 1 / 2) (b : Bool) :
    0 < E.survive b := by
  have m (i j : Bool) (e : E.rate i + E.rate j = 2*E.size) :
      0 < Local.mix n.p (1-E.rate i) (1-E.rate j) := by
    have x : 0 < 1-E.rate i := by linarith only [e,E.rate_pos j,hx]
    have y : 0 < 1-E.rate j := by linarith only [e,E.rate_pos i,hx]
    exact add_pos (mul_pos (by linarith [n.small]) x) (mul_pos n.pos y)
  cases b
  · exact m false true E.rates
  · exact m true false (by rw [add_comm,E.rates])

theorem ideal_log_of_small (hx : E.size < 1 / 2) (hy : E.swap.size < 1 / 2) :
    (∑ w, E.ideal.retained w * log (E.tilt w)) =
      Local.rect n.p (1-E.rate false) (1-E.rate true)
        (1-E.swap.rate false) (1-E.swap.rate true) := by
  have pos : 0 < 1-E.ideal.mass := by
    linarith only [E.ideal_small,hx,hy]
  let f (i j : Bool) :=
    log (4 * cell n i j * (1-E.ideal.mass) / (E.swap.survive i * E.survive j))
  have eq (w : I × J) : log (E.tilt w) = f (E.x.bit w.1) (E.y.bit w.2) := by
    unfold f
    rw [E.survive_eq,show E.survive (E.y.bit w.2) = 1-E.swap.chance w.2 from E.swap.survive_eq w.2]
    rfl
  simp_rw [eq]
  rw [E.ideal_integrate]
  have l := Local.rect_log n (a := 1-E.rate false) (b := 1-E.rate true)
    (c := 1-E.swap.rate false) (d := 1-E.swap.rate true)
    (E.survive_pos hx false) (E.survive_pos hx true)
    (E.swap.survive_pos hy false) (E.swap.survive_pos hy true) (E.ideal_mass.trans_gt pos)
  rw [E.ideal_mass] at l
  exact l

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

theorem ideal_joint (hx : E.size < 1 / 2) (hy : E.swap.size < 1 / 2) :
    Priority.joint n.p (2 * E.size) (2 * E.swap.size) ≤ contribution E.ideal.retained := by
  rw [ideal_contribution,E.ideal_log_of_small hx hy]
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
