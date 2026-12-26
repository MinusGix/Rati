/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityStationary
import Rati.Condensation.ParityPinFormula

/-!
# Weighted comparison at any noise level

At the pin score the two marks solve the singleton equations even
before the crossing. Their joint cost is then at least the score.
Stationarity at the proposed widths lets us compare to that point
using separate concavity.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

open Priority

private theorem peak_at {f : ℝ → ℝ} {x y : ℝ} (conc : ConcaveOn ℝ (Ioo (0 : ℝ) 1) f)
    (d : HasDerivAt f 0 x) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) : f y ≤ f x := by
  rcases lt_trichotomy x y with h|h|h
  · exact (slope_nonpos_iff_of_le h.le).mp
      ((conc.slope_le_deriv hx hy h d.differentiableAt).trans_eq d.deriv)
  · rw [h]
  exact (slope_nonneg_iff_of_le h.le).mp
    (d.deriv.symm.trans_le (conc.deriv_le_slope hy hx h d.differentiableAt))

theorem pin_pos (n : Noise) : 0 < pinScore n := by
  rcases le_total n.p star.p with h|h
  · rw [pinScore_before n h]
    exact budget_pos n
  exact (pinScore_pinned n h).pos

theorem pin_quarter (n : Noise) : pinMass n ∈ Ioc (0 : ℝ) (1 / 4) := by
  have a := (first_zero n).symm.trans_lt
    (first_strict n (start_mem n) (pinScore_budget n) (pin_pos n))
  have b := first_cap n (pinScore_budget n)
  unfold pinMass
  constructor <;> linarith only [a,b]

variable {n : Noise} {α β x y : ℝ}

private theorem interior (h : x ∈ Ioc (0 : ℝ) (1 / 4)) : 2*x ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith only [h.1],by linarith only [h.2]⟩

/-- Stationary prices on two widths up to one quarter. The statement
is valid on both sides of the change of optimizer. -/
theorem anchor (stationary : Stationary n x y α β)
    (hx : x ∈ Ioc (0 : ℝ) (1 / 4)) (hy : y ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : 0 ≤ α) (hb : 0 ≤ β) :
    (1 + α + β) * pinScore n ≤ weighted n α β (2 * x) (2 * y) := by
  have budget := pinScore_budget n
  have u : firstMark n (pinScore n) ∈ Ioo (0:ℝ) 1 := by
    rw [pinMass_eq]
    exact interior (pin_quarter n)
  have v : secondMark n (pinScore n) ∈ Ioo (0:ℝ) 1 :=
    ⟨(second_zero n).symm.trans_lt (second_strict n (start_mem n) budget (pin_pos n)),
      (second_spec n budget).1.2⟩
  have l := weighted_deriv_left (α := α) (β := β) n (interior hx) (interior hy)
  have r := weighted_deriv_right (α := α) (β := β) n u (interior hy)
  rw [stationary.left_zero_on hx hy,zero_div] at l
  rw [stationary.right_zero_on (pin_quarter n) hy,zero_div] at r
  have h := (peak_at (f := weighted n α β (firstMark n (pinScore n)))
    (weighted_concave_right n u.2 ha) r (interior hy) v).trans
    (peak_at (f := fun q => weighted n α β q (2*y))
      (weighted_concave_left n (interior hy).2 ha hb) l (interior hx) u)
  apply le_trans _ h
  rw [weighted,(second_spec n budget).2,(first_spec n budget).2]
  have k : pinScore n ≤ Priority.remaining n (pinScore n) := by
    rw [remaining_eq n budget]
    linarith only [(le_pinScore_iff n budget).mp le_rfl]
  unfold Priority.remaining at k
  linarith only [k]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
