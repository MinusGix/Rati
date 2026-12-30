/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConceptTransfer
import Rati.LogicalInduction.SharedFeatures

/-!
# Learning an orientation from a single observation

A transcript of differences determines two conditional forecasts, one for
each starting bit. The readout interpolates them using one shared parameter.
One inequality on the empty expression trains that parameter. We compute
the error before and after the update and show a sharp minimax bound.
-/

namespace Rati.Bridge.ConceptTraining

open Rati.LogicalInduction Rati.LogicalInduction.MovingClaims
open Rati.LogicalInduction.SharedFeatures Rati.LogicalInduction.OnlineCoherentCoTraining
open Rati.Condensation.ConceptTransfer

variable {Φ : Type*}

/-- Interpolate two tables, which can themselves be functions of the evidence. -/
def blend (p q : Φ → ℚ) : Readout Φ 0 where
  bias := p
  feature x _ := q x - p x

def neutral : Params 0 := fun _ => 1/2

/-- The only supervised example is the anchor. Use price ≤ 0 or price ≥ 1. -/
def anchor (a : Φ) (b : Bit) : Unit → Test Φ :=
  fun _ => if b = 0 then ⟨[(a, 1)], 0, 1, zero_le_one⟩
    else ⟨[(a, -1)], -1, 1, zero_le_one⟩

variable (p q : Φ → ℚ)

theorem interpolate (u : Params 0) (x : Φ) :
    (blend p q).predict u x = p x + (q x - p x) * u 0 := by
  simp [Readout.predict, blend]

theorem blend_bounded (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1) :
    (blend p q).Bounded := by
  intro u hu x
  rw [interpolate, show p x + (q x - p x) * u 0 = p x * (1 - u 0) + q x * u 0 by ring]
  have lo := sub_nonneg.mpr (hu 0).2
  exact ⟨add_nonneg (mul_nonneg (hp x).1 lo) (mul_nonneg (hq x).1 (hu 0).1),
    by linarith [mul_le_mul_of_nonneg_right (hp x).2 lo,
      mul_le_mul_of_nonneg_right (hq x).2 (hu 0).1]⟩

variable (a : Φ) (b : Bit)

theorem anchor_safe (hp : p a = 0) (hq : q a = 1) :
    (blend p q).Safe (anchor a b) := by
  intro i
  rcases binary b with rfl | rfl <;>
    norm_num [Readout.energy, Readout.axis, blend, anchor, hp, hq, Fin.sum_univ_one]

/-- With normalized endpoints the projected gradient step recovers the
observed bit from any starting price in the unit interval. -/
theorem step_anchor (hp : p a = 0) (hq : q a = 1) (u : Params 0) (hu : InBox u) :
    (blend p q).step (anchor a b) u = fun _ => bit b := by
  funext j
  have he : (blend p q).predict u a = u 0 := by simp [interpolate, hp, hq]
  have hj : j = 0 := by omega
  rw [hj]
  rcases binary b with rfl | rfl <;>
    norm_num [Readout.step, projBox, clamp01, Readout.direction, Readout.gradient,
      anchor, Test.excess, Test.quote, he, Readout.axis, bit, (hu 0).1, Fintype.sum_unique]
  all_goals norm_num [blend, hp, hq, (hu 0).1]
  rw [max_eq_right (show 0 ≤ -u 0 + 1 by linarith [(hu 0).2])]
  norm_num

theorem before (x : Φ) :
    (blend p q).prices neutral (fun _ => anchor a b) 0 x = (p x + q x) / 2 := by
  rw [Readout.prices, Readout.state, interpolate]
  norm_num [neutral, projBox, clamp01]
  ring

theorem after (hp : p a = 0) (hq : q a = 1) (n : ℕ) (x : Φ) :
    (blend p q).prices neutral (fun _ => anchor a b) (n + 1) x =
      if b = 0 then p x else q x := by
  rw [Readout.prices, Readout.state,
    step_anchor p q a b hp hq _
      ((blend p q).state_mem neutral (fun _ => anchor a b) n), interpolate]
  split <;> simp_all [bit]

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module Bit V] [Fintype V]
variable (S : Submodule Bit V) (θ : Rule V)

def model : Readout V 0 :=
  blend (forecast S θ 0) (forecast S θ 1)

/-- The readout is determined by the differences alone. The supplied rule
can be replaced by any other rule agreeing on the training transcript. -/
theorem model_factors (rows : Set V) :
    Function.FactorsThrough (model (Submodule.span Bit rows)) (report rows) := by
  intro ψ χ h
  have he (c : Bit) :
      forecast (Submodule.span Bit rows) ψ c = forecast (Submodule.span Bit rows) χ c :=
    funext fun x => forecast_factors rows c x h
  simp only [model, he]

theorem forecast_unit (c : Bit) (x : V) :
    0 ≤ forecast S θ c x ∧ forecast S θ c x ≤ 1 := by
  by_cases hx : x ∈ S
  · rw [forecast_known hx]
    unfold bit
    split <;> norm_num
  · rw [forecast_unresolved hx]
    norm_num

theorem model_bounded : (model S θ).Bounded :=
  blend_bounded _ _ (forecast_unit S θ 0) (forecast_unit S θ 1)

theorem at_zero (c : Bit) : forecast S θ c 0 = bit c := by
  rw [forecast_known S.zero_mem, map_zero, add_zero]

theorem model_safe : (model S θ).Safe (anchor 0 b) :=
  anchor_safe _ _ _ _ (at_zero S θ 0) (by simp [at_zero, bit])

/-- Only the first presentation of the anchor changes the forecast. -/
def trained (b : Bit) : Market V ℚ := (model S θ).prices neutral (fun _ => anchor 0 b)

theorem price_before (x : V) : trained S θ b 0 x = 1/2 :=
  (before _ _ 0 b x).trans (hidden_start S θ x)

theorem price_after (n : ℕ) : trained S θ b (n + 1) = forecast S θ b := by
  funext x
  unfold trained model
  rw [after _ _ 0 b (at_zero S θ 0) (by simp [at_zero, bit])]
  rcases binary b with rfl | rfl <;> simp

theorem brier_before : brier (trained S θ b 0) θ b = 1/4 := by
  unfold trained model
  rw [funext (before (forecast S θ 0) (forecast S θ 1) 0 b)]
  exact hidden_brier S θ b

theorem brier_after (n : ℕ) : brier (trained S θ b (n + 1)) θ b =
    (1 - (2 : ℚ)^Module.finrank Bit S / 2^Module.finrank Bit V) / 4 := by
  rw [price_after, brier_by_rank]

/-- The benefit of labeling just the zero vector doubles with each new
independent difference. The average here weights all vectors equally. -/
theorem value_of_anchor :
    brier (trained S θ b 0) θ b - brier (trained S θ b 1) θ b =
      (2 : ℚ)^Module.finrank Bit S / (4 * 2^Module.finrank Bit V) := by
  rw [brier_before, brier_after]
  ring

/-- For this transcript every competing forecast suffers at least the trained
loss plus its squared disagreement on some consistent rule. -/
theorem trained_minimax (rows : Set V) (p' : V → ℚ) :
    let P := trained (Submodule.span Bit rows) θ b 1
    ∃ ψ, report rows ψ = report rows θ ∧
      brier P θ b + (∑ x, (p' x - P x)^2) / Fintype.card V ≤ brier p' ψ b := by
  dsimp only
  rw [price_after, brier_by_rank]
  exact minimax_gap rows θ b p'

end

end Rati.Bridge.ConceptTraining
