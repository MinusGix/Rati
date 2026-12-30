/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EntropySensitivity

/-! # A vanishing radius with an arbitrary gap between the two directions

Use twice the center mass as the budget. In one direction
all mass at the pure population can be removed. In the other
the effective lower displacement remains that of the center.
The two minimax ratios can therefore differ by any factor.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
open BinaryEntropy
open scoped ENNReal
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}
variable {X E : ℕ → ℝ} {x l : ℝ} {A : ℕ → Set ℝ} {F : ℕ → Set unitInterval}

def doubleMass (P : ℕ → unitInterval) (n : ℕ) := 2 * (P n).val

theorem WindowOdds.double_ratio (hp : WindowOdds S P x) (hs : Pooled S 1) :
    Tendsto (fun n => doubleMass P n / (P n).val / rootLog S n) atTop (𝓝 0) := by
  refine ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (rootLog_top hs)).congr' ?_
  filter_upwards [hp.interior] with n hn
  rw [doubleMass, mul_div_cancel_right₀ _ hn.1.ne']

theorem AtOffset.directional (h : AtOffset S C u) (hp : WindowOdds S P x) (hx : x < 0) :
    let E := doubleMass P
    Tendsto E atTop (𝓝 0) ∧
    SharpFactor S C (forwardRule S C P E) (forwardBall P E) (windowPenalty (u + x)) ∧
    SharpFactor S C (reverseRule S C P E) (reverseBall P E) 1 := by
  have ht := rootLog_top h.pooled
  have hm := hp.mass_log h.pooled hx
  have hr : LogRate (rootLog S) (doubleMass P) x := hm.mul_fixed ht zero_lt_two
  refine ⟨hr.vanishes ht hx, h.forward_paid hp hx hr ?_, ?_⟩
  · exact (small_mass ht hm hx).mono fun _ hn => (zero_cost hn.1 hn.2).2
  have he := hp.double_ratio h.pooled
  have hh := h.reverse_finite hp hx hr he
  rwa [sub_zero, div_self (windowPenalty_pos _).ne'] at hh

theorem directional_example (hi : BoundedInfo S) (hs : Pooled S 1) (hd : 0 < d) :
    let P := windowAtom S (-1)
    let C := offsetPrice S (1 + d)
    let E := doubleMass P
    Tendsto E atTop (𝓝 0) ∧
    SharpFactor S C (forwardRule S C P E) (forwardBall P E) (1 + d ^ 2) ∧
    SharpFactor S C (reverseRule S C P E) (reverseBall P E) 1 := by
  have h : AtOffset S (offsetPrice S (1 + d)) (1 + d) := ⟨hi, hs, offsetPrice_limit hs _⟩
  have ht := h.directional (windowAtom_odds hs (-1)) (by norm_num)
  rw [show 1 + d + -1 = d by ring, windowPenalty, max_eq_left hd.le] at ht
  exact ht

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
