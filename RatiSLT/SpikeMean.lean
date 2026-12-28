/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeEvidence

/-! # The mean cost at a true prior atom

Write (l,m) for the alternative prior exponents and (u,v) for those
after weighting by the decision cost. The arithmetic order is the
Laplace scale with exponents (u,v+u). This is uniform over experiments
with the stated first moment, second moment and upper likelihood bounds.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}

variable {l m u v B : ℝ}

theorem outside_cutoff (hc : 0 < c) (hp : 0 < p) (u v : ℝ) :
    ∃ d > (0 : ℝ), ∀ᶠ t in atTop, ∃ b : ℝ,
      Real.exp (-(p * b)) ≤ laplaceScale u (v + u) t ∧
      ∀ x > cutoff d t, b - t * (c * x) ≤ -(p * b) := by
  let r := |u| + 1
  have hr : 0 < r := by unfold r; positivity
  have hr' : u < r := (le_abs_self u).trans_lt (lt_add_one _)
  refine ⟨(1 + p) * (r / p) / c, by positivity, ?_⟩
  filter_upwards [small_power_le (v + u) hr', eventually_gt_atTop (0 : ℝ)] with t ht ht'
  let b := r / p * Real.log t
  refine ⟨b, ?_, fun x hx => ?_⟩
  · rw [show -(p * b) = Real.log t * -r by unfold b; field_simp,
      ← Real.rpow_def_of_pos ht']
    exact ht
  · have he : t * (c * cutoff ((1 + p) * (r / p) / c) t) = (1 + p) * b := by
      unfold b cutoff
      field_simp
    linarith only [he, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.le hc.le) ht'.le]

/-- The constants come before both the scale and the experiment. The
numerator measure can be any finite ν with bounded cost, in particular
a decision-weighted alternative prior. The learning coefficient of the
alternatives is positive. The true atom itself is separate. -/
theorem mean_bounds (h : HasLLCExponentsOn μ S K l m)
    (h' : HasLLCExponentsOn ν S K u v) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hc : 0 < c) (hC : 0 < C) (hp : 0 < p) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ t in atTop,
      ∀ {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
        (F : X → W → ℝ) (D : X → ℝ), Experiment Q S K t c C p M F D →
        (∀ᵐ ω ∂Q, cost μ ν S (F ω) ≤ B) →
      a * laplaceScale u (v + u) t ≤ (∫ ω, cost μ ν S (F ω) ∂Q) ∧
        (∫ ω, cost μ ν S (F ω) ∂Q) ≤ b * laplaceScale u (v + u) t := by
  obtain ⟨d, hd, hnear⟩ := second_at_cutoff (M := M) hl hp hC
  obtain ⟨e, he, hfar⟩ := outside_cutoff hc hp u v
  obtain ⟨a, ha, _, _, hlow⟩ := volume_bounds h' hd
  obtain ⟨_, _, b, hb, hupp⟩ := volume_bounds h' he
  refine ⟨a / 4, by positivity, b + (ν.real S + B * M), by positivity, ?_⟩
  filter_upwards [hlow, hupp, hnear, hfar, evidence_scale h hl hS hμ hK h₀ hc,
    eventually_gt_atTop (0 : ℝ)] with t hlo hhi hn hf hd' ht
  intro X _ Q _ F D hF hcost
  let A (r : ℝ) := S ∩ {w | K w ≤ cutoff r t}
  have hA (r : ℝ) : MeasurableSet (A r) := hS.inter (measurableSet_le hK measurable_const)
  constructor
  · let G := {ω | (∫ w in S, F ω w ∂μ) ≤ 1}
    have hg : MeasurableSet G := measurableSet_le (measurable_evidence hμ hF.joint) measurable_const
    have hprob := hF.high_evidence hS hμ hK h₀ ht.le hc hp hd'
    have hlocal (w : W) (hw : w ∈ A d) :
        4 * Real.exp (C * (t * K w)) * Q.real Gᶜ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hprob (by positivity)).trans (hn _ hw.2)
    refine le_trans ?_ (hF.lower hS hμ hν (hA d) inter_subset_left hg (fun _ hw => hw) hlocal)
    change _ ≤ sublevelVol ν S K (cutoff d t) / 4
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hlo.1 (by norm_num)
  · obtain ⟨b', hb', hcut⟩ := hf
    have hu := hF.upper_cost hS hμ hν (hA e) inter_subset_left hB hcost hp (d := b')
      (fun w hw hw' => hcut _ (lt_of_not_ge fun hle => hw' ⟨hw, hle⟩))
    refine hu.trans ?_
    rw [add_mul b]
    exact add_le_add hhi.2 (mul_le_mul_of_nonneg_left hb' (by positivity))

/-- In particular this controls the posterior probability that the
model was drawn from the alternative component. -/
theorem probability_bounds (h : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hc : 0 < c) (hC : 0 < C) (hp : 0 < p) (hM : 0 ≤ M) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ t in atTop,
      ∀ {X : Type*} [MeasurableSpace X] (Q : Measure X) [IsProbabilityMeasure Q]
        (F : X → W → ℝ) (D : X → ℝ), Experiment Q S K t c C p M F D →
      a * laplaceScale l (m + l) t ≤ (∫ ω, cost μ μ S (F ω) ∂Q) ∧
        (∫ ω, cost μ μ S (F ω) ∂Q) ≤ b * laplaceScale l (m + l) t := by
  obtain ⟨a, ha, b, hb, he⟩ := mean_bounds h h hl hS hμ hμ hK h₀ hc hC hp hM zero_le_one
  refine ⟨a, ha, b, hb, ?_⟩
  filter_upwards [he] with t ht
  intro X _ Q _ F D hF
  exact ht Q F D hF (ae_of_all _ fun ω => (cost_self_mem hS (hF.nonneg ω)).2)

end Rati.SLT.Spike
