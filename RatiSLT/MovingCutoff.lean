/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingExterior
import RatiSLT.SpikeEvents

/-! # The averaged posterior cutoff with moving atom size

The discrepancy threshold is log U / T, where U is the ratio between atom
mass and the ordinary alternative concentration volume. All comparable
power costs see this same boundary, and numerators may be restricted to
arbitrary moving events.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K g : W → ℝ} {F : ℕ → Ω → W → ℝ}
  {T R U J : ℕ → ℝ} {l m u v a b c B r d : ℝ}

/-- Indicator of the loss ball of radius 1/j. -/
def windowIndicator (K : W → ℝ) (j : ℝ) :=
  {w | K w ≤ 1 / j}.indicator (fun _ => (1 : ℝ))

theorem cutoff_window {j : ℝ} (hj : 1 < j) (a : ℝ) :
    cutoff (a / Real.log j) j = a / j := by
  rw [cutoff, div_mul_cancel₀ _ (Real.log_pos hj).ne']

omit [MeasurableSpace W] in
theorem keep_window {j : ℝ} (hj : 1 < j) (K : W → ℝ) :
    keep K (1 / Real.log j) j = windowIndicator K j := by
  rw [keep, cutoff_window hj]
  rfl

namespace Window

variable (hw : Window l m T R U J)
include hw

theorem cutoff_l1 (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (hv : HasLLCOn (weightedPrior μ g) S K (l + r) m c) :
    Tendsto (fun n => (∫ w in S, |density P (relative μ (R n)) S (F n) w -
      windowIndicator K (J n) w| ∂weightedPrior μ g) / laplaceScale (l + r) m (J n))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [hw.basic] with n hn
    exact hx.trans_le (div_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (laplaceScale_pos hn.2.1).le)
  intro ε hε
  obtain ⟨a, ha, b, hbl, hs⟩ := narrow_band zero_lt_one c (l + r) hε
  obtain ⟨E, hE, he⟩ := hw.inner h hm hl hS hμ hK h₀ ha
  obtain ⟨L, hL, he'⟩ := hw.outer h htest hm hl hS hμ hK h₀ hg hν hB hb hr hbl
  obtain ⟨_, _, _, _, _, _, _, _, hex⟩ := h.basic
  have hx := (((window_volume hv (zero_lt_one.trans hbl)).comp hw.narrows).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hE).mul
      ((window_volume hv ha.1).comp hw.narrows))).add hL
  rw [sub_zero, one_mul, add_zero] at hx
  filter_upwards [hx.eventually (gt_mem_nhds hs), hw.basic, he, he', hex] with
    n hn htn he₁ he₂ hfn
  obtain ⟨D, hf⟩ := hfn
  have hj := htn.2.1
  have hp : 0 < laplaceScale (l + r) m (J n) := laplaceScale_pos hj
  have hρ := relative_finite (R n) hμ
  have hlow := error_bound hS hν hK (hf.integrable_density hS hρ hν)
    (fun _ hmem => hf.density_mem hS hρ hmem) hj
    (div_le_div_of_nonneg_right ha.2.le (Real.log_pos hj).le)
    (div_le_div_of_nonneg_right hbl.le (Real.log_pos hj).le)
    (E := E n) (by rw [cutoff_window hj]; exact he₁)
  rw [keep_window hj, cutoff_window hj, cutoff_window hj] at hlow
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (hlow.trans (add_le_add_right he₂ _)) hp.le) ?_
  rw [add_div, sub_div, mul_div_cancel_right₀ _ hp.ne', mul_div_assoc]
  exact hn

theorem events (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (hv : HasLLCOn (weightedPrior μ g) S K (l + r) m c) :
    let ν := weightedPrior μ g
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ A : Set W,
      |R n * (∫ ω, movingCost μ (ν.restrict A) S (R n) (F n ω) ∂P) -
        sublevelVol (ν.restrict A) S K (1 / J n)| ≤ E n * laplaceScale (l + r) m (J n) := by
  intro ν
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := h.basic
  refine ⟨_, hw.cutoff_l1 h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv, ?_⟩
  filter_upwards [he, hw.basic] with n hn ht
  obtain ⟨D, hf⟩ := hn
  intro A
  have hj := ht.2.1
  rw [div_mul_cancel₀ _ (laplaceScale_pos hj).ne']
  let a := T n / (J n * Real.log (T n))
  have hp := zero_lt_one.trans ht.2.2.1
  have hq := Real.log_pos ht.2.2.1
  have heq : cutoff a (T n) = 1 / J n := by unfold a cutoff; field_simp
  have hk : keep K a (T n) = windowIndicator K (J n) := by rw [keep, heq]; rfl
  have hh := hf.event hS (relative_finite (R n) hμ) hν hK A a
  simp_rw [fun ω => cost_relative μ ((weightedPrior μ g).restrict A) S (F n ω) ht.2.2.2,
    integral_const_mul, heq, hk] at hh
  exact hh

theorem event_limit (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (hv : HasLLCOn (weightedPrior μ g) S K (l + r) m c)
    {A : ℕ → Set W} {z : ℝ}
    (ha : Tendsto (fun n => sublevelVol ((weightedPrior μ g).restrict (A n)) S K (1 / J n) /
      laplaceScale (l + r) m (J n)) atTop (𝓝 z)) :
    Tendsto (fun n => R n * (∫ ω, movingCost μ ((weightedPrior μ g).restrict (A n))
      S (R n) (F n ω) ∂P) / laplaceScale (l + r) m (J n)) atTop (𝓝 z) := by
  obtain ⟨E, hE, he⟩ := hw.events h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv
  have hlo := ha.sub hE
  have hhi := ha.add hE
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  all_goals
    filter_upwards [he, hw.basic] with n hn ht
    have hstep := hn (A n)
    have hj := ht.2.1
    rw [← div_le_iff₀ (laplaceScale_pos hj), ← abs_of_pos (laplaceScale_pos hj),
      ← abs_div, sub_div] at hstep
    obtain ⟨hl', hu'⟩ := abs_le.mp hstep
    linarith only [hl', hu']

theorem leading (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (hv : HasLLCOn (weightedPrior μ g) S K (l + r) m c) :
    Tendsto (fun n => R n * (∫ ω, movingCost μ (weightedPrior μ g) S (R n) (F n ω) ∂P) /
      laplaceScale (l + r) m (J n)) atTop (𝓝 c) := by
  simpa only [Measure.restrict_univ] using
    hw.event_limit h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv
    (A := fun _ => univ) (z := c) (by
      simp only [Measure.restrict_univ]
      simpa only [Real.one_rpow, mul_one, Function.comp_def] using
        (window_volume hv zero_lt_one).comp hw.narrows)

theorem shape (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (hv : HasLLCOn (weightedPrior μ g) S K (l + r) m c) (hc : 0 < c)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    let ν := weightedPrior μ g
    Tendsto (fun n => (∫ ω, movingCost μ (ν.restrict {w | K w ≤ x / J n})
      S (R n) (F n ω) ∂P) / (∫ ω, movingCost μ ν S (R n) (F n ω) ∂P))
      atTop (𝓝 (x ^ (l + r))) := by
  intro ν
  let A (n : ℕ) := {w | K w ≤ x / J n}
  have hv' : Tendsto (fun n => sublevelVol (ν.restrict (A n)) S K
      (1 / J n) / laplaceScale (l + r) m (J n)) atTop (𝓝 (c * x ^ (l + r))) := by
    refine ((window_volume hv hx.1).comp hw.narrows).congr' ?_
    filter_upwards [hw.basic] with n hn
    have hle : A n ⊆ {w | K w ≤ 1 / J n} := fun w h' => le_trans h'
      (div_le_div_of_nonneg_right hx.2 (zero_le_one.trans hn.2.1.le))
    simp only [Function.comp_apply, sublevelVol, Measure.restrict_apply
      (hS.inter (measurableSet_le hK measurable_const)), inter_assoc, inter_eq_right.mpr hle]
    rfl
  have hm' := hw.leading h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv
  have he := (hw.event_limit h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv hv').div hm' hc.ne'
  rw [mul_div_cancel_left₀ _ hc.ne'] at he
  refine he.congr' ?_
  filter_upwards [hw.basic] with n ht
  exact (div_div_div_cancel_right₀ (laplaceScale_pos ht.2.1).ne' _ _).trans
    (mul_div_mul_left _ _ ht.2.2.2.ne')

end Window
end Rati.SLT.Spike
