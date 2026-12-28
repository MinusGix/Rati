/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GainComparison

/-! # Score cutoffs independent of the latent odds

A reference null weight V gives the same limiting guarantees when its
log size is asymptotically equivalent to the actual adjusted log size.
Both the score cutoff and the unit of price can use this reference.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {b k : ℝ} {U : ℕ → Ω → ℝ}

def referenceCut (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (V : ℕ → ℝ) (b : ℝ) (n : ℕ) :=
  belowScore (scorePosition D Y (atomSize D V) n) (b ^ 2)

theorem width_ratio (h : DominantAtom D R) (hv : DominantAtom D V)
    (hl : Tendsto (fun n => Real.log (atomSize D R n) / Real.log (atomSize D V n))
      atTop (𝓝 1)) :
    Tendsto (fun n => cutoffWidth D R n / cutoffWidth D V n) atTop (𝓝 1) := by
  have hh := hl.sqrt
  rw [Real.sqrt_one] at hh
  refine hh.congr' ?_
  filter_upwards [h.grows.eventually (eventually_gt_atTop 1),
    hv.grows.eventually (eventually_gt_atTop 1)] with n hn hi
  have ha := Real.log_pos hn
  have hb := Real.log_pos hi
  have ht := time_pos (D n)
  simp only [cutoffWidth, rewardRadius, atomPrecision]
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

theorem priceUnit_ratio (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hv : DominantAtom D V)
    (hl : Tendsto (fun n => Real.log (atomSize D R n) / Real.log (atomSize D V n))
      atTop (𝓝 1)) (hp : 0 < p) :
    Tendsto (fun n => priceUnit D R p n / priceUnit D V p n) atTop (𝓝 1) := by
  have hh := (width_ratio h hv hl).rpow_const (p := p / 2) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hh
  refine hh.congr' ?_
  have hs : ∀ᶠ _ : ℕ in atTop, (0 : ℝ) ≤ 1 := Eventually.of_forall fun _ => zero_le_one
  filter_upwards [cutoff_valid ht h (S := fun _ => 1) hs, cutoff_valid ht hv (S := fun _ => 1) hs]
    with n hn hi
  rw [Real.div_rpow hn.1.1.le hi.1.1.le, priceUnit, priceUnit, rootOdds_eq hn.1.1 hp,
    rootOdds_eq hi.1.1 hp, mul_div_mul_left _ _ (by positivity)]

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs
variable (hv : DominantAtom D V)
    (hl : Tendsto (fun n => Real.log (atomSize D (adjustedAtom D R S) n) /
      Real.log (atomSize D V n)) atTop (𝓝 1))
include hv hl

theorem moving_reference_gain {A : ℕ → ℝ} (ha : Tendsto A atTop (𝓝 b))
    (hp : 0 < p) (hb : b ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => weightedMean P (referenceCut D Y V (A n) n) (signalReport D Y R S 0 n))
      atTop (𝓝 b) ∧
    Tendsto (fun n => decisionGap P D Y R S p n (referenceCut D Y V (A n) n) /
      gainScale D R S p n - gainCurve p (gainWeight D R S p n) b) atTop (𝓝 0) := by
  let W := adjustedAtom D R S
  let X := fun n => A n ^ 2 / (Real.log (atomSize D W n) / Real.log (atomSize D V n))
  have hX : Tendsto X atTop (𝓝 (b ^ 2)) := by
    have hh := (ha.pow 2).div hl one_ne_zero
    rw [div_one] at hh
    exact hh
  have he : ∀ᶠ n in atTop, eventScore D Y V n (A n ^ 2) = eventScore D Y W n (X n) := by
    filter_upwards [hv.grows.eventually (eventually_gt_atTop 1),
      h.grows.eventually (eventually_gt_atTop 1)] with n hn hi
    have h₁ := Real.log_pos hn
    have h₂ : 0 < Real.log (atomSize D W n) := Real.log_pos hi
    ext ω
    simp only [eventScore, scorePosition, Set.mem_ofPred_eq, X]
    rw [le_div_iff₀ (div_pos h₂ h₁)]
    field_simp
  let B := fun n => Real.sqrt (X n)
  have ht' : Tendsto B atTop (𝓝 b) := by
    simpa only [Real.sqrt_sq hb.1.le] using hX.sqrt
  have hm := ht'.eventually (Icc_mem_nhds hb.1 hb.2)
  have hc : ∀ᶠ n in atTop, referenceCut D Y V (A n) n = gainCut D Y R S n (B n) := by
    filter_upwards [he, hX.eventually (lt_mem_nhds (sq_pos_of_pos hb.1))] with n hi hn
    rw [referenceCut, gainCut, show B n ^ 2 = X n from Real.sq_sqrt hn.le]
    exact congrArg (fun G : Set Ω => G.indicator (fun _ => (1 : ℝ))) hi
  have hg := reward_tradeoff hx hd ht h hs hp
  obtain ⟨h₁, h₂⟩ := hg.threshold (B := B) hm
  constructor
  · have hh := h₁.add ht'
    simp only [zero_add, sub_add_cancel] at hh
    exact hh.congr' (hc.mono fun _ hi => by rw [← hi])
  have hh : Tendsto (fun n => gainCurve p (gainWeight D R S p n) (B n) -
      gainCurve p (gainWeight D R S p n) b) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hu⟩ := hg.family.uniform hε
    filter_upwards [hg.parameter, hm, Metric.tendsto_nhds.mp ht' _ hδ] with n hz hi hn
    rw [Real.dist_eq, sub_zero]
    rw [Real.dist_eq] at hn
    exact hu _ hz _ hz _ hi _ (Ioo_subset_Icc_self hb) (by simpa using hδ) hn
  have ht'' := h₂.add hh
  simp only [zero_add, sub_add_sub_cancel] at ht''
  exact ht''.congr' (hc.mono fun _ hi => by rw [← hi]; rfl)

theorem reference_gain (hp : 0 < p) (hb : b ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => weightedMean P (referenceCut D Y V b n) (signalReport D Y R S 0 n))
      atTop (𝓝 b) ∧
    Tendsto (fun n => decisionGap P D Y R S p n (referenceCut D Y V b n) /
      gainScale D R S p n - gainCurve p (gainWeight D R S p n) b) atTop (𝓝 0) :=
  moving_reference_gain hx hd ht h hs hv hl tendsto_const_nhds hp hb

theorem moving_reference_comparison {A : ℕ → ℝ} (ha : Tendsto A atTop (𝓝 b))
    (hp : 0 < p) (hb : b ∈ Ioo (0 : ℝ) 1) :
    PriceComparison atTop (priceUnit D V p)
      (fun n => decisionGap P D Y R S p n (referenceCut D Y V (A n) n))
      (gainScale D R S p) (gainWeight D R S p) (fun m => gainCurve p m b) := by
  have hh := (priceUnit_ratio ht h hv hl hp).inv₀ one_ne_zero
  exact (rule_comparison hx hd ht h hs hp hb (U := fun n => referenceCut D Y V (A n) n)
    (moving_reference_gain hx hd ht h hs hv hl ha hp hb).2).change_unit
      (by simpa only [Pi.inv_apply, inv_one, inv_div] using hh)

theorem reference_comparison (hp : 0 < p) (hb : b ∈ Ioo (0 : ℝ) 1) :
    PriceComparison atTop (priceUnit D V p)
      (fun n => decisionGap P D Y R S p n (referenceCut D Y V b n))
      (gainScale D R S p) (gainWeight D R S p) (fun m => gainCurve p m b) :=
  moving_reference_comparison hx hd ht h hs hv hl tendsto_const_nhds hp hb

theorem reference_tv (hp : 0 < p) :
    PriceComparison atTop (priceUnit D V p) (rewardDistance P D Y R S p)
      (gainScale D R S p) (gainWeight D R S p) (fun m => bestGain (gainCurve p m)) := by
  have hh := (priceUnit_ratio ht h hv hl hp).inv₀ one_ne_zero
  exact (tv_comparison hx hd ht h hs hp).change_unit (by
    simpa only [Pi.inv_apply, inv_one, inv_div] using hh)

omit hx hd in
theorem reference_limit_iff (hp : 0 < p) (hk : 0 ≤ k) :
    Tendsto (gainWeight D R S p) atTop (𝓝 (priceWeight k)) ↔
      Tendsto (fun n => S n / priceUnit D V p n) atTop (𝓝 k) := by
  have hh := priceUnit_ratio ht h hv hl hp
  refine (rootOdds_limit_iff ht h hs hp hk).trans ⟨fun he => ?_, fun he => ?_⟩
  · have ha := he.mul hh
    rw [mul_one] at ha
    refine ha.congr' ?_
    filter_upwards [priceUnit_pos ht h hp] with n hn
    change S n / priceUnit D (adjustedAtom D R S) p n * (_ / _) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ hn.ne']
  have ha := he.div hh one_ne_zero
  rw [div_one] at ha
  refine ha.congr' ?_
  filter_upwards [priceUnit_pos ht hv hp] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

end Rati.SLT.DiscountProbe.Local
