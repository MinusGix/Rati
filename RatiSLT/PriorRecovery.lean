/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.NullEffect
import RatiSLT.EffectAverage

/-! # Recovering both model weights

The mean of the fractional change and the fractional change of
the means jointly identify the two scaled prior odds at the stratum
where the first limit lies strictly between zero and one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
variable {R S : ℕ → ℝ} {ρ : ℝ}

def averageEffect (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (r ρ : ℝ) := relativeMean P D Y (fun _ _ => r) n ρ

theorem average_uniform (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ≥ 0, ∀ ρ ≥ 0,
      |averageEffect P D Y n r ρ - gaussianEffect (time (D n) * ρ)| < ε := by
  have hu := Metric.tendstoUniformlyOn_iff.mp (sample_curve hx hd ht).uniform
  filter_upwards [hu _ (half_pos hε),
    (meanError_zero.comp (time_top (n := id) ht)).eventually (gt_mem_nhds (half_pos hε))]
    with n hn he r hr ρ hρ
  have he' : meanError (time (D n)) < ε / 2 := he
  have hi := (relative_L1 (hx n) (hd n) measurable_const (fun _ => hr)
    measurable_const fun _ => hρ).2.2
  have hh := hn _ (mul_nonneg (time_pos (D n)).le hρ)
  rw [dist_comm, Real.dist_eq] at hh
  exact (abs_sub_le _ (fractionAverage P (statistic D Y) n (time (D n) * ρ)) _).trans_lt
    ((add_lt_add (hi.trans_lt he') hh).trans_eq (add_halves ε))

theorem arithmetic_uniform (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {B ε : ℝ} (hb : 0 < B) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r ≥ 0, ∀ ρ ≥ 0, time (D n) * ρ ≤ B →
      |arithmeticEffect P D Y n r ρ -
        ModelEffect.fraction (time (D n) * ρ) (normalSelected (root (D n) * r))| < ε := by
  have h := selected_curve hx hd ht
  have hu := Metric.tendstoUniformlyOn_iff.mp h.uniform
  have ht' := time_top (n := id) ht
  have hv := (allowance_zero.comp ht').const_mul B
  rw [mul_zero] at hv
  filter_upwards [ht.eventually (eventually_ge_atTop 1), ht'.eventually (eventually_ge_atTop B),
    hu _ (div_pos hε hb), hv.eventually (gt_mem_nhds (half_pos hε))]
    with n hn hB hi hv' r hr ρ hρ hq
  let t := time (D n)
  let a := root (D n) * r
  have hp : 0 < t := time_pos _
  have ha : 0 ≤ a := mul_nonneg (root_pos _).le hr
  have hh := expected_bounds (hx n) (hd n) hn hr hρ
  have hs : ρ ≤ 1 := (mul_le_mul_iff_right₀ hp).mp (by simpa using hq.trans hB)
  have h₁ : |arithmeticEffect P D Y n r ρ -
      ModelEffect.fraction (t * ρ) (selected P D Y n a)| < ε / 2 := by
    unfold a
    rw [selected_eq P D Y n hr, ModelEffect.fraction_scale ρ hp, abs_sub_comm]
    refine lt_of_eq_of_lt (abs_of_nonneg (sub_nonneg.mpr hh.le)) ?_
    refine (hh.small hs).trans_lt (lt_of_le_of_lt ?_ hv')
    have hU : 0 ≤ 1 + 2 * allowance t :=
      add_nonneg zero_le_one (mul_nonneg zero_le_two hh.factor)
    change ρ * _ ≤ B * ((1 + 2 * allowance t) / t)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (div_nonneg hU hp.le))
    change ρ * _ ≤ t * ρ * _
    rw [mul_comm t, mul_assoc, mul_div_cancel₀ _ hp.ne']
  have h₂ := hi a ha
  rw [dist_comm, Real.dist_eq] at h₂
  refine (abs_sub_le _ (ModelEffect.fraction (t * ρ) (selected P D Y n a)) _).trans_lt
    ((add_lt_add h₁ ?_).trans_eq (add_halves ε))
  refine (ModelEffect.fraction_reciprocal (mul_nonneg hp.le hρ) (h.pos_at n ha) (h.pos ha)).trans_lt
    ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq zero_le_two)
      (abs_nonneg _)).trans_lt ?_)
  exact (mul_lt_mul_of_pos_left h₂ (half_pos hb)).trans_eq (by field_simp)

theorem prior_recovery (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hc : 0 < c) :
    let I := fun n => averageEffect P D Y n (R n) (S n)
    let J := fun n => arithmeticEffect P D Y n (R n) (S n)
    let W := fun n => root (D n) * R n
    let Q := fun n => time (D n) * S n
    (∀ a ≥ 0, (Tendsto I atTop (𝓝 (gaussianEffect c)) ∧
      Tendsto J atTop (𝓝 (c / (2 * normalSelected a + c)))) ↔
      (Tendsto Q atTop (𝓝 c) ∧ Tendsto W atTop (𝓝 a))) ∧
    ((Tendsto I atTop (𝓝 (gaussianEffect c)) ∧ Tendsto J atTop (𝓝 0)) ↔
      (Tendsto Q atTop (𝓝 c) ∧ Tendsto W atTop atTop)) := by
  intro I J W Q
  have hI := (relativeMean_calibration hx hd ht (R := fun n _ => R n)
    (fun _ => measurable_const) (hr.mono fun _ hn _ => hn) hs).1 c hc.le
  change Tendsto I atTop (𝓝 (gaussianEffect c)) ↔ Tendsto Q atTop (𝓝 c) at hI
  have hJ := arithmetic_calibration hx hd ht hr hs hc
  constructor
  · intro a ha
    exact ⟨fun h => ⟨hI.mp h.1, ((hJ (hI.mp h.1)).1 a ha).mp h.2⟩,
      fun h => ⟨hI.mpr h.1, ((hJ h.1).1 a ha).mpr h.2⟩⟩
  exact ⟨fun h => ⟨hI.mp h.1, (hJ (hI.mp h.1)).2.mp h.2⟩,
    fun h => ⟨hI.mpr h.1, (hJ h.1).2.mpr h.2⟩⟩


theorem normalSelected_bound {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) :
    ModelEffect.fraction q (normalSelected a) ≤ q / (4 + q) := by
  have hl : 2 ≤ normalSelected a := normalSelected_zero.symm.trans_le
    (normalSelected_strict.monotoneOn self_mem_Ici ha ha)
  exact div_le_div_of_nonneg_left hq (by positivity) (by linarith only [hl])

/-- A positive separation holds simultaneously over all deterministic
null weights when the scaled latent odds stay in a compact subinterval
of the positive half-line. -/
theorem separation (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {b B : ℝ} (hb : 0 < b) (hB : b ≤ B) :
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ r ≥ 0, ∀ ρ ≥ 0, time (D n) * ρ ∈ Icc b B →
      arithmeticEffect P D Y n r ρ + δ < averageEffect P D Y n r ρ := by
  let f := fun q => gaussianEffect q - q / (4 + q)
  have hc : ContinuousOn f (Icc b B) := by
    have hi : Icc b B ⊆ Ici (0 : ℝ) := fun _ h => hb.le.trans h.1
    refine (gaussianEffect_continuous.mono hi).sub
      (continuousOn_id.div (continuousOn_const.add continuousOn_id) fun q hq => ?_)
    exact (show 0 < 4 + q from add_pos (by norm_num) (hb.trans_le hq.1)).ne'
  obtain ⟨x, hx', hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hB) hc
  have hp : 0 < f x := sub_pos.mpr (gaussianEffect_lower (hb.trans_le hx'.1))
  have he := div_pos hp (show (0 : ℝ) < 3 by norm_num)
  refine ⟨_, he, ?_⟩
  filter_upwards [average_uniform hx hd ht he, arithmetic_uniform hx hd ht (hb.trans_le hB) he]
    with n hi hj r hr ρ hρ hq
  have hu := normalSelected_bound (mul_nonneg (root_pos (D n)).le hr) (hb.le.trans hq.1)
  have h₁ := (abs_lt.mp (hi r hr ρ hρ)).1
  have h₂ := (abs_lt.mp (hj r hr ρ hρ hq.2)).2
  have hf : f x ≤ f (time (D n) * ρ) := hmin hq
  unfold f at h₁ h₂ hf ⊢
  linarith only [h₁, h₂, hf, hu]

theorem normalSelected_range (y : ℝ) (hy : 2 ≤ y) : ∃ a ≥ 0, normalSelected a = y := by
  obtain ⟨b, hb, hu⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (normalSelected_top.eventually (eventually_ge_atTop y))).exists
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hb
    (normalSelected_continuous.mono Icc_subset_Ici_self)
    (show y ∈ Icc (normalSelected 0) (normalSelected b) from
      ⟨normalSelected_zero.trans_le hy, hu⟩)
  exact ⟨a, ha.1, he⟩

end Rati.SLT.DiscountProbe.Local
