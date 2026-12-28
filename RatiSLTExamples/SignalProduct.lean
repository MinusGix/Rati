/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalMass

/-!
# Local volume of the two-factor signal

The induced prior is regular at interior nonzero signals and vanishes
linearly at either endpoint. The estimates use only interval lengths.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory ProbeRates Set SectionVolume Filter
open scoped ENNReal

abbrev productSignal (w : W) := w 0 * w 1

abbrev cube := (volume : Measure W).restrict box

private def productZone (t r : ℝ) := signalBall (fun w : ℝ × ℝ => w.1*w.2) t r

private theorem productZone_measurable (t r : ℝ) : MeasurableSet (productZone t r) :=
  measurableSet_le (by fun_prop) measurable_const

private theorem productZone_volume (t r : ℝ) :
    cube.real (signalBall productSignal t r) = (flat.prod flat).real (productZone t r) := by
  have hm : MeasurableSet (signalBall productSignal t r) :=
    measurableSet_le (by unfold productSignal; fun_prop) measurable_const
  have hbox : MeasurableEquiv.finTwoArrow ⁻¹' (interval ×ˢ interval) = box := by
    ext w
    simp only [box, mem_univ_pi, Fin.forall_fin_two, mem_preimage, mem_prod]
    rfl
  rw [measureReal_def, measureReal_def, cube, Measure.restrict_apply hm,
    flat, Measure.prod_restrict, Measure.restrict_apply (productZone_measurable t r)]
  change _ = (volume (productZone t r ∩ (interval ×ˢ interval))).toReal
  rw [← (volume_preserving_finTwoArrow ℝ).measure_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding, preimage_inter, hbox]
  rfl

variable {x t r : ℝ}

theorem product_lower (ht : |t| ≤ 1) (hr : r ∈ Ioc (0 : ℝ) 1) :
    r * (1 - |t|) ≤ cube.real (signalBall productSignal t r) := by
  rw [productZone_volume]
  have hh : Icc |t| 1 ⊆ interval := Icc_subset_Icc (by linarith [abs_nonneg t]) le_rfl
  rw [← max_eq_left (sub_nonneg.mpr ht), ← flat_Icc hh]
  refine SectionVolume.lower (productZone_measurable t r) measurableSet_Icc hr.1.le ?_
  intro y hy
  have hy' := (abs_nonneg t).trans hy.1
  have he : |t/y| ≤ 1 := by
    rcases hy'.eq_or_lt with he | he
    · simp [← he]
    rw [abs_div, abs_of_pos he,div_le_iff₀ he,one_mul]
    exact hy.1
  refine (flat_ball_lower he hr).trans (measureReal_mono ?_)
  intro u hu
  change |u - t/y| ≤ r at hu
  change |u*y - t| ≤ r
  rcases hy'.eq_or_lt with he | he
  · rw [← he,mul_zero,zero_sub,abs_neg]
    exact hy.1.trans (he.symm.le.trans hr.1.le)
  rw [show u*y - t = (u-t/y)*y by rw [sub_mul,div_mul_cancel₀ _ he.ne'],abs_mul,
    abs_of_pos he]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy.2).trans hu

private def edges (d : ℝ) := Icc d 1 ∪ Icc (-1) (-d)

private theorem edge_length {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    flat.real (edges d) ≤ 2 * (1-d) := by
  obtain ⟨hl,hu⟩ := hd
  refine (measureReal_union_le _ _).trans ?_
  rw [flat_Icc (Icc_subset_Icc (by linarith) le_rfl),
    flat_Icc (Icc_subset_Icc le_rfl (by linarith)),
    max_eq_left (by linarith),max_eq_left (by linarith)]
  linarith

private theorem product_section {y : ℝ} (hx : x ≠ 0) (hr : 0 < r)
    (hs : |t - x| + r ≤ |x| / 2) (hy : |y| ≤ 1) :
    let S := fiber (productZone t r) y
    flat.real S ≤ 4*r/|x| ∧ (y ∉ edges (|x| - (|t - x|+r)) → flat.real S = 0) := by
  let S := fiber (productZone t r) y
  have he : flat.real S = flat.real (S ∩ interval) := by
    apply measureReal_congr
    filter_upwards [flat_mem] with u hu
    exact ⟨fun hu' => ⟨hu',abs_le.mp hu⟩, fun hu' => hu'.1⟩
  change flat.real S ≤ _ ∧ (_ → flat.real S = 0)
  rw [he]
  by_cases h0 : S ∩ interval = ∅
  · rw [h0,measureReal_empty]
    exact ⟨by positivity, fun _ => rfl⟩
  obtain ⟨u,hu,hu'⟩ := nonempty_iff_ne_empty.mpr h0
  have ha : |x| - (|t - x|+r) ≤ |y| := by
    change |u*y - t| ≤ r at hu
    have he := abs_sub_abs_le_abs_sub x (u*y)
    rw [abs_mul,abs_sub_comm] at he
    have hm := mul_le_of_le_one_left (abs_nonneg y) (abs_le.mpr hu')
    linarith only [he, hm, hu, abs_sub_le (u*y) t x]
  have hp := abs_pos.mpr hx
  have hy' : 0 < |y| := by linarith only [hp,hs,ha]
  constructor
  · have hsub : S ∩ interval ⊆ signalBall id (t/y) (2*r/|x|) := by
      rintro v ⟨hv,_⟩
      change |v*y-t| ≤ r at hv
      change |v-t/y| ≤ _
      rw [show v-t/y = (v*y-t)/y by rw [sub_div,mul_div_cancel_right₀ _ (abs_pos.mp hy')],
        abs_div]
      refine (div_le_div_of_nonneg_right hv hy'.le).trans ?_
      rw [div_le_div_iff₀ hy' hp]
      nlinarith only [mul_le_mul_of_nonneg_left (show |x| ≤ 2*|y| by linarith) hr.le]
    exact (measureReal_mono hsub).trans
      ((flat_ball_upper _ (by positivity)).trans_eq (by ring))
  · intro hn
    exfalso
    apply hn
    rw [abs_le] at hy
    rcases le_total 0 y with h|h
    · exact Or.inl ⟨by rwa [abs_of_nonneg h] at ha,hy.2⟩
    exact Or.inr ⟨hy.1,by rw [abs_of_nonpos h] at ha; linarith⟩

theorem product_upper (hx : |x| ≤ 1) (hx' : x ≠ 0) (hr : 0 < r)
    (hs : |t - x| + r ≤ |x| / 2) :
    cube.real (signalBall productSignal t r) ≤ 8 / |x| * r * (1-|x|+(|t - x|+r)) := by
  let d := |x| - (|t - x|+r)
  have hd : d ∈ Icc (0 : ℝ) 1 := by
    unfold d
    constructor <;> linarith [abs_nonneg x,abs_nonneg (t-x)]
  have hp := abs_pos.mpr hx'
  rw [productZone_volume]
  refine (SectionVolume.upper (productZone_measurable t r)
    (show MeasurableSet (edges d) from measurableSet_Icc.union measurableSet_Icc)
    (show 0 ≤ 4*r/|x| by positivity) (flat_mem.mono fun _ hy =>
      product_section hx' hr hs hy)).trans ?_
  refine (mul_le_mul_of_nonneg_left (edge_length hd) (by positivity)).trans_eq ?_
  unfold d
  ring

/-- Order of vanishing of the signal density at a nonzero truth. -/
def productOrder (x : ℝ) : ℕ := if |x| = 1 then 1 else 0

theorem latent_mass (hx : |x| ≤ 1) (hx' : x ≠ 0) :
    SignalMass cube productSignal x (productOrder x) := by
  have hp := abs_pos.mpr hx'
  refine ⟨by unfold productSignal; fun_prop,
    (ae_restrict_mem box_measurable).mono fun _ hw => abs_prod_le hw, ?_,
    ⟨|x|/2,by positivity,8/|x|,by positivity,fun t r hr hs => ?_⟩⟩
  · rcases hx.eq_or_lt with he|he
    · refine ⟨1,zero_lt_one,fun t ht r hr => ?_⟩
      simpa [productOrder,he] using
        product_lower (ht.trans hx) hr
    refine ⟨1-|x|,sub_pos.mpr he,fun t ht r hr => ?_⟩
    rw [productOrder,ite_eq_right he.ne,pow_zero,mul_one,mul_comm]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left ht _) hr.1.le).trans
      (product_lower (ht.trans hx) hr)
  refine (product_upper hx hx' hr hs).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases hx.eq_or_lt with he|he
  · simp [productOrder,he]
  rw [productOrder,ite_eq_right he.ne,pow_zero]
  linarith

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {a b c : ℝ} {q : ℕ} {M : ℝ → ℝ}

theorem both_sharp (hν : SpeedMass ν b q M)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2)) :
    SharpAt flat id ν x b (stripScale b 0 M) ∧
      SharpAt cube productSignal ν x b (stripScale b (productOrder x) M) := by
  have : IsFiniteMeasure cube := isFiniteMeasure_restrict.mpr box_finite
  exact ⟨sharp_rates (direct_mass hx) hν hx hx' hb,
    sharp_rates (latent_mass hx hx') hν hx hx' hb⟩

theorem uniform_sharp (hac : a < c) (ha : 0 ≤ a) (hl : a < b) (hu : b ≤ c)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ≤ 1 / 2) :
    SharpAt flat id (UnknownSpeed.uniformSpeed hac) x b (stripScale b 0 id) ∧
      SharpAt cube productSignal (UnknownSpeed.uniformSpeed hac) x b
        (stripScale b (productOrder x) id) :=
  both_sharp (speed_mass_uniform hac ha hl hu) hx hx' ⟨ha.trans hl.le,hb⟩

end Rati.SLT.DiscountProbe.Ages.SpeedBand
