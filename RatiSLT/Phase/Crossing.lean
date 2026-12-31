/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Margins

/-!
# An observable switching temperature

Given log odds E as a function of inverse temperature and a nominal
power b > 0, use the infimum of the rational upper phase in [b / 2, 2b].
It is measurable even if some data sets have discontinuous odds or no
crossing. On a certified interval it is the unique exact threshold.

The slope estimate below controls the nonlinear error in the location
of the threshold by the error in the slope times the displacement.
This is useful when sample fluctuations of the energy are much larger
than the random term one wants to resolve.
-/

noncomputable section
namespace Rati.SLT.Phase.Crossing

open Filter Topology Real MeasureTheory Set

private def probe (E : ℝ → ℝ) (b : ℝ) (r : ℚ) :=
  if b / 2 < (r:ℝ) ∧ (r:ℝ) < 2 * b ∧ 0 < E r then (r:ℝ) else 2 * b

/-- First crossing in a factor-two interval, with upper endpoint
as fallback. Only countably many odds are used. -/
def cut (E : ℝ → ℝ) (b : ℝ) := ⨅ r : ℚ, probe E b r

theorem measurable_cut {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → ℝ → ℝ} {b : Ω → ℝ} (hb : AEMeasurable b P)
    (hE : ∀ r : ℚ, AEMeasurable (fun ω => E ω r) P) :
    AEMeasurable (fun ω => cut (E ω) (b ω)) P := by
  refine AEMeasurable.iInf (f := fun r ω => probe (E ω) (b ω) r) fun r => ?_
  let f := (hE r).mk (fun ω => E ω r)
  have hf : Measurable f := (hE r).measurable_mk
  let g := hb.mk b
  have hg : Measurable g := hb.measurable_mk
  have h : Measurable (fun ω =>
      if g ω / 2 < (r:ℝ) ∧ (r:ℝ) < 2 * g ω ∧ 0 < f ω then (r:ℝ) else 2 * g ω) :=
    Measurable.ite ((measurableSet_lt (hg.div_const 2) (measurable_const (a := (r:ℝ)))).inter
      ((measurableSet_lt (measurable_const (a := (r:ℝ))) (hg.const_mul 2)).inter
        (measurableSet_lt (measurable_const (a := 0)) hf))) measurable_const (hg.const_mul _)
  refine h.aemeasurable.congr ?_
  filter_upwards [hb.ae_eq_mk, (hE r).ae_eq_mk] with ω h₁ h₂
  unfold probe g f
  rw [h₁, h₂]

variable {b : ℝ} {E : ℝ → ℝ}

/-- A certified transition, including the direction of the switch. -/
structure Switch (E : ℝ → ℝ) (b : ℝ) : Prop where
  interior : cut E b ∈ Ioo (b / 2) (2 * b)
  zero : E (cut E b) = 0
  strict : StrictMonoOn E (Icc (b / 2) (2 * b))

theorem of_root {t : ℝ} (hm : StrictMonoOn E (Icc (b / 2) (2 * b)))
    (ht : t ∈ Ioo (b / 2) (2 * b)) (he : E t = 0) : Switch E b := by
  have hv (r : ℚ) : t ≤ probe E b r := by
    unfold probe
    split
    · next h =>
      exact ((hm.lt_iff_lt (Ioo_subset_Icc_self ht) ⟨h.1.le, h.2.1.le⟩).mp
        (he.trans_lt h.2.2)).le
    exact ht.2.le
  have hh : cut E b = t := by
    refine le_antisymm ?_ (le_ciInf hv)
    by_contra! h
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_min ht.2 h)
    obtain ⟨h₂, h₃⟩ := lt_min_iff.mp hr'
    have hp := he ▸ hm (Ioo_subset_Icc_self ht) ⟨(ht.1.trans hr).le, h₂.le⟩ hr
    have hle : cut E b ≤ probe E b r := ciInf_le
      (show BddBelow (range (probe E b)) from ⟨t, by rintro _ ⟨q, rfl⟩; exact hv q⟩) r
    rw [probe, ite_eq_left ⟨ht.1.trans hr, h₂, hp⟩] at hle
    exact h₃.not_ge hle
  exact ⟨hh.symm ▸ ht, hh.symm ▸ he, hm⟩

theorem of_sign (hb : 0 < b) (hc : ContinuousOn E (Icc (b / 2) (2 * b)))
    (hm : StrictMonoOn E (Icc (b / 2) (2 * b))) (hl : E (b / 2) < 0)
    (hr : 0 < E (2 * b)) : Switch E b := by
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by linarith : b / 2 ≤ 2 * b) hc
    (show (0:ℝ) ∈ Icc (E (b / 2)) (E (2 * b)) from ⟨hl.le, hr.le⟩)
  refine of_root hm ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩ he
  · rintro rfl; exact hl.ne he
  · rintro rfl; exact hr.ne' he

namespace Switch

variable (s : Switch E b) {t : ℝ}
include s

theorem below (ht : t ∈ Icc (b / 2) (2 * b)) : E t < 0 ↔ t < cut E b :=
  s.zero ▸ s.strict.lt_iff_lt ht (Ioo_subset_Icc_self s.interior)

theorem above (ht : t ∈ Icc (b / 2) (2 * b)) : 0 < E t ↔ cut E b < t :=
  s.zero ▸ s.strict.lt_iff_lt (Ioo_subset_Icc_self s.interior) ht

theorem tied (ht : t ∈ Icc (b / 2) (2 * b)) : E t = 0 ↔ t = cut E b := by
  constructor
  · intro he
    exact s.strict.injOn ht (Ioo_subset_Icc_self s.interior) (he.trans s.zero.symm)
  · rintro rfl
    exact s.zero

theorem unique : ∃! t ∈ Icc (b / 2) (2 * b), E t = 0 :=
  ⟨_, ⟨Ioo_subset_Icc_self s.interior, s.zero⟩, fun _ h => (s.tied h.1).mp h.2⟩

/-- Pairwise conclusion inside any finite competition. -/
theorem posterior_switch {I : Type*} [Fintype I] [Nonempty I]
    (F : ℝ → I → ℝ) (i j : I) (ht : t ∈ Icc (b / 2) (2 * b))
    (he : E t = F t i - F t j) :
    (posterior (F t) j < posterior (F t) i ↔ t < cut E b) ∧
    (posterior (F t) i = posterior (F t) j ↔ t = cut E b) ∧
    (posterior (F t) i < posterior (F t) j ↔ cut E b < t) := by
  rw [← s.below ht, ← s.above ht, ← s.tied ht, he, preferred_iff, preferred_iff,
    sub_lt_zero, sub_pos, sub_eq_zero]
  refine ⟨Iff.rfl, ?_, Iff.rfl⟩
  rw [posterior_apply, posterior_apply, div_left_inj₀ (partition_pos _).ne',
    exp_eq_exp, neg_inj]

end Switch

/-- Center slope r² d with error r D. The statistical application
takes r = √n and d equal to the positive population loss gap. -/
structure SlopeBound (E : ℝ → ℝ) (b r d D : ℝ) : Prop where
  continuous : ContinuousOn E (Icc (b / 2) (2 * b))
  bound : ∀ t ∈ Icc (b / 2) (2 * b), ∀ u ∈ Icc (b / 2) (2 * b), t ≤ u →
    |E u - E t - r ^ 2 * d * (u - t)| ≤ r * D * (u - t)

namespace SlopeBound

variable {r d D T : ℝ} (h : SlopeBound E b r d D)
include h

theorem error {t u : ℝ} (ht : t ∈ Icc (b / 2) (2 * b)) (hu : u ∈ Icc (b / 2) (2 * b)) :
    |E u - E t - r ^ 2 * d * (u - t)| ≤ r * D * |u - t| := by
  rcases le_total t u with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact h.bound _ ht _ hu he
  rw [abs_sub_comm u t, abs_of_nonneg (sub_nonneg.mpr he), ← abs_neg,
    show -(E u - E t - r ^ 2 * d * (u - t)) =
      E t - E u - r ^ 2 * d * (t - u) by ring]
  exact h.bound _ hu _ ht he

theorem lower (hr : 0 < r) (hD : D ≤ r * d / 2)
    {t u : ℝ} (ht : t ∈ Icc (b / 2) (2 * b)) (hu : u ∈ Icc (b / 2) (2 * b)) (htu : t ≤ u) :
    r ^ 2 * d / 2 * (u - t) ≤ E u - E t := by
  have he := (abs_le.mp (h.bound _ ht _ hu htu)).1
  linarith only [he, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hr.le)
    (sub_nonneg.mpr htu)]

theorem switch (hb : 0 < b) (hr : 0 < r) (hd : 0 < d) (hD : D ≤ r * d / 2)
    (h₀ : |E b| ≤ b * r * T) (hT : T < r * d / 4) : Switch E b := by
  have hm : StrictMonoOn E (Icc (b / 2) (2 * b)) := by
    intro t ht u hu htu
    exact sub_pos.mp (lt_of_lt_of_le
      (mul_pos (by positivity : 0 < r ^ 2 * d / 2) (sub_pos.mpr htu))
      (h.lower hr hD ht hu htu.le))
  have hs : |E b| < b * r * (r * d / 4) :=
    h₀.trans_lt (mul_lt_mul_of_pos_left hT (by positivity))
  have h₁ : b ∈ Icc (b / 2) (2 * b) := ⟨by linarith, by linarith⟩
  have h₂ := h₁.1.trans h₁.2
  apply of_sign hb h.continuous hm
  · linarith only [(abs_lt.mp hs).2, h.lower hr hD (left_mem_Icc.mpr h₂) h₁ h₁.1]
  · linarith only [(abs_lt.mp hs).1, h.lower hr hD h₁ (right_mem_Icc.mpr h₂) h₁.2,
      show 0 < b * r ^ 2 * d by positivity]

theorem displacement (hb : 0 < b) (hr : 0 < r) (hd : 0 < d) (hD : D ≤ r * d / 2)
    (h₀ : |E b| ≤ b * r * T) (hs : Switch E b) :
    r * |cut E b - b| ≤ b * (2 * T / d) := by
  have hv : b ∈ Icc (b / 2) (2 * b) := ⟨by linarith, by linarith⟩
  have he : r ^ 2 * d / 2 * |cut E b - b| ≤ b * r * T := by
    rcases le_total (cut E b) b with ht|ht
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht)]
      have hh := h.lower hr hD (Ioo_subset_Icc_self hs.interior) hv ht
      rw [hs.zero, sub_zero] at hh
      exact hh.trans (abs_le.mp h₀).2
    rw [abs_of_nonneg (sub_nonneg.mpr ht)]
    have hh := h.lower hr hD hv (Ioo_subset_Icc_self hs.interior) ht
    rw [hs.zero, zero_sub] at hh
    linarith only [hh, (abs_le.mp h₀).1]
  rw [← mul_div_assoc, le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ hr
  linarith only [he]

/-- Nonasymptotic error of locating the root by the nominal slope. -/
theorem locate (hb : 0 < b) (hr : 0 < r) (hd : 0 < d) (hn : 0 ≤ D)
    (hD : D ≤ r * d / 2) (h₀ : |E b| ≤ b * r * T) (hs : Switch E b) :
    |r ^ 2 * d * (cut E b - b) + E b| ≤ b * (D * (2 * T / d)) := by
  have he := h.error (show b ∈ Icc (b / 2) (2 * b) from ⟨by linarith, by linarith⟩)
    (Ioo_subset_Icc_self hs.interior)
  rw [hs.zero, zero_sub, ← neg_add', abs_neg, add_comm] at he
  have ht := mul_le_mul_of_nonneg_left (h.displacement hb hr hd hD h₀ hs) hn
  exact he.trans (by linarith only [ht])

end SlopeBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : ℕ × Ω → ℝ → ℝ} {b r D : ℕ × Ω → ℝ} {d : ℝ}

/-- A first-order stochastic root expansion with control of the
nonlinear error one order below the energy fluctuation. -/
structure Located (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ × Ω → ℝ → ℝ) (b r : ℕ × Ω → ℝ) (d : ℝ) : Prop where
  switch : ∀ᶠ x in inProbability P, Switch (E x) (b x)
  displacement : Tight P (fun x => r x * (cut (E x) (b x) - b x) / b x)
  error : Tight P (fun x => (r x ^ 2 * d * (cut (E x) (b x) - b x) + E x (b x)) / b x)

/-- Only the initial energy on the scale b r and a uniform
slope error on scale r need to be tight. No independence or
measurability of the proposed scales is needed. -/
theorem locate (hd : 0 < d) (hb : ∀ᶠ x in inProbability P, 0 < b x)
    (hr : Tendsto r (inProbability P) atTop) (hD : Tight P D)
    (h : ∀ᶠ x in inProbability P, 0 ≤ D x ∧ SlopeBound (E x) (b x) (r x) d (D x))
    (h₀ : Tight P (fun x => E x (b x) / (b x * r x))) :
    Located P E b r d := by
  let T := fun x => |E x (b x) / (b x * r x)|
  have hT : Tight P T := h₀.abs
  have hd' := hD.mul_vanishing (tendsto_inv_atTop_zero.comp hr)
  have ht' := hT.mul_vanishing (tendsto_inv_atTop_zero.comp hr)
  have he : ∀ᶠ x in inProbability P,
      0 < b x ∧ 0 < r x ∧ D x ≤ r x * d / 2 ∧
      |E x (b x)| ≤ b x * r x * T x ∧ T x < r x * d / 4 := by
    filter_upwards [hb, hr.eventually_gt_atTop 0, hd'.eventually_le_const (half_pos hd),
      ht'.eventually_lt_const (show 0 < d / 4 by positivity)] with x h₁ h₂ h₃ h₄
    refine ⟨h₁, h₂, ?_, ?_, ?_⟩
    · have ht : D x / r x ≤ d/2 := h₃
      linarith [(div_le_iff₀ h₂).mp ht]
    · unfold T
      rw [abs_div, abs_of_pos (mul_pos h₁ h₂),
        mul_div_cancel₀ _ (mul_pos h₁ h₂).ne']
    · have ht : T x / r x < d/4 := h₄
      linarith [(div_lt_iff₀ h₂).mp ht]
  have hs : ∀ᶠ x in inProbability P, Switch (E x) (b x) := by
    filter_upwards [he, h] with x ⟨hp, hq, hv, hu, hw⟩ hx
    exact hx.2.switch hp hq hd hv hu hw
  have hv : Tight P (fun x => 2 * T x / d) :=
    ((Tight.bounded (U := fun _ => (2:ℝ)) (K := |(2:ℝ)|)
      (Eventually.of_forall fun _ => le_rfl)).mul hT).div_const hd
  refine ⟨hs, hv.dominate ?_, (hD.mul hv).dominate ?_⟩
  · filter_upwards [he, h, hs] with x ⟨hp, hq, hd', hu, _⟩ hx hz
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hq, div_le_iff₀ hp, mul_comm _ (b x)]
    exact hx.2.displacement hp hq hd hd' hu hz
  filter_upwards [he, h, hs] with x ⟨hp, hq, hd', hu, _⟩ hx hz
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm _ (b x)]
  exact hx.2.locate hp hq hd hx.1 hd' hu hz

theorem Located.relative (h : Located P E b r d)
    (hr : Tendsto r (inProbability P) atTop) (hb : ∀ᶠ x in inProbability P, 0 < b x) :
    Tendsto (fun x => cut (E x) (b x) / b x) (inProbability P) (𝓝 1) := by
  have ht := (h.displacement.mul_vanishing (tendsto_inv_atTop_zero.comp hr)).add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hb, hr.eventually_gt_atTop 0] with x hx hy
  simp only [Function.comp_def]
  field_simp
  ring

/-- All posterior odds levels near the same root. The probe may be
selected after observing the data. -/
theorem local_law (hd : 0 < d) (hr : Tendsto r (inProbability P) atTop) (hD : Tight P D)
    (h : ∀ᶠ x in inProbability P, SlopeBound (E x) (b x) (r x) d (D x))
    (hs : ∀ᶠ x in inProbability P, Switch (E x) (b x))
    {t : ℕ × Ω → ℝ} (ht : ∀ᶠ x in inProbability P, t x ∈ Icc (b x / 2) (2 * b x))
    (a : ℝ) :
    Tendsto (fun x => E x (t x)) (inProbability P) (𝓝 a) ↔
      Tendsto (fun x => r x ^ 2 * (t x - cut (E x) (b x))) (inProbability P) (𝓝 (a/d)) := by
  let u := fun x => r x ^ 2 * (t x - cut (E x) (b x))
  let s := fun x => if u x = 0 then d else E x (t x) / u x
  have he : Tendsto s (inProbability P) (𝓝 d) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ (hD.abs.mul_vanishing (tendsto_inv_atTop_zero.comp hr))
    filter_upwards [h, hs, ht, hr.eventually_gt_atTop 0] with x hx ha hv hp
    simp only [Function.comp_def, norm_eq_abs, s]
    split
    · rw [sub_self, abs_zero]
      positivity
    next hu =>
      have hb := hx.error (Ioo_subset_Icc_self ha.interior) hv
      rw [ha.zero, sub_zero, mul_right_comm _ d] at hb
      rw [div_sub' hu, abs_div, div_le_iff₀ (abs_pos.mpr hu)]
      refine hb.trans ?_
      unfold u
      rw [abs_mul, abs_of_pos (pow_pos hp 2 : 0 < r x ^ 2)]
      apply le_of_le_of_eq (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le) (abs_nonneg _))
      field_simp
  have hi : ∀ᶠ x in inProbability P, E x (t x) = u x * s x := by
    filter_upwards [hs, hr.eventually_gt_atTop 0] with x hx hp
    unfold s
    split
    next hu =>
      rw [hu, zero_mul]
      have hh := (mul_eq_zero.mp hu).resolve_left (pow_ne_zero 2 hp.ne')
      rw [sub_eq_zero.mp hh, hx.zero]
    next hu => exact (mul_div_cancel₀ _ hu).symm
  constructor
  · intro H
    refine (H.div he hd.ne').congr' ?_
    filter_upwards [hi, he.eventually_ne hd.ne'] with x hx hv
    change E x (t x) / s x = u x
    rw [hx, mul_div_cancel_right₀ _ hv]
  · intro H
    have he' := H.mul he
    rw [div_mul_cancel₀ _ hd.ne'] at he'
    exact he'.congr' (hi.mono fun _ h₁ => h₁.symm)

end Rati.SLT.Phase.Crossing
