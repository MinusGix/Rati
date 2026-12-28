/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OccupationLimit
import Rati.Learning.JointFrequency
import RatiSLT.NormalThreshold

/-! # Uniform weighted frequencies for two decisions

Two reports increase with the absolute value of the same limiting score.
Their marginal deployment curves determine all directed disagreement
frequencies, even with ties and with prices chosen after seeing the record.
-/

noncomputable section
namespace Rati.SLT.NormalBand
open MeasureTheory Rati.Learning ProbabilityTheory Set Filter Rati.Learning.Occupation
open scoped Topology

variable {w X Y : ℕ → ℝ} {f g : ℝ → ℝ} {x y : ℝ}

namespace IncreasingReport

theorem frequency (hf : IncreasingReport f) (hw : Weights w) (h : SampleLimit w X f) :
    ThresholdCurve atTop (fun n x => fraction w (fun i => X i < x) n) (below f) (f 0) := by
  refine hf.of_pointwise (fun n _ _ hxy => fraction_mono hw.nonneg
    (fun _ hi => lt_of_lt_of_le hi hxy) n) (fun n _ => fraction_mem hw.nonneg _ n) fun x _ => ?_
  apply h.event hw (s := Iio x) measurableSet_Iio
  rw [frontier_Iio]
  exact hf.no_tie x

theorem weak_frequency (hf : IncreasingReport f) (hw : Weights w) (h : SampleLimit w X f) :
    ThresholdCurve atTop (fun n x => fraction w (fun i => X i ≤ x) n) (below f) (f 0) := by
  refine hf.of_pointwise (fun n _ _ hxy => fraction_mono hw.nonneg
    (fun _ hi => le_trans hi hxy) n) (fun n _ => fraction_mem hw.nonneg _ n) fun x _ => ?_
  have he : (gaussianReal 0 1).real (f ⁻¹' Iic x) = below f x := by
    refine measureReal_congr (ae_iff.mpr (measure_mono_null ?_ (hf.no_tie x)))
    intro z hz
    exact of_not_not fun hn => hz (show f z ≤ x ↔ f z < x from
      ⟨fun hh => hh.lt_of_ne hn, fun hh => hh.le⟩)
  rw [← he]
  apply h.event hw (s := Iic x) measurableSet_Iic
  rw [frontier_Iic]
  exact hf.no_tie x

theorem mono (hf : IncreasingReport f) : MonotoneOn f (Ici 0) := by
  intro a ha b hb hab
  exact le_of_not_gt fun h => hab.not_gt (by
    simpa only [abs_of_nonneg (mem_Ici.mp ha), abs_of_nonneg (mem_Ici.mp hb)] using hf.lt.mp h)

theorem diagonal (hf : IncreasingReport f) (hg : IncreasingReport g) (hw : Weights w)
    (h : SampleLimit w (fun i => (X i, Y i)) (fun z => (f z, g z))) :
    CalibrationCurve atTop
      (fun n a => fraction w (fun i => X i < f a ∧ Y i < g a) n) (NormalBand.mass 0) := by
  refine ⟨fun n _ ha _ hb hab => fraction_mono hw.nonneg
    (fun _ hi => ⟨hi.1.trans_le (hf.mono ha hb hab), hi.2.trans_le (hg.mono ha hb hab)⟩) n,
    fun n _ _ => fraction_mem hw.nonneg _ n, fun a ha => ?_,
    fun _ ha _ _ hab => NormalBand.strict ha hab, fun _ ha => ⟨measureReal_nonneg, lt_one ha⟩,
    fun y hy => ?_⟩
  · let s := {p : ℝ × ℝ | p.1 < f a}
    let t := {p : ℝ × ℝ | p.2 < g a}
    have he : (gaussianReal 0 1).real ((fun z => (f z, g z)) ⁻¹' (s ∩ t)) =
        NormalBand.mass 0 a := by
      rw [centered]
      simp only [s, t, preimage_inter, preimage_ofPred_eq, hf.lt, hg.lt, abs_of_nonneg ha,
        inter_self]
    rw [← he]
    refine h.event hw (s := s ∩ t) ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)).measurableSet ?_
    refine measure_mono_null ?_ (measure_union_null (hf.no_tie (f a)) (hg.no_tie (g a)))
    intro z hz
    rcases frontier_inter_subset s t hz with hs | ht
    · exact Or.inl (frontier_lt_subset_eq continuous_fst continuous_const hs.1)
    exact Or.inr (frontier_lt_subset_eq continuous_snd continuous_const ht.2)
  obtain ⟨a, ha, he⟩ := realize hy.1 hy.2
  exact ⟨a, ha.le, he⟩

end IncreasingReport

namespace IncreasingReport

/-- Match the smaller deployment probability by a common score cutoff. -/
private theorem common (hf : IncreasingReport f) (hg : IncreasingReport g)
    (hx : f 0 ≤ x) (hy : g 0 ≤ y) :
    ∃ a ≥ 0, f a ≤ x ∧ g a ≤ y ∧
      NormalBand.mass 0 a = min (below f x) (below g y) := by
  obtain ⟨a, ha, rfl⟩ := hf.preimage hx
  obtain ⟨b, hb, rfl⟩ := hg.preimage hy
  rw [hf.at_value ha, hg.at_value hb]
  rcases le_total a b with h | h
  · have he := hf.strict.monotoneOn hx (hx.trans (hf.mono ha hb h)) (hf.mono ha hb h)
    rw [hf.at_value ha, hf.at_value hb] at he
    exact ⟨a, ha, le_rfl, hg.mono ha hb h, (min_eq_left he).symm⟩
  have he := hg.strict.monotoneOn hy (hy.trans (hg.mono hb ha h)) (hg.mono hb ha h)
  rw [hg.at_value hb, hg.at_value ha] at he
  exact ⟨b, hb, hf.mono hb ha h, le_rfl, (min_eq_right he).symm⟩

/-- Arbitrary choices at ties. Even the tie rule can change with the horizon. -/
theorem comparison (hf : IncreasingReport f) (hg : IncreasingReport g) (hw : Weights w)
    (h : SampleLimit w (fun i => (X i, Y i)) (fun z => (f z, g z))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x y, ∀ r : ℕ → Prop,
      (∀ i, X i < x ∧ y < Y i → r i) → (∀ i, r i → X i ≤ x ∧ y ≤ Y i) →
      |max 0 (below f x - below g y) - fraction w r n| < ε := by
  have hd := (hf.diagonal hg hw h).uniform
  unfold SampleLimit at h
  have hx := (hf.frequency (X := X) hw (h.continuous_comp continuous_fst)).uniform
  have hy := (hg.weak_frequency (X := Y) hw (h.continuous_comp continuous_snd)).uniform
  have hxw := (hf.weak_frequency (X := X) hw (h.continuous_comp continuous_fst)).uniform
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hx _ (half_pos hε),
    Metric.tendstoUniformly_iff.mp hxw _ (half_pos hε),
    Metric.tendstoUniformly_iff.mp hy _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp hd _ (half_pos hε)] with n hx' hxw' hy' hd' x y r hl' hu'
  simp only [Real.dist_eq, abs_lt] at hx' hxw' hy' hd' ⊢
  have hm := le_max_left (0 : ℝ) (below f x - below g y)
  have hm' := le_max_right (0 : ℝ) (below f x - below g y)
  constructor
  · have hu : fraction w r n ≤
        fraction w (fun i => X i ≤ x) n :=
      fraction_mono hw.nonneg (fun i hi => (hu' i hi).1) n
    rcases le_total x (f 0) with h₁ | h₁
    · linarith only [hu, hε, hm, (hxw' x).1, hf.base h₁]
    rcases le_total y (g 0) with h₂ | h₂
    · linarith only [hu, hε, hm', (hxw' x).1, hg.base h₂]
    obtain ⟨a, ha, hf', hg', he⟩ := hf.common hg h₁ h₂
    have hl : fraction w r n ≤
        fraction w (fun i => X i ≤ x) n -
          fraction w (fun i => X i < f a ∧ Y i < g a) n :=
      fraction_diff hw.nonneg (fun i hi => (hu' i hi).1)
        (fun i hi hi' => (hi'.2.trans_le hg').not_ge (hu' i hi).2)
        (fun _ hi => (hi.1.trans_le hf').le) n
    have he' := (hd' a ha).2
    rw [he] at he'
    rcases le_total (below f x) (below g y) with hc | hc
    · rw [min_eq_left hc] at he'
      linarith only [(hxw' x).1, hl, he', hm]
    rw [min_eq_right hc] at he'
    linarith only [(hxw' x).1, hl, he', hm']
  have hl : fraction w (fun i => X i < x) n - fraction w (fun i => Y i ≤ y) n ≤
      fraction w r n :=
    fraction_sub_le hw.nonneg (fun i hi hh => hl' i ⟨hi, lt_of_not_ge hh⟩) n
  rw [sub_lt_iff_lt_add]
  refine max_lt ?_ ?_
  · exact add_pos_of_pos_of_nonneg hε (fraction_mem hw.nonneg _ n).1
  linarith only [(hx' x).2, (hy' y).1, hl]

end IncreasingReport

theorem IncreasingReport.disagreement (hf : IncreasingReport f) (hg : IncreasingReport g)
    (hw : Weights w) (h : SampleLimit w (fun i => (X i, Y i)) (fun z => (f z, g z))) :
    TendstoUniformly (fun n (p : ℝ × ℝ) =>
      fraction w (fun i => X i < p.1 ∧ p.2 < Y i) n)
      (fun p => max 0 (below f p.1 - below g p.2)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hf.comparison hg hw h ε hε] with n hn p
  rw [Real.dist_eq]
  exact hn p.1 p.2 _ (fun _ hi => hi) (fun _ hi => ⟨hi.1.le, hi.2.le⟩)

theorem IncreasingReport.ties (hf : IncreasingReport f) (hw : Weights w)
    (h : SampleLimit w X f) :
    TendstoUniformly (fun n x => fraction w (fun i => X i = x) n) (fun _ => 0) atTop := by
  unfold SampleLimit at h
  have hh : SampleLimit w (fun i => (X i, X i)) (fun z => (f z, f z)) :=
    h.continuous_comp (continuous_id.prodMk continuous_id)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hf.comparison hf hw hh ε hε] with n hn x
  have he := hn x x (fun i => X i = x) (fun _ hi => (hi.1.not_ge hi.2.le).elim)
    (fun _ hi => ⟨hi.le, hi.ge⟩)
  rwa [sub_self, max_self, ← Real.dist_eq] at he

/-- At matched probabilities, even counting every tie against agreement,
the fraction of failures goes to zero uniformly in both prices. -/
theorem IncreasingReport.matched (hf : IncreasingReport f) (hg : IncreasingReport g)
    (hw : Weights w) (h : SampleLimit w (fun i => (X i, Y i)) (fun z => (f z, g z))) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x y, below f x = below g y →
      fraction w (fun i => (X i ≤ x ∧ y ≤ Y i) ∨ (Y i ≤ y ∧ x ≤ X i)) n < ε := by
  intro ε hε
  have hh : SampleLimit w (fun i => (Y i, X i)) (fun z => (g z, f z)) := by
    unfold SampleLimit at h
    exact h.continuous_comp continuous_swap
  filter_upwards [hf.comparison hg hw h _ (half_pos hε),
    hg.comparison hf hw hh _ (half_pos hε)] with n hi hj x y he
  let p := fun i => X i ≤ x ∧ y ≤ Y i
  let q := fun i => Y i ≤ y ∧ x ≤ X i
  have ha := hi x y p (fun _ ht => ⟨ht.1.le, ht.2.le⟩) fun _ ht => ht
  have hb := hj y x q (fun _ ht => ⟨ht.1.le, ht.2.le⟩) fun _ ht => ht
  rw [he, sub_self, max_self, zero_sub, abs_neg] at ha hb
  have hl : fraction w (fun i => p i ∨ q i) n - fraction w p n ≤ fraction w q n :=
    fraction_sub_le hw.nonneg (fun _ ho hp => ho.resolve_left hp) n
  change fraction w (fun i => p i ∨ q i) n < ε
  linarith only [hl, (abs_lt.mp ha).2, (abs_lt.mp hb).2]

end Rati.SLT.NormalBand
