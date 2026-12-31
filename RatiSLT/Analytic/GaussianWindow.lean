/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.MarkCounts
import RatiSLT.Analytic.PanelShift
import RatiSLT.Analytic.SharedMarks
import RatiSLT.Analytic.Novel

/-!
# Exact detection windows, including shared new symbols

If the novel rates differ, the first window is a marked Poisson
experiment, even when all marks have positive probability under both
alternatives. Two signals can also have the same nonzero probability of every novel
symbol. Their common record can contain an unbounded number of marks.
The relevant experiment is nevertheless a Gaussian shift on the
ordinary support. Its statistical distance gives both the full TV
curve and the leading constant in the least panel width.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Local Frequencies

namespace NormalTest

/-- Standard normal cumulative distribution. -/
def Φ (x : ℝ) := (gaussianReal 0 1).real (Iic x)

/-- Advantage in TV between two Gaussian shifts at distance d. -/
def advantage (d : ℝ) := Φ (d / 2) - Φ (-(d / 2))

private theorem indicator_bound (x y : ℝ) : ‖(Iic x).indicator (1 : ℝ → ℝ) y‖ ≤ 1 := by
  by_cases hy : y ≤ x <;> simp [hy]

theorem continuous_Φ : Continuous Φ := by
  let μ := gaussianReal 0 1
  have hn : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hz : ∀ᵐ y ∂gaussianReal 0 1, y ≠ x := by
    change ∀ᵐ y ∂μ, y ≠ x
    simp [ae_iff]
  unfold ContinuousAt Φ
  simp only [← integral_indicator_one measurableSet_Iic]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (.of_forall fun x => ((integrable_const (μ := gaussianReal 0 1) (1:ℝ)).indicator
      (measurableSet_Iic (a := x))).aestronglyMeasurable)
    (.of_forall fun z => .of_forall fun y => indicator_bound z y) (integrable_const _) ?_
  · filter_upwards [hz] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [lt_mem_nhds h] with z he
      simp [h.le, he.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [gt_mem_nhds h] with z he
    simp [not_le.mpr h, not_le.mpr he]

theorem strict_Φ : StrictMono Φ := by
  intro a b h
  have hp : 0 < (gaussianReal 0 1).real (Iic b \ Iic a) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro he
    have hv := gaussianReal_absolutelyContinuous' _ one_ne_zero he
    have hs : Ioo a b ⊆ Iic b \ Iic a := fun _ hx => ⟨hx.2.le, not_le.mpr hx.1⟩
    exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr h)).ne' (measure_mono_null hs hv)
  rw [measureReal_sdiff (Iic_subset_Iic.mpr h.le) measurableSet_Iic] at hp
  exact sub_pos.mp hp

theorem right_tail : Tendsto Φ atTop (𝓝 1) := by
  have ht : Tendsto (fun x : ℝ => ∫ y, (Iic x).indicator (1 : ℝ → ℝ) y ∂gaussianReal 0 1)
      atTop (𝓝 (∫ _ : ℝ, (1:ℝ) ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (.of_forall fun x => ((integrable_const (μ := gaussianReal 0 1) (1:ℝ)).indicator
      (measurableSet_Iic (a := x))).aestronglyMeasurable)
      (.of_forall fun x => .of_forall fun y => indicator_bound x y) (integrable_const _)
      (.of_forall fun y => tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop y] with x hx
    simp [hx]
  unfold Φ
  simpa only [integral_indicator_one measurableSet_Iic, integral_const, probReal_univ, one_smul]
    using ht

theorem left_tail : Tendsto Φ atBot (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => ∫ y, (Iic x).indicator (1 : ℝ → ℝ) y ∂gaussianReal 0 1)
      atBot (𝓝 (∫ _ : ℝ, (0:ℝ) ∂gaussianReal 0 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (.of_forall fun x => ((integrable_const (μ := gaussianReal 0 1) (1:ℝ)).indicator
      (measurableSet_Iic (a := x))).aestronglyMeasurable)
      (.of_forall fun x => .of_forall fun y => indicator_bound x y) (integrable_const _)
      (.of_forall fun y => tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_lt_atBot y] with x hx
    simp [not_le.mpr hx]
  unfold Φ
  simpa only [integral_indicator_one measurableSet_Iic, integral_zero] using ht

theorem continuous_advantage : Continuous advantage :=
  (continuous_Φ.comp (continuous_id.div_const 2)).sub
    (continuous_Φ.comp (continuous_id.div_const 2).neg)

theorem strict_advantage : StrictMono advantage := by
  intro d e h
  have he := div_lt_div_of_pos_right h zero_lt_two
  exact sub_lt_sub (strict_Φ he) (strict_Φ (neg_lt_neg he))

theorem advantage_limit : Tendsto advantage atTop (𝓝 1) := by
  have ht := (show Tendsto (id : ℝ → ℝ) atTop atTop from tendsto_id).atTop_div_const zero_lt_two
  unfold advantage
  simpa only [sub_zero, comp_def, id_eq] using (right_tail.comp ht).sub (left_tail.comp
    (tendsto_neg_atTop_atBot.comp ht))

@[simp] theorem advantage_zero : advantage 0 = 0 := by simp [advantage]

theorem quantile {δ : ℝ} (hd : δ ∈ Ioo (0 : ℝ) 1) :
    ∃! d : ℝ, 0 < d ∧ advantage d = δ := by
  obtain ⟨d, hp, he⟩ :=
    ((eventually_gt_atTop 0).and (advantage_limit.eventually_const_lt hd.2)).exists
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hp.le continuous_advantage.continuousOn
    (show δ ∈ Icc (advantage 0) (advantage d) from
      ⟨by rw [advantage_zero]; exact hd.1.le, he.le⟩)
  exact ⟨x, ⟨strict_advantage.lt_iff_lt.mp (by rw [hx, advantage_zero]; exact hd.1), hx⟩,
    fun y hy => strict_advantage.injective (hy.2.trans hx.symm)⟩

theorem scaled {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (gaussianReal 0 (s ^ 2).toNNReal).real (Iic x) = Φ (x / s) := by
  have he := gaussianReal_map_const_mul (μ := 0) (v := 1) s
  rw [mul_zero, mul_one, show NNReal.mk (s ^ 2) _ = (s ^ 2).toNNReal from
    NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm] at he
  rw [← he, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, Φ,
    measureReal_def]
  congr 2
  ext y
  simp [le_div_iff₀' hs]

variable {Y α : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R] {p : ProbDist Y ℝ}
  {Z : α → Y → ℝ} {u v a : Y → ℝ} {s : ℝ}

/-- Under the likelihood for shift u, the scalar score in direction a
has mean u · a and the same variance as under the null. -/
theorem below (g : Null p R Z) (hu : u ∈ tangent p.toPMF.toMeasure)
    (hs : 0 < s) (ha : Var[a; p.toPMF.toMeasure] = s ^ 2) (c : ℝ) :
    ∫ x, ((fun y => pairing (Z y) a) ⁻¹' Iic c).indicator
      (fun y => gaussian p (Z y) u) x ∂R =
    Φ ((c - ∑ i, u i * a i) / s) := by
  let W := weight R (fun x => gaussian p (Z x) u)
  have hm := (projection g a).aemeasurable
  have hw : AEMeasurable (fun y => pairing (Z y) a) W :=
    hm.mono_ac (withDensity_absolutelyContinuous _ _)
  have ht := congrArg (fun μ : Measure ℝ => μ.real (Iic c)) (tilt_projection g hu a)
  rw [← integral_indicator_one measurableSet_Iic, integral_map hw
    (measurable_one.indicator measurableSet_Iic).aestronglyMeasurable,
    weight_integral (integrable_gaussian g hu).aemeasurable (fun _ => (exp_pos _).le),
    measureReal_def, Measure.map_apply_of_aemeasurable (hm.add_const _) measurableSet_Iic] at ht
  rw [← scaled hs, ← ha, ← (projection g a).map_eq, measureReal_def,
    Measure.map_apply_of_aemeasurable hm measurableSet_Iic]
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (ht.trans ?_)
  · by_cases hx : pairing (Z x) a ≤ c <;> simp [hx]
  congr 2
  ext y
  simp [le_sub_iff_add_le]

/-- Squared distance in the multinomial experiment on the support.
Null cells contribute zero, so a separate comparison of the rare
symbols is essential. -/
def square (p : ProbDist Y ℝ) (v : Y → ℝ) : ℝ := ∑ y, v y ^ 2 / p y

theorem variance_direction (hv : v ∈ tangent p.toPMF.toMeasure) :
    Var[direction p v; p.toPMF.toMeasure] = square p v := by
  rw [variance_eq_sub (Walk.finite_lp _ _), center_direction hv, ProbDist.integral_toPMF,
    ProbDist.expect, zero_pow (by decide : 2 ≠ 0), sub_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.pow_apply, direction]
  by_cases hp : p y = 0
  · simp [hp]
  field_simp

omit [MeasurableSingletonClass Y] in
theorem contrast (hu : u ∈ tangent p.toPMF.toMeasure)
    (hv : v ∈ tangent p.toPMF.toMeasure) : u - v ∈ tangent p.toPMF.toMeasure := by
  refine ⟨?_, fun y hy => by simp [hu.2 y hy, hv.2 y hy]⟩
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hu.1, hv.1, sub_zero]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- The optimal rule for any pair of positive weights is a threshold
on one scalar score. -/
theorem ratio (p : ProbDist Y ℝ) (z u v : Y → ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    r * gaussian p z u ≤ t * gaussian p z v ↔
    pairing z (direction p (u - v)) ≤
      ((∑ i, u i * direction p (u - v) i) + ∑ i, v i * direction p (u - v) i) / 2 +
        (log t - log r) := by
  rw [gaussian, gaussian, ← log_le_log_iff (mul_pos hr (exp_pos _)) (mul_pos ht (exp_pos _)),
    log_mul hr.ne' (exp_pos _).ne', log_mul ht.ne' (exp_pos _).ne',
    log_exp, log_exp]
  have he : (∑ i, limitCell (p i) (z i) (u i)) - (∑ i, limitCell (p i) (z i) (v i)) =
      pairing z (direction p (u - v)) -
        ((∑ i, u i * direction p (u - v) i) + ∑ i, v i * direction p (u - v) i) / 2 := by
    rw [← Finset.sum_sub_distrib, pairing, ← sub_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [limitCell, direction, Pi.sub_apply, div_eq_mul_inv, mul_inv_rev]
    ring
  constructor <;> intro h <;> linarith

/-- Minimum weighted risk of testing the two alternatives. The
weights can include prices, prior odds or probabilities of seeing no
revealing marks. -/
def risk (r t s : ℝ) :=
  r * Φ ((log t - log r - s ^ 2 / 2) / s) + t * (1 - Φ ((log t - log r + s ^ 2 / 2) / s))

theorem weighted (g : Null p R Z) (hu : u ∈ tangent p.toPMF.toMeasure)
    (hv : v ∈ tangent p.toPMF.toMeasure) (hs : 0 < s) (he : square p (u - v) = s ^ 2)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∫ x, min (r * gaussian p (Z x) u) (t * gaussian p (Z x) v) ∂R = risk r t s := by
  let a := direction p (u - v)
  let U := ∑ i, u i * a i
  let V := ∑ i, v i * a i
  let c := (U + V) / 2 + (log t - log r)
  let S := (fun y => pairing (Z y) a) ⁻¹' Iic c
  have hm : NullMeasurableSet S R :=
    (projection g a).aemeasurable.nullMeasurable measurableSet_Iic
  have hd : U - V = s ^ 2 := by
    rw [← he, show U - V = ∑ i, (u i - v i) * a i by
      simp only [U, V, sub_mul, Finset.sum_sub_distrib]]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [a, direction, Pi.sub_apply, sq, mul_div_assoc]
  have ha : Var[a; p.toPMF.toMeasure] = s ^ 2 :=
    (variance_direction (contrast hu hv)).trans he
  have h₁ := integrable_gaussian g hu
  have h₂ := integrable_gaussian g hv
  have hS (x) : min (r * gaussian p (Z x) u) (t * gaussian p (Z x) v) =
      r * S.indicator (fun y => gaussian p (Z y) u) x +
        t * (gaussian p (Z x) v - S.indicator (fun y => gaussian p (Z y) v) x) := by
    have hi : r * gaussian p (Z x) u ≤ t * gaussian p (Z x) v ↔ x ∈ S := ratio p _ _ _ hr ht
    by_cases hx : x ∈ S
    · rw [min_eq_left (hi.mpr hx)]
      simp [hx]
    rw [min_eq_right (le_of_not_ge (mt hi.mp hx))]
    simp [hx]
  simp_rw [hS]
  rw [integral_add ((h₁.indicator₀ hm).const_mul _) ((h₂.sub' (h₂.indicator₀ hm)).const_mul _),
    integral_const_mul, integral_const_mul, integral_sub h₂ (h₂.indicator₀ hm), gaussian_mean g hv]
  unfold S
  rw [below g hu hs ha, below g hv hs ha, risk]
  change r * Φ ((c - U) / s) + t * (1 - Φ ((c - V) / s)) = _
  have hcu : c - U = log t - log r - s ^ 2 / 2 := by unfold c; linarith
  have hcv : c - V = log t - log r + s ^ 2 / 2 := by unfold c; linarith
  rw [hcu, hcv]

theorem optimal (g : Null p R Z) (hu : u ∈ tangent p.toPMF.toMeasure)
    (hv : v ∈ tangent p.toPMF.toMeasure) (hs : 0 < s) (he : square p (u - v) = s ^ 2) :
    1 - ∫ x, min (gaussian p (Z x) u) (gaussian p (Z x) v) ∂R = advantage s := by
  have ht := weighted g hu hv hs he one_pos one_pos
  simp only [one_mul, risk, log_one, sub_zero, zero_sub, zero_add, neg_div,
    show s ^ 2 / 2 / s = s / 2 by field_simp] at ht
  rw [ht, advantage]
  ring

end NormalTest

open NormalTest

namespace Mask

variable {I Y : Type*} [Finite I] [Fintype Y] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  {M : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (M i)]
  {D : ∀ i, ℕ → Source (M i) Y} {v : I → Y → ℝ}
  {p : ProbDist Y ℝ} {N : ℕ → ℕ}

/-- The distance depends only on the contrast of the ordinary shifts
when the complete record of rare marks has the same law. -/
theorem distance (hs : ∀ i, RegularPart (D i) p N (v i)) (i j : I)
    (hm : ∀ᶠ n in atTop, ((marks (D i n) p).replicate (N n)).average =
      ((marks (D j n) p).replicate (N n)).average)
    {d : ℝ} (hd : 0 < d) (he : square p (v i - v j) = d ^ 2) :
    Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n))
      atTop (𝓝 (advantage d)) := by
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨α, _, R, _, Z, g⟩ := Local.null p
  have ht (i) : v i ∈ tangent p.toPMF.toMeasure :=
    (hs i).ordinary_law.tangent_ae.exists.choose_spec
  rw [← optimal g (ht i) (ht j) hd he]
  simpa only [sub_sub_cancel] using (overlap hs g i j hm).const_sub (1 : ℝ)

end Mask

namespace Gate
open Marks Mask

variable {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype Y] {G : Gate P} {s : ℕ → ℝ} {c : ℝ} {ν p q : ProbDist Y ℝ}
  {N : ℕ → ℕ} {a : ℝ}

omit [IsProbabilityMeasure P] in
theorem record (G : Gate P) (ν p : ProbDist Y ℝ) (x : ℕ × Ω) :
    rare ν ((G.report ν p x.1).row x.2) = G.prob x • rare ν p := by
  ext y
  by_cases h : ν y = 0 <;> simp [rare, report, ProbDist.mix_apply, h]

omit [IsProbabilityMeasure P] in
theorem record_size (G : Gate P) (ν p : ProbDist Y ℝ) (x : ℕ × Ω) :
    total (rare ν ((G.report ν p x.1).row x.2)) = G.prob x * total (rare ν p) := by
  simp only [record, total, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

omit [IsProbabilityMeasure P] in
theorem erased (G : Gate P) (ν p : ProbDist Y ℝ) (x : ℕ × Ω) (y : Y) :
    clear ν ((G.report ν p x.1).row x.2) y - ν y = G.prob x * (clear ν p y - ν y) := by
  by_cases hy : ν y = 0
  · simp [clear, ordinary, hy]
  simp only [clear, record_size]
  simp only [ordinary, ite_eq_right hy, report, ProbDist.mix_apply, Prod.mk.eta]
  ring

theorem Tracks.regularPart (h : G.Tracks s c) (hN : Tendsto N atTop atTop)
    (ha : Tendsto (fun n => N n * s n ^ 2) atTop (𝓝 a)) (ν p : ProbDist Y ℝ) :
    RegularPart (G.report ν p) ν N ((√a * c) • ((clear ν p).prob - ν.prob)) := by
  refine ⟨hN, ?_, fun y => ?_⟩
  · simp only [record_size]
    simpa only [zero_mul] using h.zero.mul_const (total (Marks.rare ν p))
  have ht := ((ha.sqrt.comp horizon).mul h.limit).mul_const (clear ν p y - ν y)
  refine ht.congr' ?_
  filter_upwards [horizon.eventually h.positive] with x hx
  simp only [comp_apply, drift, erased, sqrt_mul (Nat.cast_nonneg _), sqrt_sq hx.le]
  field_simp

theorem no_novel (he : ¬ Novel ν p q) : rare ν p = rare ν q := by
  ext y
  by_cases hy : ν y = 0
  · have hd : p y = q y := by_contra fun h => he ⟨y, hy, h⟩
    simp [rare, hy, hd]
  simp [rare, hy]

theorem separation (he : ¬ Novel ν p q) (hne : p ≠ q) :
    0 < square ν (p.prob - q.prob) := by
  obtain ⟨y, hy⟩ : ∃ y, p y ≠ q y := by_contra fun hn => hne (by
    ext y; exact not_ne_iff.mp (not_exists.mp hn y))
  have hp := (ν.nonneg y).lt_of_ne fun h => he ⟨y, h.symm, hy⟩
  exact Finset.sum_pos' (fun i _ => div_nonneg (sq_nonneg _) (ν.nonneg _))
    ⟨y, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) hp⟩

/-- Total variation between the two unconditional mixture experiments.
The hidden sample is drawn once per panel. -/
def distinguish (G : Gate P) (ν p q : ProbDist Y ℝ) (n m : ℕ) :=
  tvDist (((G.report ν p n).replicate m).average) (((G.report ν q n).replicate m).average)

def signal (ν p q : ProbDist Y ℝ) (c : ℝ) := c * √(square ν (p.prob - q.prob))

def response (w t : ℝ) := NormalTest.advantage (√t * w)

theorem signal_pos (hc : 0 < c) (he : ¬ Novel ν p q) (hne : p ≠ q) :
    0 < signal ν p q c := mul_pos hc (sqrt_pos_of_pos (separation he hne))

theorem response_lt (w t : ℝ) : response w t < 1 := by
  apply lt_of_lt_of_le (strict_advantage (lt_add_one (√t * w)))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds advantage_limit
    ((eventually_ge_atTop _).mono fun _ h => strict_advantage.monotone h)

theorem response_spec {w d : ℝ} (hw : 0 < w) (hd : 0 < d) :
    0 < (d / w) ^ 2 ∧ response w ((d / w) ^ 2) = NormalTest.advantage d := by
  have ht := div_pos hd hw
  exact ⟨by positivity, by rw [response, sqrt_sq ht.le, div_mul_cancel₀ _ hw.ne']⟩

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Any overlap of the two sets of marks is allowed. The ordinary
shifts vanish at this first scale. -/
theorem Tracks.marked_critical (h : G.Tracks s c) (hN : Tendsto N atTop atTop)
    (ha : Tendsto (fun n => N n * s n) atTop (𝓝 a)) (ha' : 0 ≤ a)
    (ν p q : ProbDist Y ℝ) :
    Tendsto (fun n => G.distinguish ν p q n (N n)) atTop
      (𝓝 (Counts.distance (c • Marks.rare ν p) (c • Marks.rare ν q) a)) := by
  let r (i : Bool) := if i then p else q
  let L (i : Bool) := (a * c) • Marks.rare ν (r i)
  have hs (i) := (h.arrival hN ha).scaling ν (r i)
  obtain ⟨α, _, R, _, Z, g⟩ := Local.null ν
  have hl := (Scaling.overlap (P := fun _ : Bool => P) (M := fun _ : Bool => P)
    (D := fun i => G.report ν (r i)) (A := fun i _ => L i) (B := fun _ => 0)
    g hs true false).const_sub 1
  have hn (i) : 0 ≤ L i := smul_nonneg (mul_nonneg ha' h.pos.le) (rare_nonneg _ _)
  have he (k) (u : Fin k → Y) (z : Y → ℝ) (i : Bool) :
      density ν P (fun _ => L i) 0 u z = poisson (L i) u := by
    simp [density, kernel, Marks.weight, abs_of_nonneg (hn i), gaussian, limitCell]
  simp only [sub_sub_cancel, Marks.evaluate, stratum, limitRow, he, integral_const, probReal_univ,
    one_smul] at hl
  rw [Counts.distance]
  simp only [Counts.layer, smul_smul]
  exact hl

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem rates_ne (hc : 0 < c) (he : Novel ν p q) :
    c • rare ν p ≠ c • rare ν q := by
  obtain ⟨y, hy, hne⟩ := he
  intro h
  exact hne (mul_left_cancel₀ hc.ne' (by simpa [rare, hy] using congrFun h y))

theorem Tracks.marked_curve (h : G.Tracks s c) (he : Novel ν p q) :
    Curve (G.distinguish ν p q) s (Counts.distance (c • Marks.rare ν p) (c • Marks.rare ν q)) := by
  have hp := smul_nonneg h.pos.le (rare_nonneg ν p)
  have hq := smul_nonneg h.pos.le (rare_nonneg ν q)
  have hn := rates_ne h.pos he
  refine ⟨fun _ _ => ⟨tvDist_nonneg _ _, tvDist_le_one _ _⟩,
    fun n => distance_mono (G.report ν p n) (G.report ν q n), h.positive, h.rare,
    fun _ ht => Counts.range hp hq ht, Counts.continuous hp hq, Counts.strict hp hq hn,
    fun _ hd => (Counts.inverse hp hq hn hd).exists, ?_⟩
  intro t ht
  obtain ⟨hN, ha⟩ := rounding h.rare h.positive ht
  exact h.marked_critical hN ha ht.le ν p q

theorem Tracks.ordinary_critical (h : G.Tracks s c) (hN : Tendsto N atTop atTop)
    (ha : Tendsto (fun n => N n * s n ^ 2) atTop (𝓝 a)) (ha' : 0 < a)
    (he : ¬ Novel ν p q) (hne : p ≠ q) :
    Tendsto (fun n => G.distinguish ν p q n (N n)) atTop (𝓝 (response (signal ν p q c) a)) := by
  let r (i : Bool) := if i then p else q
  have hs (i) := h.regularPart hN ha ν (r i)
  refine Mask.distance (M := fun _ : Bool => P) (D := fun i => G.report ν (r i))
    (v := fun i => (√a * c) • ((clear ν (r i)).prob - ν.prob)) hs true false ?_
    (mul_pos (sqrt_pos_of_pos ha') (signal_pos h.pos he hne)) ?_
  · refine .of_forall fun n => same_law _ _ _ ?_ _
    exact congrArg P.map (funext fun ω => by
      change Marks.rare ν ((G.report ν p n).row ω) = Marks.rare ν ((G.report ν q n).row ω)
      rw [record G ν p (n, ω), record G ν q (n, ω), no_novel he])
  simp only [r, ite_true, Bool.false_eq_true, ite_false, ← smul_sub, sub_sub_sub_cancel_right,
    clear_diff _ _ _ (no_novel he)]
  rw [signal, ← mul_assoc, mul_pow, sq_sqrt (separation he hne).le]
  simp only [square, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum, mul_div_assoc]

/-- The ordinary critical window. This includes identical nonzero
masses on symbols outside the baseline support. -/
theorem Tracks.ordinary_curve (h : G.Tracks s c) (he : ¬ Novel ν p q) (hne : p ≠ q) :
    Curve (G.distinguish ν p q) (fun n => s n ^ 2) (response (signal ν p q c)) := by
  have hw := signal_pos h.pos he hne
  have hs : Tendsto (fun n => s n ^ 2) atTop (𝓝 0) := by simpa using h.rare.pow 2
  have hp : ∀ᶠ n in atTop, 0 < s n ^ 2 := h.positive.mono fun n hn => pow_pos hn _
  refine ⟨fun _ _ => ⟨tvDist_nonneg _ _, tvDist_le_one _ _⟩,
    fun n => distance_mono (G.report ν p n) (G.report ν q n), hp, hs, ?_,
    (continuous_advantage.comp (continuous_sqrt.mul continuous_const)).continuousOn,
    ?_, ?_, ?_⟩
  · intro t _
    exact ⟨advantage_zero ▸ strict_advantage.monotone (mul_nonneg (sqrt_nonneg t) hw.le),
      response_lt _ _⟩
  · intro t ht u _ htu
    exact strict_advantage (mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt ht htu) hw)
  · intro b hb
    obtain ⟨d, ⟨hd, rfl⟩, _⟩ := quantile hb
    exact ⟨_, response_spec hw hd⟩
  intro t ht
  obtain ⟨hN, ha⟩ := rounding hs hp ht
  exact h.ordinary_critical hN ha ht he hne

theorem Tracks.ordinary_width (h : G.Tracks s c) (he : ¬ Novel ν p q) (hne : p ≠ q)
    {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => leastWidth (G.distinguish ν p q) (NormalTest.advantage d) n * s n ^ 2)
      atTop (𝓝 ((d / signal ν p q c) ^ 2)) := by
  obtain ⟨ht, hf⟩ := response_spec (signal_pos h.pos he hne) hd
  rw [← hf]
  exact (h.ordinary_curve he hne).least ht

open scoped Classical in
def intensityScale (ν p q : ProbDist Y ℝ) (s : ℕ → ℝ) :=
  if Novel ν p q then s else fun n => s n ^ 2

open scoped Classical in
def limitingTV (ν p q : ProbDist Y ℝ) (c : ℝ) :=
  if Novel ν p q then Counts.distance (c • rare ν p) (c • rare ν q)
  else response (signal ν p q c)

/-- One curve theorem for every pair of distinct signals on any
finite alphabet. The normalizer depends on the specific pair. -/
theorem Tracks.curve (h : G.Tracks s c) (hne : p ≠ q) (ν : ProbDist Y ℝ) :
    Curve (G.distinguish ν p q) (intensityScale ν p q s) (limitingTV ν p q c) := by
  by_cases he : Novel ν p q
  · simpa only [intensityScale, limitingTV, ite_eq_left he] using h.marked_curve he
  simpa only [intensityScale, limitingTV, ite_eq_right he] using h.ordinary_curve he hne

/-! ## Recovering rare-rate classes at the second threshold -/

section Classes

variable {I A : Type*} [Fintype I] [Nonempty I] [Fintype A] [Nonempty A] [DecidableEq A]
  {f : I → A} {r : I → ProbDist Y ℝ}

def panels (G : Gate P) (ν : ProbDist Y ℝ) (r : I → ProbDist Y ℝ) (N : ℕ → ℕ) :=
  experiment (P := fun _ => P) (fun i => G.report ν (r i)) N

def records (G : Gate P) (ν : ProbDist Y ℝ) (r : I → ProbDist Y ℝ) (N : ℕ → ℕ) :=
  recordChannel (M := fun _ => P) (fun i => G.report ν (r i)) ν N

omit [IsProbabilityMeasure P] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem marks_report [DecidableEq Y] (G : Gate P) (ν p : ProbDist Y ℝ) (n : ℕ) :
    marks (G.report ν p n) ν =
      G.report (ProbDist.dirac none) (Mask.record ν p) n := by
  have he : (marks (G.report ν p n) ν).row =
      (G.report (ProbDist.dirac none) (Mask.record ν p) n).row := by
    ext ω z
    change Mask.record ν ((G.report ν p n).row ω) z =
      ProbDist.mix (G.prob (n, ω)) (G.mem _).1 (G.mem _).2
        (ProbDist.dirac none) (Mask.record ν p) z
    rw [ProbDist.mix_apply, ProbDist.dirac_apply]
    cases z with
    | none =>
      simp only [Mask.record, Option.elim_none, ite_true, record_size G ν p (n, ω)]
      ring
    | some y =>
      simp [Mask.record, record G ν p (n, ω)]
  have hi : Function.Injective (Source.row (P := P) (Y := Option Y)) := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases h
    rfl
  exact hi he

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- At diverging first-scale exposure, the mark record itself
converges in both simulation directions to the class label. -/
theorem Tracks.class_limit (h : G.Tracks s c) (hN : Amplifies N s)
    (hf : ∀ i j, f i = f j ↔ Marks.rare ν (r i) = Marks.rare ν (r j)) :
    Channel.LimitExperiment (G.records ν r N) (Channel.ofDet f) := by
  classical
  constructor
  · refine Channel.label_recovery_iff.mpr fun i j hij => ?_
    have hn : Marks.rare ν (r i) ≠ Marks.rare ν (r j) := mt (hf i j).mpr hij
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hn
    have hp : Novel (ProbDist.dirac none) (Mask.record ν (r i)) (Mask.record ν (r j)) :=
      ⟨some y, by simp, hy⟩
    have ht := (h.separates_iff _ _ _ N).mpr (.inl ⟨hp, hN⟩)
    simp only [records, recordChannel, family, marks_report]
    exact ht
  refine tendsto_const_nhds.congr fun n => (Channel.deficiency_zero.mpr ?_).symm
  refine Channel.ofDet_dominates_iff.mpr fun i j hij => ?_
  refine same_law (G.report ν (r i) n) (G.report ν (r j) n) ν ?_ _
  exact congrArg P.map (funext fun ω => by
    rw [record G ν (r i) (n, ω), record G ν (r j) (n, ω), (hf i j).mp hij])

variable [Nonempty Y] {α : Type*} [MeasurableSpace α] {R : Measure α}
  [IsProbabilityMeasure R] {Z : α → Y → ℝ}

/-- Every finite decision, even when some states are separated at
the first scale and others are only partially resolved. -/
theorem Tracks.classified (h : G.Tracks s c) (hN : Tendsto N atTop atTop)
    (h₁ : Amplifies N s) (h₂ : Tendsto (fun n => N n * s n ^ 2) atTop (𝓝 a))
    (hf : ∀ i j, f i = f j ↔ Marks.rare ν (r i) = Marks.rare ν (r j)) (g : Null ν R Z) :
    Channel.ValueLimit (G.panels ν r N) atTop (combinedProfile (Channel.ofDet f) ν
      (fun _ => P) (fun i => (√a * c) • ((clear ν (r i)).prob - ν.prob)) R Z) :=
  combined_values (M := fun _ => P) (D := fun i => G.report ν (r i))
    (fun i => h.regularPart hN h₂ ν (r i)) (h.class_limit h₁ hf) g

end Classes

end Gate
end Panel

namespace Basin

open Filter Topology Real Panel Rati.Learning SingularLearningTheory MeasureTheory

variable {I J X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {b : ℕ × Ω → ℝ} {t : ℕ → ℝ}
  [Fintype I] [Fintype J] {D : I → Basin q} {E : J → Basin q}
  {v : I → ℝ} {u : J → ℝ} {i : I} {j : J}

variable (hD : Anchor D v i P Xs b t) (hE : Anchor E u j P Xs b t)
  (hc : Calibrated (D i) (E j) P Xs b t) (ht : PanelClock P b t)
  (hiid : IsIIDSample q Xs P) (ha : ((D i).profile 1).Ahead ((E j).profile 1))
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {ν p r : ProbDist Y ℝ}

include hD hE hc ha

/-- Anchored empirical evidence gives an explicit Gaussian curve at
the second threshold, even on faces of the simplex. -/
theorem Anchor.ordinary_curve (he : ¬ Novel ν p r) (hne : p ≠ r) :
    Curve ((gate D E v u hiid ht).distinguish ν p r)
      (fun n => rarity (difficulty (D i) (E j)) t n ^ 2)
      (Gate.response (Gate.signal ν p r (multiplier D E v u i j))) :=
  (hD.tracks hE hc ht hiid ha).ordinary_curve he hne

/-- The target d is uniquely specified by the desired TV advantage
in (0, 1) via `NormalTest.quantile`. -/
theorem Anchor.ordinary_width (he : ¬ Novel ν p r) (hne : p ≠ r) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => leastWidth ((gate D E v u hiid ht).distinguish ν p r)
      (NormalTest.advantage d) n * rarity (difficulty (D i) (E j)) t n ^ 2) atTop
        (𝓝 ((d / Gate.signal ν p r (multiplier D E v u i j)) ^ 2)) :=
  (hD.tracks hE hc ht hiid ha).ordinary_width he hne hd

/-- The full uniform TV curve between arbitrary distinct signals of
a calibrated empirical posterior gate. The first exposure s measures
a rare mark. The second exposure s² measures the ordinary contrast. -/
theorem Anchor.comparison_curve (ν : ProbDist Y ℝ) (hne : p ≠ r) :
    Curve ((gate D E v u hiid ht).distinguish ν p r)
      (Gate.intensityScale ν p r (rarity (difficulty (D i) (E j)) t))
      (Gate.limitingTV ν p r (multiplier D E v u i j)) :=
  (hD.tracks hE hc ht hiid ha).curve hne ν

theorem Anchor.comparison_width (ν : ProbDist Y ℝ) (hne : p ≠ r) {δ : ℝ}
    (hd : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! a : ℝ, 0 < a ∧ Gate.limitingTV ν p r (multiplier D E v u i j) a = δ ∧
      Tendsto (fun n => leastWidth ((gate D E v u hiid ht).distinguish ν p r) δ n *
        Gate.intensityScale ν p r (rarity (difficulty (D i) (E j)) t) n) atTop (𝓝 a) := by
  have h := hD.comparison_curve hE hc ht hiid ha ν hne
  obtain ⟨a, hp, rfl⟩ := h.covers δ hd
  exact ⟨a, ⟨hp, rfl, h.least hp⟩, fun _ hb => tendsto_nhds_unique hb.2.2 (h.least hp)⟩

/-- A finite experiment of empirical posterior reports when N s → ∞
and N s² converges. The first signal is the class of novel rates.
Within that class an ordinary Gaussian shift remains. -/
theorem Anchor.classified_reports {H A α : Type*} [Fintype H] [Nonempty H] [Fintype A]
    [Nonempty A] [DecidableEq A] [Nonempty Y] [MeasurableSpace α]
    {R : Measure α} [IsProbabilityMeasure R] {Z : α → Y → ℝ}
    {f : H → A} {K : H → ProbDist Y ℝ} {N : ℕ → ℕ} {a : ℝ}
    (hN : Tendsto N atTop atTop) (h₁ : Amplifies N (rarity (difficulty (D i) (E j)) t))
    (h₂ : Tendsto (fun n => N n * rarity (difficulty (D i) (E j)) t n ^ 2) atTop (𝓝 a))
    (hf : ∀ x y, f x = f y ↔ Marks.rare ν (K x) = Marks.rare ν (K y))
    (g : Local.Null ν R Z) :
    Channel.ValueLimit ((gate D E v u hiid ht).panels ν K N) atTop
      (Mask.combinedProfile (Channel.ofDet f) ν (fun _ => P)
        (fun x => (√a * multiplier D E v u i j) • ((Mask.clear ν (K x)).prob - ν.prob)) R Z) :=
  (hD.tracks hE hc ht hiid ha).classified hN h₁ h₂ hf g

end Basin
end Rati.SLT.Phase
