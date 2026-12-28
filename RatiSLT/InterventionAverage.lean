/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionRisk

/-!
# Integrated risk and pointwise consistency

The pairs from the minimax argument fill a rectangle of positive area.
Their partners also fill a rectangle of the same area. This gives a
lower bound even on the average of risk capped at one, ruling out
pointwise consistency whenever effective strength fails to diverge.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Rati.Learning BinaryRegression MeasureTheory Set Filter
open scoped Topology

/-- Reward and amplitude domain. -/
def square : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

theorem compact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc

theorem square_mem {z : ℝ × ℝ} : z ∈ square ↔ |z.1| ≤ 1 ∧ |z.2| ≤ 1 :=
  and_congr abs_le.symm abs_le.symm

private def rect : Set (ℝ × ℝ) := Icc (1 / 2) 1 ×ˢ Icc (-(1 / 2)) (1 / 2)

private theorem rect_sub : rect ⊆ square := by
  rintro ⟨x, y⟩ ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
  simp only [square, mem_prod, mem_Icc]
  exact ⟨⟨le_trans (by norm_num) hx, hx'⟩, le_trans (by norm_num) hy, hy'.trans (by norm_num)⟩

private theorem rectangle_integral {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hc : Continuous F) :
    (∫ z in Icc a b ×ˢ Icc c d, F z) = ∫ x in a..b, ∫ y in c..d, F (x, y) := by
  rw [Measure.volume_eq_prod, setIntegral_prod F
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd,
    integral_Icc_eq_integral_Ioc]

variable {ι : Type*} [Fintype ι] (D : Intervention ι)

/-- Shrinking the reward and shifting the amplitude have reciprocal
Jacobians. The image stays inside the parameter square. -/
private theorem transform_le {F : ℝ × ℝ → ℝ} (hc : Continuous F) (hn : ∀ z, 0 ≤ F z) :
    (∫ z in rect, F (D.shrink * z.1, D.shift z.2)) ≤ ∫ z in square, F z := by
  let a := D.shrink * (1 / 2)
  let b := D.shrink * 1
  let c := D.shift (-(1 / 2))
  let d := D.shift (1 / 2)
  have hp := D.shrink_pos
  have hab : a ≤ b := mul_le_mul_of_nonneg_left (by norm_num) hp.le
  have hcd : c ≤ d :=
    div_le_div_of_nonneg_right (add_le_add_left (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2) _) hp.le
  have sub : Icc a b ×ˢ Icc c d ⊆ square := by
    intro z hz
    exact ⟨⟨(abs_le.mp (D.shrink_bound (by norm_num : |(1 / 2 : ℝ)| ≤ 1))).1.trans hz.1.1,
      hz.1.2.trans (abs_le.mp (D.shrink_bound (by norm_num : |(1 : ℝ)| ≤ 1))).2⟩,
      (abs_le.mp (D.shift_bound (by norm_num : |-(1 / 2 : ℝ)| ≤ 1 / 2))).1.trans hz.2.1,
      hz.2.2.trans (abs_le.mp (D.shift_bound (by norm_num : |(1 / 2 : ℝ)| ≤ 1 / 2))).2⟩
  refine le_trans (le_of_eq ?_) (setIntegral_mono_set
    (hc.continuousOn.integrableOn_compact compact_square) (Eventually.of_forall hn)
    (Eventually.of_forall sub))
  have hh : Continuous (fun z : ℝ × ℝ => F (D.shrink * z.1, D.shift z.2)) :=
    hc.comp (show Continuous (fun z : ℝ × ℝ => (D.shrink * z.1, D.shift z.2)) by
      unfold shift; fun_prop)
  rw [rect, rectangle_integral (by norm_num) (by norm_num) hh, rectangle_integral hab hcd hc]
  have he (x : ℝ) : (∫ y in -(1 / 2 : ℝ)..1 / 2, F (D.shrink * x, D.shift y)) =
      D.shrink * ∫ y in c..d, F (D.shrink * x, y) := by
    unfold c d shift
    rw [intervalIntegral.integral_comp_add_right (fun y => F (D.shrink * x, y / D.shrink))
      (D.separation * D.slope),
      intervalIntegral.integral_comp_div (fun y => F (D.shrink * x, y)) hp.ne', smul_eq_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => ∫ y in c..d, F (x, y)) hp.ne',
    smul_eq_mul, mul_inv_cancel_left₀ hp.ne']

private theorem integrated_lower {F : ℝ × ℝ → ℝ} (hc : Continuous F) (hn : ∀ z, 0 ≤ F z)
    (h : ∀ z ∈ rect, 1 / (256 * D.rewardScale) ≤ F (D.shrink * z.1, D.shift z.2) + F z) :
    1 / (4096 * D.rewardScale) ≤ (∫ z in square, F z) / 4 := by
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) compact_square
  have h₁ := setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall rect_sub)
  have h₂ := D.transform_le hc hn
  have hr : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have hh : Continuous (fun z : ℝ × ℝ => F (D.shrink * z.1, D.shift z.2)) :=
    hc.comp (show Continuous (fun z : ℝ × ℝ => (D.shrink * z.1, D.shift z.2)) by
      unfold shift; fun_prop)
  have hI := hh.continuousOn.integrableOn_compact (μ := volume) hr
  have hm := setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact hr)
    (hI.add (hi.mono_set rect_sub)) hr.measurableSet h
  simp only [Pi.add_apply] at hm
  rw [integral_add hI (hi.mono_set rect_sub)] at hm
  have hv : (∫ _z in rect, (1 : ℝ) / (256 * D.rewardScale)) = 1 / (512 * D.rewardScale) := by
    rw [rect, rectangle_integral (by norm_num) (by norm_num) continuous_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hv] at hm
  rw [show 1 / (4096 * D.rewardScale) = (1 / (512 * D.rewardScale)) / 8 by ring]
  linarith only [hm, h₁, h₂]

variable [DecidableEq ι]

/-- Average risk over the uniform square prior. -/
def averageRisk (est : (ι → Bool) → ℝ) :=
  (∫ z in square, D.risk est z.1 z.2) / 4

theorem capped_lower (est : (ι → Bool) → ℝ) :
    1 / (4096 * D.rewardScale) ≤ (∫ z in square, min (D.risk est z.1 z.2) 1) / 4 := by
  have h (z : ℝ × ℝ) := D.risk_nonneg est z.1 z.2
  refine D.integrated_lower ((D.continuous_risk est).min continuous_const)
    (fun z => le_min (h z) zero_le_one) ?_
  intro z hz
  have hx := (square_mem.mp (rect_sub hz)).1
  have hy : |z.2| ≤ 1 / 2 := abs_le.mpr hz.2
  have ht := D.rewardScale_pos
  have hb : 1 / (256 * D.rewardScale) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [D.rewardScale_ge])
  have he : 1 / (256 * D.rewardScale) ≤ z.1 ^ 2 / (64 * D.rewardScale) := by
    have hx' : 1 / 2 ≤ z.1 := hz.1.1
    field_simp
    nlinarith
  have hp := he.trans (D.pair_lower hx hy est)
  rcases le_max_iff.mp hp with hl | hr
  · exact le_add_of_le_of_nonneg (le_min hl hb) (le_min (h z) zero_le_one)
  · exact le_add_of_nonneg_of_le (le_min (D.risk_nonneg _ _ _) zero_le_one) (le_min hr hb)

theorem average_lower (est : (ι → Bool) → ℝ) :
    1 / (4096 * D.rewardScale) ≤ D.averageRisk est := by
  refine (D.capped_lower est).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact integral_mono
    (((D.continuous_risk est).min continuous_const).continuousOn.integrableOn_compact
    compact_square) ((D.continuous_risk est).continuousOn.integrableOn_compact compact_square)
    (fun _ => min_le_left _ _)

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {Q : ∀ n, Intervention (I n)}

/-- Even pointwise convergence almost everywhere under the uniform
prior forces the same threshold as uniform minimax consistency. -/
theorem grows_of_ae_consistent (est : ∀ n, (I n → Bool) → ℝ)
    (he : ∀ᵐ z ∂volume.restrict square,
      Tendsto (fun n => (Q n).risk (est n) z.1 z.2) atTop (𝓝 0)) :
    Tendsto (fun n => (Q n).rewardScale) atTop atTop := by
  let F (n : ℕ) (z : ℝ × ℝ) := min ((Q n).risk (est n) z.1 z.2) 1
  have ht : Tendsto (fun n => ∫ z in square, F n z) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict square)
      (F := F) (f := fun _ => 0) (fun _ => (1 : ℝ))
      (fun n => (((Q n).continuous_risk (est n)).min continuous_const).aestronglyMeasurable)
      (continuous_const.continuousOn.integrableOn_compact compact_square)
    simp only [integral_zero] at h
    refine h (fun n => Eventually.of_forall fun z => ?_) ?_
    · have h₀ : 0 ≤ F n z := le_min ((Q n).risk_nonneg _ _ _) zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg h₀]
      exact min_le_right _ _
    · filter_upwards [he] with z hz
      simpa using hz.min (tendsto_const_nhds (x := (1 : ℝ)))
  have hl := ht.div_const 4
  rw [zero_div] at hl
  refine tendsto_atTop.mpr fun B => ?_
  let C := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [hl.eventually (gt_mem_nhds (show 0 < 1 / (4096 * C) by positivity))]
    with n hn
  have h := ((Q n).capped_lower (est n)).trans_lt hn
  have hp := (Q n).rewardScale_pos
  exact (le_max_right 1 B).trans (le_of_lt (by
    change C < (Q n).rewardScale
    rwa [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul,
      mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4096)] at h))

/-- No uniformity in the assumed convergence is necessary. Both the
design and the domain of records can change arbitrarily with n. -/
theorem consistent_iff (Q : ∀ n, Intervention (I n)) :
    (∃ est : ∀ n, (I n → Bool) → ℝ, ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      Tendsto (fun n => (Q n).risk (est n) x y) atTop (𝓝 0)) ↔
    Tendsto (fun n => (Q n).rewardScale) atTop atTop := by
  constructor
  · rintro ⟨est, he⟩
    refine grows_of_ae_consistent est ?_
    filter_upwards [ae_restrict_mem compact_square.measurableSet] with z hz
    exact he _ _ (square_mem.mp hz).1 (square_mem.mp hz).2
  · intro h
    choose est _ he using fun n => (Q n).minimax_upper
    refine ⟨est, fun x y hx hy => ?_⟩
    have ht := h.inv_tendsto_atTop.const_mul (32 + 2 / curvature ^ 2)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (Q n).risk_nonneg _ _ _)
      (fun n => by simpa only [div_eq_mul_inv, Pi.inv_apply] using he n x y hx hy)

end Rati.SLT.DiscountProbe.Intervention
