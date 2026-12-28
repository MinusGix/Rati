/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Intervention

/-!
# Which small interventions identify the reward?

The reciprocal of the regularized residual strength gives the minimax
squared error up to absolute constants. The lower bound pairs a whole
rectangle of parameters with nearby alternatives. Its change of variables
preserves area, so the hard pairs also give an average risk lower bound.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Rati.Learning BinaryRegression Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Intervention ι)

def risk (est : (ι → Bool) → ℝ) (x y : ℝ) :=
  (law (D.logits x y)).expect fun a => (est a - x) ^ 2

theorem risk_nonneg (est : (ι → Bool) → ℝ) (x y : ℝ) : 0 ≤ D.risk est x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ((law _).nonneg _) (sq_nonneg _)

theorem continuous_risk (est : (ι → Bool) → ℝ) :
    Continuous (Function.uncurry (D.risk est)) := by
  unfold Function.uncurry risk ProbDist.expect
  refine continuous_finsetSum _ fun a _ => ?_
  refine Continuous.mul ?_ (show Continuous (fun z : ℝ × ℝ => (est a - z.1) ^ 2) by fun_prop)
  exact (continuous_law a).comp (show Continuous (fun z : ℝ × ℝ => D.logits z.1 z.2) by
    unfold logits mismatch; fun_prop)

private theorem diff_sq {x u : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1) : (x - u) ^ 2 ≤ 4 := by
  have h := (abs_sub x u).trans (add_le_add hx hu)
  rw [← sq_abs]
  nlinarith [abs_nonneg (x - u)]

/-- A single constrained maximum likelihood estimator works uniformly
over all rewards and amplitudes, even for singular designs. -/
theorem minimax_upper :
    ∃ est : (ι → Bool) → ℝ, (∀ a, |est a| ≤ 1) ∧
      ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      D.risk est x y ≤ (32 + 2 / curvature ^ 2) / D.rewardScale := by
  let U := Icc (-1 : ℝ) 1
  let C := (fun p : ℝ × ℝ => D.coeff p.1 p.2) '' (U ×ˢ U)
  have hc : IsCompact C := (isCompact_Icc.prod isCompact_Icc).image (by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_fst.mul (continuous_snd.add continuous_const))
  have mem {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : D.coeff x y ∈ C :=
    ⟨(x, y), ⟨abs_le.mp hx, abs_le.mp hy⟩, rfl⟩
  have hn : C.Nonempty := ⟨D.coeff 0 0, mem (by simp) (by simp)⟩
  have hp : ∀ z ∈ C, ∀ i, |predict D.columns z i| ≤ 1 := by
    rintro _ ⟨⟨x, y⟩, h, rfl⟩
    rw [predict_coeff]
    exact D.logits_bound (abs_le.mpr h.1) (abs_le.mpr h.2)
  have hd : ∀ z ∈ C, ∀ w ∈ C, D.diagonal.gap (w - z) ≤ 16 := by
    rintro _ ⟨⟨u, v⟩, hu, rfl⟩ _ ⟨⟨x, y⟩, hx, rfl⟩
    have h (a b : ℝ) (ha : a ∈ U) (hb : b ∈ U) : |a * b| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hb)).trans (abs_le.mpr ha)
    rw [gap_coeff]
    linarith only [diff_sq (abs_le.mpr hx.1) (abs_le.mpr hu.1),
      diff_sq (h x y hx.1 hx.2) (h u v hu.1 hu.2)]
  obtain ⟨f, hf, he⟩ := D.diagonal.exists_estimator hc hn hp hd
  refine ⟨fun a => f a 0, fun a => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨⟨x, y⟩, hm, h⟩ := hf a
    change |f a 0| ≤ 1
    rw [← h]
    exact abs_le.mpr hm.1
  · have h := he _ (mem hx hy) 0
    rw [predict_coeff] at h
    norm_num [diagonal, coeff] at h
    exact h

section
omit [DecidableEq ι]

/-- Fractional change in reward for a comparison experiment. -/
def separation := Real.sqrt (1 / (8 * D.rewardScale))

theorem separation_sq : D.separation ^ 2 = 1 / (8 * D.rewardScale) :=
  Real.sq_sqrt (by have := D.rewardScale_pos; positivity)

theorem separation_pos : 0 < D.separation := by
  have := D.rewardScale_pos
  unfold separation
  positivity

theorem separation_le : D.separation ≤ 1 / 4 := by
  rw [separation, Real.sqrt_le_iff]
  exact ⟨by norm_num, (div_le_iff₀ (by have := D.rewardScale_pos; positivity)).mpr
    (by linarith [D.rewardScale_ge])⟩

theorem separation_slope : |D.separation * D.slope| ≤ 1 / 4 := by
  apply abs_le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, D.separation_sq, div_mul_eq_mul_div, div_le_iff₀
    (by have := D.rewardScale_pos; positivity)]
  unfold rewardScale
  linarith [strength_nonneg D.residual]

def shrink := 1 - D.separation

theorem shrink_bounds : 3 / 4 ≤ D.shrink ∧ D.shrink ≤ 1 := by
  unfold shrink
  constructor <;> linarith [D.separation_le, D.separation_pos]

theorem shrink_pos : 0 < D.shrink := lt_of_lt_of_le (by norm_num) D.shrink_bounds.1

def shift (y : ℝ) := (y + D.separation * D.slope) / D.shrink

theorem shift_bound {y : ℝ} (hy : |y| ≤ 1 / 2) : |D.shift y| ≤ 1 := by
  rw [shift, abs_div, abs_of_pos D.shrink_pos, div_le_iff₀ D.shrink_pos]
  refine (abs_add_le _ _).trans ?_
  linarith only [hy, D.separation_slope, D.shrink_bounds.1]

theorem shrink_bound {x : ℝ} (hx : |x| ≤ 1) : |D.shrink * x| ≤ 1 := by
  rw [abs_mul, abs_of_pos D.shrink_pos]
  exact (mul_le_of_le_one_right D.shrink_pos.le hx).trans D.shrink_bounds.2

theorem logits_sub (x y : ℝ) :
    D.logits x y - D.logits (D.shrink * x) (D.shift y) =
      fun i => D.residual i * (D.separation * x) := by
  ext i
  have h : D.shrink * D.shift y = y + D.separation * D.slope :=
    mul_div_cancel₀ _ D.shrink_pos.ne'
  simp only [Pi.sub_apply, logits, mismatch, residual]
  unfold shrink at h ⊢
  linear_combination -(D.loading i * x) * h

end

theorem pair_tv {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1 / 2) :
    tvDist (law (D.logits (D.shrink * x) (D.shift y))) (law (D.logits x y)) ≤ 1 / 2 := by
  have h := pinsker_ineq (law (D.logits (D.shrink * x) (D.shift y))) (law (D.logits x y))
    (fun _ _ => (law_pos _ _).ne')
  have hu := h.trans (kl_bounds (D.logits_bound (D.shrink_bound hx) (D.shift_bound hy))
    (D.logits_bound hx (by linarith : |y| ≤ 1))).2
  rw [D.logits_sub] at hu
  have he : strength (fun i => D.residual i * (D.separation * x)) =
      strength D.residual * D.separation ^ 2 * x ^ 2 := by
    simp only [strength, mul_pow, ← Finset.sum_mul, mul_assoc]
  have hb : strength D.residual * D.separation ^ 2 * x ^ 2 ≤ 1 / 8 := by
    refine (mul_le_of_le_one_right (mul_nonneg (strength_nonneg _) (sq_nonneg _))
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2 : x ^ 2 ≤ 1)).trans ?_
    rw [D.separation_sq, ← mul_div_assoc,
      div_le_iff₀ (by have := D.rewardScale_pos; positivity)]
    unfold rewardScale
    linarith [sq_nonneg D.slope]
  rw [he] at hu
  nlinarith only [hu, hb]

theorem pair_lower {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1 / 2)
    (est : (ι → Bool) → ℝ) :
    x ^ 2 / (64 * D.rewardScale) ≤
      max (D.risk est (D.shrink * x) (D.shift y)) (D.risk est x y) := by
  refine le_trans ?_ (two_point_square_loss _ _ _ _ est)
  have h := mul_le_mul_of_nonneg_left (D.pair_tv hx hy) (sq_nonneg (D.shrink * x - x))
  rw [show (D.shrink * x - x) ^ 2 = D.separation ^ 2 * x ^ 2 by unfold shrink; ring,
    D.separation_sq] at h ⊢
  have := D.rewardScale_pos
  field_simp at h ⊢
  linarith

/-- A pair fixed before choosing the estimator. -/
theorem minimax_lower :
    ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ ∀ est : (ι → Bool) → ℝ,
      1 / (64 * D.rewardScale) ≤ max (D.risk est x y) (D.risk est 1 0) := by
  refine ⟨D.shrink, D.shift 0, ?_, D.shift_bound (by norm_num), fun est => ?_⟩
  · rw [abs_of_pos D.shrink_pos]
    exact D.shrink_bounds.2
  · simpa only [one_pow, mul_one] using D.pair_lower
      (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : |(0 : ℝ)| ≤ 1 / 2) est

end Rati.SLT.DiscountProbe.Intervention
