/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeDesign
import RatiSLT.BoundedCLT

/-!
# Fisher information and score limits for the discount experiment

When individual probes vanish and total strength stays finite, the score
has a Gaussian limit and the log likelihood has a uniform quadratic
approximation. When strength diverges, normalizing by the square root
of the actual Fisher information still gives a Gaussian score.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

theorem tanh_sech (z : ℝ) : 1 - Real.tanh z ^ 2 = (Real.cosh z ^ 2)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, ← one_div]
  have hc := Real.cosh_pos z
  field_simp
  linarith [Real.cosh_sq_sub_sinh_sq z]

theorem tanh_lipschitz (x y : ℝ) : |Real.tanh y - Real.tanh x| ≤ |y - x| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun z => (Real.cosh z ^ 2)⁻¹) (C := 1)
    (fun z _ => (deriv_tanh z).hasDerivWithinAt)
    (fun z _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh z)))
    (Set.mem_univ x) (Set.mem_univ y)
  simpa using h

theorem tanh_abs_le (x : ℝ) : |Real.tanh x| ≤ |x| := by
  simpa using tanh_lipschitz 0 x

theorem tanh_abs_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  have h : 0 ≤ 1 - Real.tanh x ^ 2 := by rw [tanh_sech]; positivity
  exact abs_le_of_sq_le_sq (by linarith) zero_le_one

theorem scoreTerm_bound (d u : ℝ) (a : Bool) : |scoreTerm d u a| ≤ 2 * |d| := by
  rw [scoreTerm, abs_mul, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_sub _ _).trans (by
    have hs : |sign a| = 1 := by cases a <;> simp [sign]
    linarith [tanh_abs_le_one (d * u)])

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
  {d : ι → ℝ} {u v r : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

theorem information_zero (d : ι → ℝ) : information d 0 = strength d := by
  simp [information, strength]

theorem information_le_strength (d : ι → ℝ) (u : ℝ) :
    information d u ≤ strength d :=
  Finset.sum_le_sum fun _ _ =>
    mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

theorem information_lower (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1) :
    2 * curvature * strength d ≤ information d u := by
  rw [curvature, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), strength, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb : |d i * u| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (hd i)
  have hc := Real.cosh_le_cosh.mpr (show |d i * u| ≤ |(1 : ℝ)| by simpa using hb)
  rw [tanh_sech, mul_comm _ (d i ^ 2)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (Real.cosh_pos _) _)
    (pow_le_pow_left₀ (Real.cosh_pos _).le hc 2)) (sq_nonneg _)

theorem information_near_strength (hd : ∀ i, |d i| ≤ r) (hu : |u| ≤ 1) :
    (1 - r ^ 2) * strength d ≤ information d u := by
  rw [strength, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have ht : |Real.tanh (d i * u)| ≤ r := (tanh_abs_le (d i * u)).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (hd i))
  rw [mul_comm _ (d i ^ 2)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2) _) (sq_nonneg _)

/-- Uniform error in the quadratic approximation about the true signal.
Each probe contributes a fourth-order error at most dᵢ⁴(v - u)²/2. -/
theorem divergence_quadratic_error (hd : ∀ i, |d i| ≤ r) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |strength d * (v - u) ^ 2 / 2 - divergence d u v| ≤
      r ^ 2 * strength d * (v - u) ^ 2 / 2 := by
  unfold strength divergence
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨z, hz, he⟩ := kl_choice_taylor (d i * u) (d i * v)
  have h (x : ℝ) (hx : |x| ≤ 1) : d i * x ∈ Set.Icc (-r) r := by
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (hd i)
  have ht := (tanh_abs_le z).trans
    (abs_le.mpr (Set.uIcc_subset_Icc (h u hu) (h v hv) hz))
  have ht' : Real.tanh z ^ 2 ≤ r ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [he, ← mul_sub, mul_pow, ← tanh_sech, show
    d i ^ 2 * (v - u) ^ 2 / 2 - (1 - Real.tanh z ^ 2) * (d i ^ 2 * (v - u) ^ 2) / 2 =
    Real.tanh z ^ 2 * d i ^ 2 * (v - u) ^ 2 / 2 by ring, abs_of_nonneg (by positivity)]
  gcongr

variable {D : (n : ℕ) → Fin n → ℝ} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R a : ℕ → ℝ} {b : ℝ≥0}

/-- Score CLT under the actual action law, including unequal and signed
multipliers. The normalizer can vary from row to row. -/
theorem scaled_score_clt (hx : ∀ n, IsProbeSample P (D n) u (Y n))
    (hR : ∀ n, 0 ≤ R n) (hd : ∀ n i, |a n * D n i| ≤ R n)
    (hr : Tendsto R atTop (𝓝 0))
    (hv : Tendsto (fun n => a n ^ 2 * information (D n) u) atTop (𝓝 (b : ℝ))) :
    TendstoInDistribution (fun n ω => a n * score (D n) u (fun i => Y n i ω))
      atTop id (fun _ => P) (gaussianReal 0 b) := by
  let f (n : ℕ) (i : Fin n) (x : Bool) := a n * scoreTerm (D n i) u x
  let Z (n : ℕ) (i : Fin n) (ω : Ω) := f n i (Y n i ω)
  have he (n : ℕ) (ω : Ω) : a n * score (D n) u (fun i => Y n i ω) = ∑ i, Z n i ω := by
    rw [score, Finset.mul_sum]
  simp_rw [he]
  refine bounded_array_clt (Y := Z) (R := fun n => 2 * R n)
    (fun n i => (measurable_of_finite (f n i)).comp ((hx n).law i).measurable)
    (fun n => (hx n).indep.comp (f n) (fun _ => measurable_of_finite _)) ?_ ?_
    (fun n => mul_nonneg (by norm_num) (hR n)) (by simpa using hr.const_mul 2) ?_
  · intro n i
    unfold Z f
    rw [integral_const_mul, (hx n).term_mean i, mul_zero]
  · intro n i
    refine Eventually.of_forall fun ω => ?_
    unfold Z f
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (scoreTerm_bound _ _ _) (abs_nonneg _)).trans ?_
    rw [mul_left_comm, ← abs_mul]
    exact mul_le_mul_of_nonneg_left (hd n i) (by norm_num)
  · refine hv.congr fun n => ?_
    unfold Z f information
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_pow, integral_const_mul, (hx n).term_moment i]

theorem score_clt_finite (hu : |u| ≤ 1) (hx : ∀ n, IsProbeSample P (D n) u (Y n))
    (hR : ∀ n, 0 ≤ R n) (hd : ∀ n i, |D n i| ≤ R n) (hr : Tendsto R atTop (𝓝 0))
    (hB : Tendsto (fun n => strength (D n)) atTop (𝓝 (b : ℝ))) :
    TendstoInDistribution (fun n ω => score (D n) u (fun i => Y n i ω))
      atTop id (fun _ => P) (gaussianReal 0 b) := by
  have hL := (tendsto_const_nhds (x := (1:ℝ)) |>.sub (hr.pow 2)).mul hB
  norm_num at hL
  have hI := tendsto_of_tendsto_of_tendsto_of_le_of_le hL hB
    (fun n => information_near_strength (hd n) hu) (fun n => information_le_strength (D n) u)
  simpa using scaled_score_clt (a := fun _ => 1) hx hR (by simpa using hd) hr
    (b := b) (by simpa using hI)

/-- If the information diverges, the score has a standard normal limit
after Fisher normalization, even for non-vanishing probes. -/
theorem score_clt_divergent (hu : |u| ≤ 1) (hx : ∀ n, IsProbeSample P (D n) u (Y n))
    (hd : ∀ n i, |D n i| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop) :
    TendstoInDistribution
      (fun n ω => (Real.sqrt (information (D n) u))⁻¹ * score (D n) u (fun i => Y n i ω))
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hI : Tendsto (fun n => information (D n) u) atTop atTop :=
    tendsto_atTop_mono (fun n => information_lower (hd n) hu)
      (hB.const_mul_atTop (mul_pos (by norm_num) curvature_pos))
  have hr := (Real.tendsto_sqrt_atTop.comp hI).inv_tendsto_atTop
  refine scaled_score_clt hx (R := fun n => (Real.sqrt (information (D n) u))⁻¹)
    (fun n => by positivity) ?_ hr ?_
  · intro n i
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (information (D n) u))⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (hd n i)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hI.eventually (eventually_gt_atTop 0)] with n hn
    rw [inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
    rfl

end Rati.SLT.DiscountProbe
