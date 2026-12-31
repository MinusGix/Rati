/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Multiplicity
import RatiSLT.Analytic.Moments
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# The logarithmic derivative of singular evidence

The leading Laplace equivalence alone does not justify differentiating
the pole correction. Integrate by parts on each closed chart along one
primary coordinate, using the vector field uᵢ(b-uᵢ) so that both
boundary terms vanish. Every remaining term picks up a factor uᵢ,
hence a lower pole. This gives existence of the first correction as
a limit. Its value then follows from the undifferentiated asymptotic.
-/

noncomputable section
namespace Rati.SLT.Phase.Radial.Cube

open Filter Topology MeasureTheory Real Set SingularLearningTheory

variable {d : ℕ} {b : ℝ} {i : Fin d} {u : Fin d → ℝ}
  {a f : (Fin d → ℝ) → ℝ}

private theorem interior_cube (d : ℕ) (b : ℝ) :
    interior (cube d b) = univ.pi fun _ => Ioo 0 b := by
  rw [cube_eq_pi, interior_pi_set (finite_univ)]
  simp only [interior_Icc]

private theorem partial_continuous (hb : 0 < b)
    (ha : ContDiffOn ℝ 1 a (cube d b)) (i : Fin d) :
    ContinuousOn (fun u => fderivWithin ℝ a (cube d b) u (Pi.single i 1)) (cube d b) := by
  have hi : (interior (cube d b)).Nonempty := by
    rw [interior_cube]
    exact ⟨fun _ => b/2, fun _ _ => ⟨half_pos hb, half_lt_self hb⟩⟩
  exact (ha.continuousOn_fderivWithin (uniqueDiffOn_convex (convex_Icc _ _) hi)
    le_rfl).clm_apply continuousOn_const

/-- The integral of the partial derivative vanishes if the function
is zero on the two opposing faces. -/
private theorem partial_zero (hb : 0 < b)
    (ha : ContDiffOn ℝ 1 a (cube d b)) (hf : ContinuousOn f (cube d b))
    (h₀ : ∀ u, u i = 0 ∨ u i = b → a u = 0)
    (he : ∀ u ∈ interior (cube d b), fderiv ℝ a u (Pi.single i 1) = f u) :
    ∫ u in cube d b, f u = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
  let F (j : Fin (n+1)) := if j = i then a else 0
  let D (j : Fin (n+1)) (u : Fin (n+1) → ℝ) := if j = i then fderiv ℝ a u else 0
  have hd : ∀ u ∈ (univ.pi fun _ => Ioo (0:ℝ) b) \ (∅ : Set (Fin (n+1) → ℝ)),
      ∀ j, HasFDerivAt (F j) (D j u) u := by
    intro u hu j
    have hm : cube (n+1) b ∈ 𝓝 u := mem_interior_iff_mem_nhds.mp (by
      rw [interior_cube]; exact hu.1)
    unfold F D
    split
    · exact ((ha.differentiableOn one_ne_zero).differentiableAt hm).hasFDerivAt
    exact hasFDerivAt_const _ _
  have eq : (fun u => ∑ j, D j u (Pi.single j 1)) =ᵐ[volume.restrict (cube (n+1) b)] f := by
    have heq : interior (cube (n+1) b) =ᵐ[volume] cube (n+1) b := by
      rw [interior_cube, volume_pi]
      exact Measure.univ_pi_Ioo_ae_eq_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae heq] with u hu huv
    have hi : u ∈ interior (cube (n+1) b) := huv.mpr hu
    rw [Finset.sum_eq_single i, ← he u hi]
    · simp [D]
    · intro j _ hj
      simp [D, hj]
    · simp
  have h := integral_divergence_of_hasFDerivAt_off_countable' 0 (fun _ => b)
    (fun _ => hb.le) F D ∅ countable_empty (fun j => by
      unfold F; split
      · exact ha.continuousOn
      exact continuousOn_const) hd ((hf.integrableOn_compact isCompact_Icc).congr eq.symm)
  rw [← integral_congr_ae eq, h]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = i
  · subst j
    have hfront (x : Fin n → ℝ) : a (i.insertNth b x) = 0 := h₀ _ (.inr (by simp))
    have hback (x : Fin n → ℝ) : a (i.insertNth 0 x) = 0 := h₀ _ (.inl (by simp))
    simp [F, hfront, hback]
  simp [F, hj]

/-- Stretch coordinate i by 1+y. -/
private def stretch (i : Fin d) (u : Fin d → ℝ) (y : ℝ) :=
  u + y • (u i • Pi.single i (1:ℝ))

@[simp] private theorem stretch_zero : stretch i u 0 = u := by simp [stretch]

@[simp] private theorem stretch_self (y : ℝ) :
    stretch i u y i = (1+y)*u i := by simp [stretch, add_mul]

private theorem stretch_product (h : Fin d → ℕ) (y : ℝ) :
    ∏ j, (stretch i u y j) ^ h j = (1+y)^h i * ∏ j, u j ^ h j := by
  have hj (j : Fin d) : stretch i u y j ^ h j =
      (if j = i then (1+y)^h j else 1) * u j ^ h j := by
    by_cases he : j = i
    · simp [he, mul_pow]
    simp [he, stretch]
  simp only [hj, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

private theorem along (hu : u ∈ interior (cube d b)) (ha : ContDiffOn ℝ 1 a (cube d b))
    (i : Fin d) :
    HasDerivAt (fun y => a (stretch i u y))
      (u i * fderiv ℝ a u (Pi.single i 1)) 0 := by
  have he : HasDerivAt (stretch i u) (u i • Pi.single i (1:ℝ)) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const
      (u i • Pi.single i (1:ℝ))).const_add u)
  have hD := ((ha.differentiableOn one_ne_zero).differentiableAt
    (mem_interior_iff_mem_nhds.mp hu)).hasFDerivAt
  simpa only [map_smul, smul_eq_mul] using!
    hD.comp_hasDerivAt_of_eq 0 he stretch_zero.symm

private theorem scaled_power (p : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1+y)^p * x) (p * x) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).const_add 1).pow p).mul_const x

variable (k h : Fin d → ℕ)

private theorem weight_diff : ContDiff ℝ 1 (monomialWeight h) := by
  unfold monomialWeight
  simp only [rpow_natCast]
  fun_prop

private theorem loss_diff : ContDiff ℝ 1 (normalCrossing k) := by
  unfold normalCrossing
  fun_prop

private theorem weight_along (i : Fin d) (u : Fin d → ℝ) :
    HasDerivAt (fun y => monomialWeight h (stretch i u y)) (h i * monomialWeight h u) 0 := by
  simpa only [monomialWeight, rpow_natCast, stretch_product] using
    (scaled_power (h i) (monomialWeight h u) :
      HasDerivAt (fun y : ℝ => (1+y)^h i * monomialWeight h u) _ 0)

private theorem loss_along (i : Fin d) (u : Fin d → ℝ) :
    HasDerivAt (fun y => normalCrossing k (stretch i u y))
      (2*k i * normalCrossing k u) 0 := by
  simp only [normalCrossing, stretch_product]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    scaled_power (2*k i) (∏ j, u j ^ (2 * k j))

/-- With vanishing endpoints, differentiating uᵢ g integrates to
zero. The identity uses the scale derivative of g, so it never
divides by a coordinate near the singular face. -/
private theorem scale_by_parts (hb : 0 < b) (ha : ContDiffOn ℝ 1 a (cube d b))
    (hf : ContinuousOn f (cube d b)) (h₀ : ∀ u, u i = b → a u = 0)
    (he : ∀ u ∈ interior (cube d b), HasDerivAt (fun y => a (stretch i u y)) (f u - a u) 0) :
    ∫ u in cube d b, f u = 0 := by
  have hs : ContDiffOn ℝ 1 (fun u : Fin d → ℝ => u i) (cube d b) := by fun_prop
  refine partial_zero (i := i) hb (hs.mul ha) hf (fun u hu => ?_) (fun u hu => ?_)
  · rcases hu with hu|hu
    · simp [hu]
    simp [h₀ u hu]
  have ha' := ((ha.differentiableOn one_ne_zero).differentiableAt
    (mem_interior_iff_mem_nhds.mp hu)).hasFDerivAt
  have hd := (hasFDerivAt_apply i u).mul ha'
  have hd' := (along hu ha i).unique (he u hu)
  change fderiv ℝ ((fun u : Fin d → ℝ => u i) * a) u (Pi.single i 1) = f u
  rw [hd.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  linarith

/-- Remaining continuous amplitude after differentiating the weight
and the cutoff uᵢ(b-uᵢ). -/
def correction (b : ℝ) (i : Fin d) (a : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) :=
  (b-u i) * fderivWithin ℝ a (cube d b) u (Pi.single i 1) - (h i + 2 : ℝ) * a u

theorem correction_continuous (hb : 0 < b) (ha : ContDiffOn ℝ 1 a (cube d b)) (i : Fin d) :
    ContinuousOn (correction h b i a) (cube d b) :=
  ((continuousOn_const.sub (continuous_apply i).continuousOn).mul
    (partial_continuous hb ha i)).sub (continuousOn_const.mul ha.continuousOn)

private def term (t p : ℝ) (a : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) :=
  normalCrossing k u ^ p * exp (-(t * normalCrossing k u)) * monomialWeight h u * a u

private theorem term_continuous (ha : ContinuousOn a (cube d b)) (t : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (term k h t p a) (cube d b) := by
  have hc := (loss_diff k).continuous
  exact (((((continuous_rpow_const hp).comp hc).mul
    (continuous_exp.comp (continuous_const.mul hc).neg)).mul
      (weight_diff h).continuous).continuousOn.mul ha)

/-- An exact real-time recurrence. The right side uses a lower
singularity type if i is primary. -/
theorem recurrence (hb : 0 < b) (ha : ContDiffOn ℝ 1 a (cube d b))
    {i : Fin d} (hi : 0 < k i) (t : ℝ) :
    b * (2 * k i) * (t * kernel k h b 1 t a -
      ((h i : ℝ)+1)/(2*k i) * kernel k h b 0 t a) =
    kernel k (raise h i) b 0 t (correction h b i a) +
      2*k i * t * kernel k (raise h i) b 1 t a := by
  let g (u : Fin d → ℝ) := (b-u i) * exp (-(t * normalCrossing k u)) * monomialWeight h u * a u
  have hg : ContDiffOn ℝ 1 g (cube d b) := by
    have h₁ := (loss_diff k).contDiffOn (s := cube d b)
    have h₂ := (weight_diff h).contDiffOn (s := cube d b)
    unfold g
    fun_prop
  let A := term k h t 1 a
  let B := term k h t 0 a
  let C := term k (raise h i) t 0 (correction h b i a)
  let D := term k (raise h i) t 1 a
  have hA : ContinuousOn A (cube d b) := term_continuous _ _ ha.continuousOn t zero_le_one
  have hB : ContinuousOn B (cube d b) := term_continuous _ _ ha.continuousOn t le_rfl
  have hC : ContinuousOn C (cube d b) := term_continuous _ _
    (correction_continuous h hb ha i) t le_rfl
  have hD : ContinuousOn D (cube d b) := term_continuous _ _ ha.continuousOn t zero_le_one
  let f u := C u + 2*k i * t * D u - b * (2*k i) * (t * A u - ((h i:ℝ)+1)/(2*k i) * B u)
  have hf : ContinuousOn f (cube d b) :=
    (hC.add (continuousOn_const.mul hD)).sub (continuousOn_const.mul
      ((continuousOn_const.mul hA).sub (continuousOn_const.mul hB)))
  have hki : (0:ℝ) < 2*k i := by positivity
  have he (u) (hu : u ∈ interior (cube d b)) :
      HasDerivAt (fun y => g (stretch i u y)) (f u - g u) 0 := by
    have hs : HasDerivAt (fun y => stretch i u y i) (u i) 0 := by
      simpa only [stretch_self, one_mul] using!
        (((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const (u i))
    have h₁ := (hs.const_sub b).fun_mul (((loss_along k i u).const_mul t).neg.exp)
    have hd := (h₁.fun_mul (weight_along h i u)).fun_mul (along hu ha i)
    convert hd using 1
    simp only [f, A, B, C, D, g, term, correction, stretch_zero, Pi.neg_apply,
      weight_raise, rpow_zero, rpow_one, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hu)]
    field_simp
    ring
  have h₀ := scale_by_parts hb hg hf (i := i) (by intro u hu; simp [g, hu]) he
  have hA' : IntegrableOn A (cube d b) := hA.integrableOn_compact isCompact_Icc
  have hB' : IntegrableOn B (cube d b) := hB.integrableOn_compact isCompact_Icc
  have hC' : IntegrableOn C (cube d b) := hC.integrableOn_compact isCompact_Icc
  have hD' : IntegrableOn D (cube d b) := hD.integrableOn_compact isCompact_Icc
  unfold f at h₀
  rw [integral_sub (f := fun u => C u + 2*k i * t * D u)
    (g := fun u => b * (2*k i) * (t * A u - ((h i:ℝ)+1)/(2*k i) * B u)) (hC'.add (hD'.const_mul _))
    (((hA'.const_mul _).sub (hB'.const_mul _)).const_mul _),
    integral_add hC' (hD'.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub (hA'.const_mul _) (hB'.const_mul _), integral_const_mul, integral_const_mul] at h₀
  exact (sub_eq_zero.mp h₀).symm

/-- Existence of the limit after cancellation of the leading pole.
For a lower type the two separate terms already have limits. -/
theorem next (hk : ∃ j, 0 < k j) (hb : 0 < b) (ha : ContDiffOn ℝ 1 a (cube d b))
    {lam : ℝ} {m : ℕ} (hl : lam ≤ monomialRlct k h hk)
    (hm : monomialRlct k h hk = lam → monomialMultiplicity k h hk ≤ m) :
    ∃ c : ℝ, Tendsto (fun t : ℝ =>
      log t * (t^(lam+1) / log t^(m-1) * kernel k h b 1 t a -
        lam * (t^(lam+0) / log t^(m-1) * kernel k h b 0 t a))) atTop (𝓝 c) := by
  by_cases he : monomialRlct k h hk = lam ∧ monomialMultiplicity k h hk = m
  · obtain ⟨i, hi⟩ : (criticalCoords k h hk).Nonempty :=
      (atlas k h hk hb).primary_nonempty ()
    have hki := (Finset.mem_filter.mp hi).2.1
    have hr := (Finset.mem_filter.mp hi).2.2.trans he.1
    have h' : lam < monomialRlct k (raise h i) hk ∨
        monomialRlct k (raise h i) hk = lam ∧ monomialMultiplicity k (raise h i) hk < m := by
      rw [← he.1, ← he.2]
      rcases type_raise hi with hlt|⟨h₁, h₂⟩
      · exact .inl hlt
      exact .inr ⟨h₁, by omega⟩
    obtain ⟨c₀, hc₀⟩ := lower k (raise h i) hk hb (correction_continuous h hb ha i)
      (le_refl 0) h'
    obtain ⟨c₁, hc₁⟩ := lower k (raise h i) hk hb ha.continuousOn zero_le_one h'
    have hK : 0 < b * (2 * (k i:ℝ)) := by positivity
    refine ⟨_, ((hc₀.add (hc₁.const_mul (2*(k i:ℝ)))).div_const (b*(2*k i))).congr' ?_⟩
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [rpow_add_one ht.ne', add_zero, div_eq_iff hK.ne']
    have htt := recurrence k h hb ha hki t
    rw [hr] at htt
    rw [show kernel k (raise h i) b 0 t (correction h b i a) =
        b * (2 * k i) * (t * kernel k h b 1 t a - lam * kernel k h b 0 t a)
          - 2*k i * t * kernel k (raise h i) b 1 t a by linarith only [htt]]
    ring
  have h' : lam < monomialRlct k h hk ∨
      monomialRlct k h hk = lam ∧ monomialMultiplicity k h hk < m := by
    rcases hl.eq_or_lt with h|h
    · exact .inr ⟨h.symm, (hm h.symm).lt_of_ne fun he' => he ⟨h.symm, he'⟩⟩
    exact .inl h
  obtain ⟨_, hc₀⟩ := lower k h hk hb ha.continuousOn (le_refl 0) h'
  obtain ⟨_, hc₁⟩ := lower k h hk hb ha.continuousOn zero_le_one h'
  refine ⟨_, (hc₁.sub (hc₀.const_mul lam)).congr fun t => ?_⟩
  ring

end Rati.SLT.Phase.Radial.Cube

namespace Rati.SLT.Phase.Radial

open Filter Topology MeasureTheory Real Set SingularLearningTheory

variable {d : ℕ} {K φ : (Fin d → ℝ) → ℝ} {W : Set (Fin d → ℝ)}
  (R : ResolutionAtlas K φ W)

private theorem kernel_eq (α : R.ι) (p t : ℝ) :
    R.chartRadialInsertion α 1 p t 0 (R.chartWeightCM α) =
    Cube.kernel (R.k α) (R.h α) (R.b α) p t (R.weight α) := by
  unfold ResolutionAtlas.chartRadialInsertion Cube.kernel
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  simp only [mul_one, ContinuousMap.zero_apply, mul_zero, add_zero,
    ResolutionAtlas.chartWeightCM_apply, R.clamp_of_mem (α := α) hu]
  rfl

/-- The centered first radial moment, magnified by a logarithm,
has a finite limit for an arbitrary resolution. -/
theorem next_limit :
    ∃ c : ℝ, Tendsto (fun t : ℝ => log t * (sum R 1 1 t 0 R.chartWeightCM -
      R.rlct * sum R 1 0 t 0 R.chartWeightCM)) atTop (𝓝 c) := by
  choose c hc using fun α => Cube.next (R.k α) (R.h α) (R.active α) (R.b_pos α)
    (R.weight_contDiffOn α) (R.rlct_le_chartRlct α) (fun h => R.chartMult_le_mult h)
  refine ⟨_, (tendsto_finsetSum Finset.univ fun α _ => hc α).congr fun t => ?_⟩
  simp only [sum, factor, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.zero_apply,
    kernel_eq]

end Rati.SLT.Phase.Radial

namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Real Set SingularLearningTheory

/-- A convergent remainder cannot have a nonzero drift per unit of
log log t. Apply Cauchy's mean value theorem on [t, t²]. -/
theorem no_log_drift {F f : ℝ → ℝ} {a c : ℝ}
    (hF : Tendsto F atTop (𝓝 a)) (hf : Tendsto f atTop (𝓝 c))
    (hd : ∀ᶠ t in atTop, HasDerivAt F (f t / (t * log t)) t) : c = 0 := by
  let g t := log (log t)
  have hg {t : ℝ} (ht : 1 < t) : HasDerivAt g (1/(t * log t)) t := by
    have ht' := zero_lt_one.trans ht
    simpa only [g, div_eq_mul_inv, mul_inv, one_mul] using!
      (hasDerivAt_log ht'.ne').log (log_pos ht).ne'
  have he : ∀ᶠ t : ℝ in atTop, ∃ u, t < u ∧ f u = (F (t^2)-F t) / log 2 := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hd
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 1] with t hn ht
    have ht' : t < t^2 := by nlinarith
    obtain ⟨u, hu, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F
      (fun u => f u / (u*log u)) ht'
      (fun u h => (hN u (hn.trans h.1)).continuousAt.continuousWithinAt)
      (fun u h => hN u (hn.trans h.1.le)) g (fun u => 1/(u*log u))
      (fun u h => (hg (ht.trans_le h.1)).continuousAt.continuousWithinAt)
      (fun _ h => hg (ht.trans h.1))
    have hh : g (t^2) - g t = log 2 := by
      simp only [g, log_pow, Nat.cast_ofNat, log_mul (by norm_num : (2:ℝ) ≠ 0) (log_pos ht).ne',
        add_sub_cancel_right]
    rw [hh] at he
    have hu' := ht.trans hu.1
    have hp := zero_lt_one.trans hu'
    have hl := log_pos hu'
    refine ⟨u, hu.1, (eq_div_iff (log_pos (by norm_num : (1:ℝ) < 2)).ne').mpr ?_⟩
    field_simp at he
    linarith
  let u (t : ℝ) := Classical.epsilon fun x => t < x ∧ f x = (F (t^2)-F t) / log 2
  have hu : ∀ᶠ t in atTop, t < u t ∧ f (u t) = (F (t^2)-F t) / log 2 :=
    he.mono fun _ ht => Classical.epsilon_spec ht
  have hu' : Tendsto u atTop atTop :=
    tendsto_atTop_mono' atTop (hu.mono fun t ht => ht.1.le) tendsto_id
  have h := ((hF.comp (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).sub hF).div_const (log 2)
  rw [sub_self, zero_div] at h
  exact tendsto_nhds_unique (hf.comp hu') (h.congr' (hu.mono fun _ ht => ht.2.symm))

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  (B : Basin q)

local notation "K" => excessLoss q B.p B.w₀
local notation "μ" => priorMeasure B.φ B.W
local notation "L" => laplaceScale B.lam B.m

/-- Scaled population Gibbs excess, or the slope of negative log
evidence against log effective time. -/
def populationSlope (t : ℝ) := B.moment 1 t K / B.moment 0 t 1

omit [IsProbabilityMeasure q] in
theorem moment_zero (t : ℝ) : B.moment 0 t 1 = B.population t / L t := by
  rw [moment, B.population_eq, B.prior_integral]
  simp only [Pi.one_apply, one_mul, rpow_zero, mul_one, div_eq_inv_mul]

omit [IsProbabilityMeasure q] in
theorem populationSlope_eq {t : ℝ} (ht : 1 < t) :
    B.populationSlope t = t * (∫ w, K w * exp (-(t * K w)) ∂μ) / B.population t := by
  rw [populationSlope, B.moment_zero, moment, B.prior_integral, rpow_one,
    div_mul_eq_mul_div, div_div_div_cancel_right₀ (laplaceScale_pos ht).ne']

/-- The normalized integral in the Watanabe expansion is smooth,
with derivative determined by the exact Gibbs excess. -/
theorem populationSlope_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => log (L s / B.population s))
      ((log t * (B.populationSlope t - B.lam) + (B.m - 1 : ℝ)) / (t * log t)) t := by
  have hi : -t ∈ interior (integrableExpSet K μ) := by
    refine mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun s => ?_)
    change Integrable (fun w => exp (s * K w)) μ
    exact B.integrable_prior (continuous_exp.comp_continuousOn
      (continuousOn_const.mul B.standing.conditionI.continuousOn_K))
  have hd : HasDerivAt B.population (-(∫ w, K w * exp (-(t * K w)) ∂μ)) t := by
    have h := (hasDerivAt_integral_pow_mul_exp_real hi 0).comp t (hasDerivAt_neg t)
    rw [show B.population = _ from funext B.population_eq]
    simpa only [Function.comp_def, pow_zero, one_mul, zero_add, pow_one, neg_mul,
      mul_neg_one] using! h
  have hp := zero_lt_one.trans ht
  have hl := log_pos ht
  have hz := B.population_pos t
  have he := (((hasDerivAt_id' t).rpow_const (p := -B.lam) (Or.inl hp.ne')).fun_mul
    ((hasDerivAt_log hp.ne').rpow_const (p := (B.m:ℝ)-1) (Or.inl hl.ne'))).div hd hz.ne'
  convert he.log (div_pos (laplaceScale_pos ht) hz).ne' using 1
  · rfl
  rw [B.populationSlope_eq ht]
  simp only [Pi.div_apply, rpow_sub_one hp.ne', rpow_sub_one hl.ne']
  field_simp
  ring

private theorem centered_limit :
    ∃ c : ℝ, Tendsto (fun t => log t * (B.moment 1 t K - B.lam * B.moment 0 t 1))
      atTop (𝓝 c) := by
  obtain ⟨A⟩ := B.has_atlas
  obtain ⟨H, hH⟩ := B.standing.compact.exists_bound_of_continuousOn
    B.standing.conditionI.continuousOn_K
  have hL (w) (hw : w ∈ B.W) : |K w| ≤ |H| :=
    ((norm_eq_abs _).symm.le.trans (hH w hw)).trans (le_abs_self _)
  have h₁ := (A.unit.mul_K hL le_rfl zero_le_one).log_tail
    (mul_nonneg zero_le_one (abs_nonneg _))
  have h₀ := A.unit.log_tail zero_le_one
  simp only [zero_add, Pi.one_apply, one_mul, mul_one] at h₁ h₀
  obtain ⟨c, hc⟩ := Radial.next_limit A.R.toResolutionAtlas
  rw [A.exponents.1] at hc
  refine ⟨c, ?_⟩
  have h := hc.add (h₁.sub (h₀.const_mul B.lam))
  rw [mul_zero, sub_zero, add_zero] at h
  exact h.congr fun t => by ring

/-- The differentiated pole correction. Only C¹ chart weights
are needed. The sign is negative for a multiple pole. -/
theorem populationSlope_limit :
    Tendsto (fun t => log t * (B.populationSlope t - B.lam)) atTop
      (𝓝 (1 - (B.m:ℝ))) := by
  obtain ⟨c, hc⟩ := B.centered_limit
  have hz : Tendsto (fun t => B.moment 0 t 1) atTop (𝓝 B.amplitude) := by
    simpa only [B.moment_zero] using B.amplitude_limit
  have h : Tendsto (fun t => log t * (B.populationSlope t - B.lam)) atTop
      (𝓝 (c / B.amplitude)) := by
    refine (hc.div hz B.amplitude_pos.ne').congr' ?_
    filter_upwards [hz.eventually_ne B.amplitude_pos.ne'] with t ht
    simp only [Pi.div_apply, populationSlope]
    field_simp
  have hv : Tendsto (fun t => log (L t / B.population t)) atTop (𝓝 (log B.amplitude⁻¹)) := by
    simpa only [inv_div] using
      (B.amplitude_limit.inv₀ B.amplitude_pos.ne').log (inv_ne_zero B.amplitude_pos.ne')
  have he := no_log_drift hv (h.add_const ((B.m:ℝ)-1))
    ((eventually_gt_atTop 1).mono fun _ ht => B.populationSlope_deriv ht)
  rwa [show 1 - (B.m:ℝ) = c / B.amplitude by linarith]

end Rati.SLT.Phase.Basin
