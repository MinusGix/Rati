/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Influence

/-!
# A sharp upper bound for the realizable WBIC variance

A likelihood-ratio bound suffices. On approach to any zero face,
Fatou applied to the nonnegative exponential remainder gives the
one-sided estimate E[a²] ≤ 2, even without an exponential moment
bound on the family of quotients. This is enough for the strict
inequality in [Watanabe 2013, Theorem 4].

We use positivity of the essential-face functional to average
the squared quotient. The Gamma ratio gives a strictly stronger
bound than λ/2 for every λ > 0.
-/

noncomputable section
namespace Rati.SLT.Phase

open MeasureTheory Real Filter Set Topology ProbabilityTheory SingularLearningTheory
open scoped ENNReal

namespace Likelihood

/-- The square of the ratio Γ(s+1/2) / Γ(s) is strictly less than s.
Integrate the nonzero square (√x - √s)² against the Gamma kernel. -/
theorem gamma_strict {s : ℝ} (hs : 0 < s) :
    Gamma (s + 1/2) < √s * Gamma s := by
  let G := fun (a x : ℝ) => exp (-x) * x ^ (a - 1)
  let f := fun x => G (s+1) x + s * G s x - (2*√s) * G (s+1/2) x
  have h₁ := GammaIntegral_convergent (show 0 < s + 1 by positivity)
  have h₂ := (GammaIntegral_convergent hs).const_mul s
  have h₃ := (GammaIntegral_convergent (show 0 < s + 1/2 by positivity)).const_mul (2*√s)
  have hadd : IntegrableOn (fun x => G (s+1) x + s * G s x) (Ioi 0) := h₁.add h₂
  have hi : IntegrableOn f (Ioi 0) := hadd.sub h₃
  have he {x : ℝ} (hx : 0 < x) : f x = G s x * (√x - √s) ^ 2 := by
    have hm : x ^ (s + 1/2 - 1) = x ^ (s - 1) * √x := by
      rw [sqrt_eq_rpow, ← rpow_add hx]
      ring_nf
    have hh : x ^ (s + 1 - 1) = x ^ (s - 1) * x := by
      rw [← rpow_add_one hx.ne']
      ring_nf
    unfold f G
    rw [hm, hh, sub_sq, sq_sqrt hx.le, sq_sqrt hs.le]
    ring
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 ≤ f x
    rw [he hx]
    exact mul_nonneg (mul_nonneg (exp_pos _).le (rpow_pos_of_pos hx _).le) (sq_nonneg _)
  have hp : 0 < ∫ x in Ioi 0, f x := by
    rw [integral_pos_iff_support_of_nonneg_ae hn hi]
    refine lt_of_lt_of_le (b := volume (Ioo s (s+1))) ?_ (measure_mono ?_ |>.trans_eq
      (Measure.restrict_apply' measurableSet_Ioi).symm)
    · rw [volume_Ioo, ENNReal.ofReal_pos]
      linarith
    intro x hx
    have hx₀ := hs.trans hx.1
    refine ⟨?_, hx₀⟩
    rw [Function.mem_support, he hx₀]
    exact mul_ne_zero (mul_pos (exp_pos _) (rpow_pos_of_pos hx₀ _)).ne'
      (pow_ne_zero _ (sub_pos.mpr (sqrt_lt_sqrt hs.le hx.1)).ne')
  unfold f at hp
  rw [integral_sub hadd h₃] at hp
  unfold G at hp
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    ← Gamma_eq_integral hs, ← Gamma_eq_integral (show 0 < s+1 by positivity),
    ← Gamma_eq_integral (show 0 < s+1/2 by positivity), Gamma_add_one hs.ne'] at hp
  apply lt_of_mul_lt_mul_left _ (sqrt_nonneg s)
  rw [← mul_assoc, mul_self_sqrt hs.le]
  linarith

/-- Divide the nonnegative exponential remainder by the population
loss, the square of the local half-monomial z. -/
def remainder (z a : ℝ) := (exp (-(z*a)) - 1 + z*a) / z ^ 2

theorem nonneg (z a : ℝ) : 0 ≤ remainder z a :=
  div_nonneg (by linarith [add_one_le_exp (-(z*a))]) (sq_nonneg _)

private theorem error {z a : ℝ} (hz : 0 < z) (ha : |z * a| ≤ 1) :
    |remainder z a - a ^ 2 / 2| ≤ z * |a| ^ 3 := by
  have h := Real.exp_bound (x := -(z*a)) (by rwa [abs_neg]) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [remainder, div_sub' (by positivity : z ^ 2 ≠ 0), abs_div, abs_of_pos (by positivity :
    0 < z ^ 2), div_le_iff₀ (by positivity), abs_le]
  rw [abs_of_pos hz] at h
  rw [abs_le] at h
  constructor <;> nlinarith [show 0 ≤ z ^ 3 * |a| ^ 3 by positivity]

theorem limit {z a : ℕ → ℝ} {u : ℝ} (hz : Tendsto z atTop (𝓝 0))
    (hp : ∀ n, 0 < z n) (ha : Tendsto a atTop (𝓝 u)) :
    Tendsto (fun n => remainder (z n) (a n)) atTop (𝓝 (u ^ 2 / 2)) := by
  have h₁ := hz.mul (ha.abs.pow 3)
  have h₂ := (hz.mul ha).abs
  rw [zero_mul] at h₁
  rw [zero_mul, abs_zero] at h₂
  have he : Tendsto (fun n => remainder (z n) (a n) - (a n) ^ 2 / 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h₁
    filter_upwards [h₂.eventually_le_const zero_lt_one] with n hn
    exact error (hp n) hn
  simpa only [sub_add_cancel, zero_add] using he.add ((ha.pow 2).div_const 2)

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]

theorem expectation {a : X → ℝ} {z : ℝ} (hz : 0 < z) (hi : Integrable a q)
    (hm : ∫ x, a x ∂q = z) (hg : Integrable (fun x => exp (-(z * a x))) q)
    (hb : (∫ x, exp (-(z * a x)) ∂q) ≤ 1) :
    Integrable (fun x => remainder z (a x)) q ∧ (∫ x, remainder z (a x) ∂q) ≤ 1 := by
  have h₁ : Integrable (fun x => exp (-(z*a x)) - 1) q := hg.sub (integrable_const (1:ℝ))
  have h₂ := hi.const_mul z
  refine ⟨(h₁.add h₂).div_const _, ?_⟩
  simp only [remainder]
  rw [integral_div, integral_add h₁ h₂, integral_sub hg (integrable_const _),
    integral_const_mul, hm, integral_const, probReal_univ, one_smul, div_le_iff₀ (by positivity)]
  nlinarith

omit [IsProbabilityMeasure q] in
/-- A one-sided second-moment bound. Uniform integrability of the
exponential remainders would be needed to argue for equality. -/
theorem second_moment {z : ℕ → ℝ} {a : ℕ → X → ℝ} {b : X → ℝ}
    (hz : Tendsto z atTop (𝓝 0)) (hp : ∀ n, 0 < z n)
    (ha : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    (hb : MemLp b 2 q)
    (h : ∀ n, Integrable (fun x => remainder (z n) (a n x)) q ∧
      (∫ x, remainder (z n) (a n x) ∂q) ≤ 1) :
    (∫ x, b x ^ 2 ∂q) ≤ 2 := by
  let f := fun n x => ENNReal.ofReal (remainder (z n) (a n x))
  have he (x) : ENNReal.ofReal (b x ^ 2 / 2) = liminf (fun n => f n x) atTop :=
    (ENNReal.tendsto_ofReal (limit hz hp (ha x))).liminf_eq.symm
  have hlim := lintegral_liminf_le' (μ := q) (f := f) (u := atTop)
    (fun i => (h i).1.aemeasurable.ennreal_ofReal)
  have h₁ : (∫⁻ x, ENNReal.ofReal (b x ^ 2 / 2) ∂q) ≤ ENNReal.ofReal 1 := by
    simp_rw [he]
    refine hlim.trans (liminf_le_of_frequently_le (Eventually.frequently
      (Eventually.of_forall fun i => ?_)))
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal (h i).1
      (Eventually.of_forall fun x => nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (h i).2
  rw [← ofReal_integral_eq_lintegral_ofReal (hb.integrable_sq.div_const 2)
    (Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (by norm_num)),
    ENNReal.ofReal_le_ofReal_iff zero_le_one, integral_div] at h₁
  linarith

end Likelihood

namespace Basin

variable {X : Type*} [MeasurableSpace X] {q : Measure X} (B : Basin q)

/-- A generalized likelihood-ratio condition. It also allows mass
of the model outside the support of the truth. -/
def RatioBound : Prop :=
  ∀ w ∈ B.W, Integrable (fun x => exp (-logDensityRatio B.p B.w₀ x w)) q ∧
    (∫ x, exp (-logDensityRatio B.p B.w₀ x w) ∂q) ≤ 1

/-- Usual realizability at this reference suffices, with an arbitrary
dominating measure. Densities may vanish away from the support. -/
theorem ratioBound_of_density (μ : Measure X)
    (hq : q = μ.withDensity (fun x => ENNReal.ofReal (B.p B.w₀ x)))
    (h : ∀ w ∈ B.W, (∀ᵐ x ∂μ, 0 ≤ B.p w x) ∧ Integrable (B.p w) μ ∧
      (∫ x, B.p w x ∂μ) ≤ 1) : B.RatioBound := by
  intro w hw
  let r := fun x => B.p w x / B.p B.w₀ x
  have hm (v) : Measurable (B.p v) :=
    B.standing.measurable.comp (measurable_const.prodMk measurable_id)
  have he : (fun x => exp (-logDensityRatio B.p B.w₀ x w)) =ᵐ[q] r := by
    filter_upwards [B.standing.pos] with x hx
    rw [logDensityRatio, exp_neg, exp_log (div_pos (hx _ B.standing.mem) (hx _ hw)), inv_div]
  obtain ⟨hn, hi, hb⟩ := h w hw
  have h₀ := (hm B.w₀).aemeasurable.ennreal_ofReal (μ := μ)
  have hf : ∀ᵐ x ∂μ, ENNReal.ofReal (B.p B.w₀ x) < ⊤ :=
    Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  let g := fun x => (ENNReal.ofReal (B.p B.w₀ x)).toReal • r x
  have hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ B.p w x := by
    filter_upwards [hn, (h _ B.standing.mem).1] with x hx hx'
    unfold g r
    rw [smul_eq_mul, ENNReal.toReal_ofReal hx', norm_eq_abs]
    by_cases h₀' : B.p B.w₀ x = 0
    · simpa [h₀'] using hx
    rw [mul_div_cancel₀ _ h₀', abs_of_nonneg hx]
  have hgi : Integrable g μ :=
    hi.mono' (h₀.ennreal_toReal.smul ((hm w).div (hm _)).aemeasurable).aestronglyMeasurable hg
  rw [integrable_congr he, integral_congr_ae he, hq,
    integrable_withDensity_iff_integrable_smul₀' h₀ hf,
    integral_withDensity_eq_integral_toReal_smul₀ h₀ hf]
  exact ⟨hgi, (integral_mono_ae hgi hi (hg.mono fun x hx => (le_norm_self _).trans hx)).trans hb⟩

namespace Atlas

variable {B} (A : B.Atlas)

private theorem cube_approach {d : ℕ} {b : ℝ} (hb : 0 < b) (v : cube d b) :
    ∃ u : ℕ → cube d b, (∀ n j, 0 < (u n : Fin d → ℝ) j) ∧ Tendsto u atTop (𝓝 v) := by
  let S := {u : cube d b | ∀ j, 0 < (u : Fin d → ℝ) j}
  refine (mem_closure_iff_seq_limit (s := S) (a := v)).mp ?_
  by_contra hv
  exact zero_ne_one (eq_of_eqOn_posCoords hb (isClosed_closure (s := S)).isOpen_compl
    (u := v) (φ := fun _ => (0:ℝ)) (ψ := fun _ => (1:ℝ)) hv continuousAt_const
    continuousAt_const (fun z hz hz' => (hz (subset_closure hz')).elim))

variable [IsProbabilityMeasure q]

/-- In the presence of a likelihood-ratio bound, the normalized
quotient has second moment at most two at every zero of the
monomial, including chart edges. -/
theorem face_moment (h : B.RatioBound) (α : A.R.ι) (v : cube B.d (A.R.b α))
    (hv : A.R.chartMonomial α v = 0) :
    (∫ x, (A.L.a α x v) ^ 2 ∂q) ≤ 2 := by
  obtain ⟨u, hu, ht⟩ := cube_approach (A.R.b_pos α) v
  let z := fun n => A.R.chartMonomial α (u n)
  have hz : Tendsto z atTop (𝓝 0) := hv ▸ ((A.R.chartMonomial α).continuous.tendsto v).comp ht
  have hp : ∀ n, 0 < z n := fun n =>
    Finset.prod_pos (s := Finset.univ) fun j _ => pow_pos (hu n j) (A.R.k α j)
  refine Likelihood.second_moment (a := fun n x => A.L.a α x (u n)) hz hp
    (fun x => ((A.L.a α x).continuous.tendsto v).comp ht) (A.L.memLp α v) ?_
  intro n
  have h₁ := h _ (A.R.g_mapsTo α (u n).2)
  have he : (fun x => exp (-logDensityRatio B.p B.w₀ x (A.R.g α (u n)))) =ᵐ[q]
      fun x => exp (-(z n * A.L.a α x (u n))) := by
    filter_upwards [A.L.factor α] with x hx
    rw [hx (u n)]; rfl
  exact Likelihood.expectation (hp n) ((A.L.memLp α (u n)).integrable (by norm_num))
    (A.L.mean α (u n)) (h₁.1.congr he) ((integral_congr_ae he.symm).le.trans h₁.2)

open Radial

/-- Expected radial factor at unit inverse temperature. The sign
and scale conventions make the variance threshold λ/2. -/
def gain (l : ℝ) := Gamma (l + 1/2) / (2 * Gamma l)

theorem gain_pos {s : ℝ} (hs : 0 < s) : 0 < gain s :=
  div_pos (Gamma_pos_of_pos (by positivity)) (mul_pos (by norm_num) (Gamma_pos_of_pos hs))

theorem gain_strict {s : ℝ} (hs : 0 < s) : (gain s) ^ 2 * 2 < s / 2 := by
  have h₁ : gain s < √s / 2 := by
    rw [gain, div_lt_div_iff₀ (by have := Gamma_pos_of_pos hs; positivity) (by norm_num)]
    linarith only [Likelihood.gamma_strict hs]
  nlinarith [sq_sqrt hs.le, pow_lt_pow_left₀ h₁ (gain_pos hs).le (by decide : (2:ℕ) ≠ 0)]

theorem mass_pos : 0 < projection A.R.toResolutionAtlas 1 := by
  have hp := B.amplitude_pos
  rw [A.amplitude_eq] at hp
  exact pos_of_mul_pos_right hp (Gamma_pos_of_pos B.positive_type.1).le

theorem correction_formula (a : A.R.ChartFunctions) :
    A.correction a = gain B.lam / projection A.R.toResolutionAtlas 1 *
      projection A.R.toResolutionAtlas a := by
  have hp := A.mass_pos
  have hg := Gamma_pos_of_pos B.positive_type.1
  rw [correction_eq, responseCoefficient_apply, A.amplitude_eq, gain]
  field_simp

theorem integrable_square : Integrable (fun x => A.innovation x ^ 2) q := by
  have h := (memLp_two_iff_integrable_sq_norm
    A.measurable_innovation.aestronglyMeasurable).mp A.memLp_innovation
  exact h.mono' (A.measurable_innovation.pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [sq, sq]; exact norm_mul_le _ _)

theorem square_face (α : A.R.ι) (v : Fin B.d → ℝ) :
    (∫ x, A.innovation x ^ 2 ∂q) α (A.R.primaryZero α v) =
      ∫ x, (A.L.a α x (A.R.primaryZero α v)) ^ 2 ∂q := by
  rw [eval_integral A.integrable_square.eval, ContinuousMap.integral_apply
    (A.integrable_square.eval α)]
  have hz : A.R.chartMonomial α (A.R.primaryZero α v) = 0 :=
    A.R.monomial_primaryZero_eq_zero α v
  simp only [Pi.pow_apply, innovation, ContinuousMap.pow_apply, ContinuousMap.sub_apply,
    hz, zero_sub, neg_sq]

/-- The trace-averaged second moment is a bound even in the
misspecified case. Cross-chart correlations need not vanish. -/
theorem variance_trace :
    Var[A.influence; q] ≤ gain B.lam ^ 2 / projection A.R.toResolutionAtlas 1 *
      projection A.R.toResolutionAtlas (∫ x, A.innovation x ^ 2 ∂q) := by
  have hp := A.mass_pos
  rw [variance_of_integral_eq_zero A.measurable_influence.aemeasurable A.mean_influence,
    ← (projection A.R.toResolutionAtlas).integral_comp_comm A.integrable_square,
    ← integral_const_mul]
  refine integral_mono A.memLp_influence.integrable_sq
    (((projection A.R.toResolutionAtlas).integrable_comp A.integrable_square).const_mul _)
    (fun x => ?_)
  rw [influence, correction_formula, mul_pow, div_pow]
  apply le_trans (mul_le_mul_of_nonneg_left
    (projection_sq _ hp (A.innovation x)) (by positivity))
  apply le_of_eq
  field_simp

theorem variance_le {C : ℝ}
    (h : ∀ α v, (∫ x, (A.L.a α x (A.R.primaryZero α v)) ^ 2 ∂q) ≤ C) :
    Var[A.influence; q] ≤ gain B.lam ^ 2 * C := by
  have hp := A.mass_pos
  have ht : projection A.R.toResolutionAtlas (∫ x, A.innovation x ^ 2 ∂q) ≤
      projection A.R.toResolutionAtlas (C • (1 : A.R.ChartFunctions)) := by
    refine projection_mono _ fun α v => ?_
    rw [square_face]
    simpa only [Pi.smul_apply, Pi.one_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one] using h α v
  apply A.variance_trace.trans
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  rw [map_smul, smul_eq_mul]
  field_simp

/-- [Watanabe 2013, Theorem 4], realizable bound with the sharper
explicit Gamma ratio retained. -/
theorem variance_realizable (h : B.RatioBound) :
    Var[A.influence; q] ≤ gain B.lam ^ 2 * 2 ∧ gain B.lam ^ 2 * 2 < B.lam / 2 :=
  ⟨A.variance_le fun α v => A.face_moment h α _ (A.R.monomial_primaryZero_eq_zero α v),
    gain_strict B.positive_type.1⟩

theorem score_variance_lt (h : B.RatioBound)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Xs : ℕ → Ω → X} (hiid : IsIIDSample q Xs P) {n : ℕ} (hn : 0 < n) :
    Var[fun ω => A.score Xs (n, ω); P] < B.lam / 2 := by
  rw [A.variance_score hiid hn]
  exact lt_of_le_of_lt (A.variance_realizable h).1 (A.variance_realizable h).2

end Atlas
end Basin
end Rati.SLT.Phase
