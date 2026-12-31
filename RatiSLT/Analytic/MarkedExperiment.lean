/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MarkedLikelihood

/-!
# A two-scale limit theorem for arbitrary hidden panels

The hypotheses only concern the raw row of the experiment. At cells of
zero baseline probability use the scale N. At ordinary cells use √N.
Joint weak convergence suffices, even with arbitrarily heavy tails and
transient loss of support. A perturbation costing o(1) in total
variation makes the conditional ordinary experiment well-defined.
-/

/-!
## Identifiability at a face of the simplex

The full marked experiment distinguishes exactly the joint law of the
latent intensity vector and the ordinary signal. In particular it sees
dependence even when both marginal laws agree. Evaluate the densities on
the Gaussian support, then sum their generating series with real arguments
near zero. This recovers the moment generating function of a *damped*
joint law. The damping is everywhere positive. The undamped signals can
have arbitrarily heavy tails.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Marks

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Frequencies Local

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Only a real neighborhood of zero is needed, and its radius may
depend on the projection. -/
theorem ext_of_local_mgf (h : ∀ L : StrongDual ℝ E, ∀ᶠ t in 𝓝 (0 : ℝ),
    t ∈ integrableExpSet L μ ∧ t ∈ integrableExpSet L ν ∧ mgf L μ t = mgf L ν t) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  have ha : (0 : ℝ) ∈ interior (integrableExpSet L μ) :=
    mem_interior_iff_mem_nhds.mpr ((h L).mono fun _ ht => ht.1)
  have hb : (0 : ℝ) ∈ interior (integrableExpSet L ν) :=
    mem_interior_iff_mem_nhds.mpr ((h L).mono fun _ ht => ht.2.1)
  let S := interior (integrableExpSet L μ) ∩ interior (integrableExpSet L ν)
  let U := Complex.reLm ⁻¹' S
  have hc : Convex ℝ S :=
    convex_integrableExpSet.interior.inter convex_integrableExpSet.interior
  have hf : ∃ᶠ z : ℂ in 𝓝[≠] 0, complexMGF L μ z = complexMGF L ν z := by
    have hr : ∃ᶠ t : ℝ in 𝓝[≠] 0, complexMGF L μ t = complexMGF L ν t := by
      refine (Eventually.filter_mono nhdsWithin_le_nhds (h L)).frequently.mono ?_
      intro t ht
      rw [complexMGF_ofReal, complexMGF_ofReal, ht.2.2]
    rw [frequently_iff_seq_forall] at hr ⊢
    obtain ⟨x, hx, he⟩ := hr
    refine ⟨fun n => x n, ?_, he⟩
    rw [tendsto_nhdsWithin_iff] at hx ⊢
    exact ⟨by simpa [comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hx.1,
      by simpa using hx.2⟩
  have h₁ : AnalyticOnNhd ℂ (complexMGF L μ) U :=
    analyticOnNhd_complexMGF.mono (fun _ hz => hz.1)
  have h₂ : AnalyticOnNhd ℂ (complexMGF L ν) U :=
    analyticOnNhd_complexMGF.mono (fun _ hz => hz.2)
  have he := h₁.eqOn_of_preconnected_of_frequently_eq h₂
    (hc.linear_preimage Complex.reLm).isPreconnected (z₀ := 0) ⟨ha, hb⟩ hf
    (show Complex.I ∈ U from ⟨ha, hb⟩)
  simpa only [charFunDual_apply, complexMGF, mul_comm Complex.I] using he

end Uniqueness

variable {Y : Type*} [Fintype Y] {p : ProbDist Y ℝ} {k : ℕ}
local notation "H" => (Y → ℝ) × (Y → ℝ)

def damp (p : ProbDist Y ℝ) (a : H) := exp (-total |a.1|) * gaussian p 0 a.2

theorem damp_pos (p : ProbDist Y ℝ) (a : H) : 0 < damp p a :=
  mul_pos (exp_pos _) (exp_pos _)

theorem damp_le (p : ProbDist Y ℝ) (a : H) : damp p a ≤ 1 := by
  have ht : 0 ≤ total |a.1| := Finset.sum_nonneg fun y _ => abs_nonneg _
  have hg : gaussian p 0 a.2 ≤ 1 := by simpa [envelope] using gaussian_bound p 0 a.2
  exact (mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans hg

theorem damp_continuous (p : ProbDist Y ℝ) : Continuous (damp p) := by
  have ha : Continuous (fun a : H => |a.1|) :=
    continuous_pi fun y => ((continuous_apply y).comp continuous_fst).abs
  exact ((continuous_total.comp ha).neg.rexp).mul ((gaussian_at p 0).comp continuous_snd)

def damped (p : ProbDist Y ℝ) (μ : Measure H) :=
  μ.withDensity fun a => ENNReal.ofReal (damp p a)

instance damped_finite (p : ProbDist Y ℝ) (μ : Measure H) [IsFiniteMeasure μ] :
    IsFiniteMeasure (damped p μ) := by
  apply isFiniteMeasure_withDensity_ofReal
  exact ((integrable_const (μ := μ) (1 : ℝ)).mono' (damp_continuous p).aestronglyMeasurable
    (.of_forall fun a => by rw [Real.norm_of_nonneg (damp_pos p a).le]; exact damp_le p a)
    ).hasFiniteIntegral

theorem undamp (p : ProbDist Y ℝ) (μ : Measure H) :
    (damped p μ).withDensity (fun a => (ENNReal.ofReal (damp p a))⁻¹) = μ :=
  withDensity_inv_same (damp_continuous p).measurable.ennreal_ofReal
    (.of_forall fun a => (ENNReal.ofReal_pos.mpr (damp_pos p a)).ne')
    (.of_forall fun _ => ENNReal.ofReal_ne_top)

theorem dual_parts (L : StrongDual ℝ H) :
    ∃ f g : Y → ℝ, ∀ a : H, L a = total (a.1 * f) + total (a.2 * g) := by
  classical
  let F := L.comp (ContinuousLinearMap.inl ℝ (Y → ℝ) (Y → ℝ))
  let G := L.comp (ContinuousLinearMap.inr ℝ (Y → ℝ) (Y → ℝ))
  refine ⟨fun y => F (Pi.single y 1), fun y => G (Pi.single y 1), fun a => ?_⟩
  have he : L a = F a.1 + G a.2 := by
    simp only [F, G, ContinuousLinearMap.comp_apply, ← map_add]
    simp
  rw [he, Gaussian.dual_sum F, Gaussian.dual_sum G]
  rfl

/-- Center the ordinary test so that its argument belongs to the
support of the Gaussian null experiment. -/
def test (p : ProbDist Y ℝ) (g : Y → ℝ) (t : ℝ) (y : Y) :=
  2*t*p y*(g y - total (p.prob * g))

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem test_mem (p : ProbDist Y ℝ) (g : Y → ℝ) (t : ℝ) :
    test p g t ∈ tangent p.toPMF.toMeasure := by
  constructor
  · simp only [test, mul_assoc, mul_sub, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ProbDist.sum_eq_one, one_mul, total, Pi.mul_apply, sub_self]
  intro y hy
  have hz : p y = 0 := by rw [← atom, measureReal_def, hy, ENNReal.toReal_zero]
  simp [test, hz]

theorem test_eval {v : Y → ℝ} (hv : v ∈ tangent p.toPMF.toMeasure) (g : Y → ℝ) (t : ℝ) :
    gaussian p (test p g t) v = gaussian p 0 v * exp (t * total (v * g)) := by
  have he (y) : limitCell (p y) (test p g t y) (v y) =
      limitCell (p y) 0 (v y) + t * (v y * g y - v y * total (p.prob * g)) := by
    by_cases hp : p y = 0
    · have hy := hv.2 y (by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          ProbDist.toPMF_apply, hp, ENNReal.ofReal_zero])
      simp [limitCell, hy]
    unfold limitCell test
    field_simp
    ring
  simp only [gaussian, he, ← exp_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hv.1, zero_mul, sub_zero, Pi.zero_apply,
    total, Pi.mul_apply]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem word_product_sum (a f : Y → ℝ) (k : ℕ) :
    ∑ u : Fin k → Y, word f u * word a u = (total (a * f))^k := by
  rw [← sum_word]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [word, Pi.mul_apply, Finset.prod_mul_distrib, mul_comm]

def truncation (p : ProbDist Y ℝ) (f z : Y → ℝ) (n : ℕ) (a : H) :=
  ∑ k ∈ Finset.range n, ∑ u : Fin k → Y, word f u * kernel p u z a

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem truncation_bound (p : ProbDist Y ℝ) {f : Y → ℝ} (hf : ∀ y, |f y| ≤ 1)
    (z : Y → ℝ) (n : ℕ) (a : H) : ‖truncation p f z n a‖ ≤ exp (envelope p z) := by
  have hw {k : ℕ} (u : Fin k → Y) : |word f u| ≤ 1 := by
    rw [word, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => hf _
  have hsum := poisson_sum |a.1|
  have hp (k : ℕ) := Finset.sum_nonneg (s := Finset.univ) (fun u : Fin k → Y =>
    fun _ => (weight_mem a.1 u).1)
  have ht : (∑ k ∈ Finset.range n, ∑ u : Fin k → Y, weight a.1 u) ≤ 1 :=
    (hsum.summable.sum_le_tsum _ (fun k _ => hp k)).trans_eq hsum.tsum_eq
  have hg : 0 ≤ gaussian p z a.2 := (exp_pos _).le
  rw [truncation, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ ((mul_le_of_le_one_left hg ht).trans (gaussian_bound p z a.2))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [abs_mul, abs_of_nonneg (kernel_bound p u z a).1]
  exact mul_le_of_le_one_left (kernel_bound p u z a).1 (hw u)

theorem truncation_limit {a : H} (ha : 0 ≤ a.1) (hv : a.2 ∈ tangent p.toPMF.toMeasure)
    (f g : Y → ℝ) (t : ℝ) :
    Tendsto (fun n => truncation p (t • f) (test p g t) n a) atTop
      (𝓝 (damp p a * exp (t * (total (a.1 * f) + total (a.2 * g))))) := by
  let C := exp (-total a.1) * gaussian p (test p g t) a.2
  have he (k : ℕ) :
      (∑ u : Fin k → Y, word (t • f) u * kernel p u (test p g t) a) =
      C * ((t * total (a.1 * f))^k / k.factorial) := by
    have ht : t * total (a.1 * f) = total (a.1 * (t • f)) := by
      simp only [total, Finset.mul_sum, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [ht, ← word_product_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [kernel, weight, abs_of_nonneg ha, poisson]
    dsimp [C]
    ring
  have hh := (NormedSpace.expSeries_div_hasSum_exp (t * total (a.1 * f))).mul_left C
  rw [← exp_eq_exp_ℝ] at hh
  simp only [truncation, he]
  convert hh.tendsto_sum_nat using 2
  simp only [C, damp, abs_of_nonneg ha, test_eval hv, mul_add, exp_add]
  ring

variable {μ ν : Measure ((Y → ℝ) × (Y → ℝ))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem kernel_integrable (μ : Measure H) [IsFiniteMeasure μ] (p : ProbDist Y ℝ)
    (u : Fin k → Y) (z : Y → ℝ) : Integrable (kernel p u z) μ :=
  (integrable_const (exp (envelope p z))).mono' (kernel_at p u z).aestronglyMeasurable
    (.of_forall fun a => by
      rw [Real.norm_of_nonneg (kernel_bound p u z a).1]
      exact (kernel_bound p u z a).2)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem integral_truncation (μ : Measure H) [IsFiniteMeasure μ] (p : ProbDist Y ℝ)
    (f z : Y → ℝ) (n : ℕ) :
    ∫ a, truncation p f z n a ∂μ =
      ∑ k ∈ Finset.range n, ∑ u : Fin k → Y, word f u * ∫ a, kernel p u z a ∂μ := by
  have hi (k : ℕ) (u : Fin k → Y) := (kernel_integrable μ p u z).const_mul (word f u)
  unfold truncation
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun u _ => hi k u))]
  exact Finset.sum_congr rfl fun k _ => by
    rw [integral_finsetSum _ (fun u _ => hi k u)]
    simp_rw [integral_const_mul]

def Feasible (p : ProbDist Y ℝ) (μ : Measure H) : Prop :=
  ∀ᵐ a ∂μ, 0 ≤ a.1 ∧ a.2 ∈ tangent p.toPMF.toMeasure

theorem transform (ha : Feasible p μ) {L : StrongDual ℝ H} {f g : Y → ℝ}
    (hL : ∀ a : H, L a = total (a.1 * f) + total (a.2 * g))
    {t : ℝ} (ht : ∀ y, |(t • f) y| ≤ 1) :
    t ∈ integrableExpSet L (damped p μ) ∧
    Tendsto (fun n => ∫ a, truncation p (t • f) (test p g t) n a ∂μ)
      atTop (𝓝 (mgf L (damped p μ) t)) := by
  let c := exp (envelope p (test p g t))
  have hm := (damp_continuous p).measurable.ennreal_ofReal
  have htop : ∀ᵐ a ∂μ, ENNReal.ofReal (damp p a) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hlim : ∀ᵐ a ∂μ, Tendsto (fun n => truncation p (t • f) (test p g t) n a) atTop
      (𝓝 (damp p a * exp (t * L a))) := by
    filter_upwards [ha] with a ha
    rw [hL]
    exact truncation_limit ha.1 ha.2 f g t
  have hd (n : ℕ) (a : H) : ‖truncation p (t • f) (test p g t) n a‖ ≤ c :=
    truncation_bound p ht _ _ _
  constructor
  · change Integrable (fun a => exp (t * L a)) (damped p μ)
    rw [damped, integrable_withDensity_iff_integrable_smul' hm htop]
    simp only [ENNReal.toReal_ofReal (damp_pos p _).le, smul_eq_mul]
    refine (integrable_const c).mono' ((damp_continuous p).mul
      (continuous_const.mul L.continuous).rexp).aestronglyMeasurable ?_
    exact hlim.mono fun a h => le_of_tendsto h.norm (.of_forall fun n => hd n a)
  rw [mgf, damped, integral_withDensity_eq_integral_toReal_smul hm htop]
  simp only [ENNReal.toReal_ofReal (damp_pos p _).le, smul_eq_mul]
  refine tendsto_integral_of_dominated_convergence (fun _ => c) (fun n => ?_)
    (integrable_const _) (fun n => .of_forall (hd n)) hlim
  have hi (k : ℕ) (u : Fin k → Y) :=
    (kernel_integrable μ p u (test p g t)).const_mul (word (t • f) u)
  exact (integrable_finsetSum (Finset.range n)
    (fun k _ => integrable_finsetSum Finset.univ (fun u _ => hi k u))).aestronglyMeasurable

/-- The joint mixing measure is determined by the marked densities
restricted to the tangent space. -/
theorem kernel_ext (ha : Feasible p μ) (hb : Feasible p ν) (he : ∀ k (u : Fin k → Y),
    ∀ z ∈ tangent p.toPMF.toMeasure, ∫ a, kernel p u z a ∂μ = ∫ a, kernel p u z a ∂ν) :
    μ = ν := by
  suffices h : damped p μ = damped p ν by rw [← undamp p μ, h, undamp]
  apply ext_of_local_mgf
  intro L
  obtain ⟨f, g, hL⟩ := dual_parts L
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y, |(t • f) y| ≤ 1 := by
    refine eventually_all.mpr fun y => ?_
    exact ((continuous_id.mul (continuous_const (y := f y))).abs.tendsto 0
      ).eventually_le_const (by simp)
  filter_upwards [ht] with t ht
  obtain ⟨ia, ta⟩ := transform ha hL ht
  obtain ⟨ib, tb⟩ := transform hb hL ht
  refine ⟨ia, ib, tendsto_nhds_unique_of_eventuallyEq ta tb (.of_forall fun n => ?_)⟩
  dsimp only
  rw [integral_truncation, integral_truncation]
  simp_rw [he _ _ _ (test_mem p g t)]

variable {Ω Ω' α : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {R : Measure α} [IsProbabilityMeasure R] {Z : α → Y → ℝ}
  {D O : ℕ → Source P Y} {N : ℕ → ℕ} {U V : Ω' → Y → ℝ}

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem Law.intensity_nonneg (h : Law D O p N Q U V) : ∀ᵐ ω ∂Q, 0 ≤ U ω := by
  let S := Ici (0 : Y → ℝ)
  have hs : IsClosed S := isClosed_Ici
  have ha (n : ℕ) : P.map (intensity p (N n) (D n)) Sᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable (h.marks.forall_aemeasurable n)
      hs.isOpen_compl.measurableSet]
    suffices ∀ᵐ ω ∂P, intensity p (N n) (D n) ω ∈ S from this
    exact .of_forall fun ω => smul_nonneg (Nat.cast_nonneg _) (rare_nonneg _ _)
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.marks.tendsto hs.isOpen_compl
  change Q.map U Sᶜ ≤ liminf (fun n => P.map (intensity p (N n) (D n)) Sᶜ) atTop at hu
  simp only [ha, liminf_const, nonpos_iff_eq_zero] at hu
  rw [Measure.map_apply_of_aemeasurable h.marks.aemeasurable_limit
    hs.isOpen_compl.measurableSet] at hu
  exact hu

theorem Law.feasible (h : Law D O p N Q U V) :
    Feasible p (Q.map (fun ω => (U ω, V ω))) := by
  have hs : IsClosed (tangent p.toPMF.toMeasure) := by
    obtain ⟨_, _, _, _, _, g⟩ := null p
    rw [← g.support]
    exact Measure.isClosed_support
  exact (ae_map_iff h.limit.aemeasurable_limit
    ((isClosed_le continuous_const continuous_fst).inter
      (hs.preimage continuous_snd)).measurableSet).mpr
        (h.intensity_nonneg.and h.background.tangent_ae)

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem Law.density_continuous (h : Law D O p N Q U V) (u : Fin k → Y) :
    Continuous (density p Q U V u) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let c := exp (envelope p z) + 1
  have ht := ((envelope_continuous p).tendsto z).rexp.eventually_lt_const
    (show exp (envelope p z) < c from lt_add_one _)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => c)
    (.of_forall fun x => ((kernel_at p u x).measurable.comp_aemeasurable
      h.limit.aemeasurable_limit).aestronglyMeasurable)
    ?_ (integrable_const c) (.of_forall fun ω => ?_)
  · filter_upwards [ht] with x hx
    exact .of_forall fun ω => by
      rw [Real.norm_of_nonneg (kernel_bound _ _ _ _).1]
      exact (kernel_bound _ _ _ _).2.trans hx.le
  exact ((kernel_continuous p u).comp
    (continuous_id.prodMk (continuous_const (y := (U ω, V ω))))).tendsto z

variable {Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
  {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {Q₂ : Measure Ω₃} [IsProbabilityMeasure Q₂]
  {U₂ V₂ : Ω₃ → Y → ℝ} {D₂ O₂ : ℕ → Source P₂ Y}

theorem density_eq_iff (g : Null p R Z) (h : Law D O p N Q U V)
    (h₂ : Law D₂ O₂ p N Q₂ U₂ V₂) :
    (∀ k (u : Fin k → Y), (density p Q U V u ∘ Z) =ᵐ[R] density p Q₂ U₂ V₂ u ∘ Z) ↔
      Q.map (fun ω => (U ω, V ω)) = Q₂.map (fun ω => (U₂ ω, V₂ ω)) := by
  have hi (k) (u : Fin k → Y) (z) := (kernel_at p u z).aestronglyMeasurable
    (μ := Q.map (fun ω => (U ω, V ω)))
  have hj (k) (u : Fin k → Y) (z) := (kernel_at p u z).aestronglyMeasurable
    (μ := Q₂.map (fun ω => (U₂ ω, V₂ ω)))
  constructor
  · intro he
    apply kernel_ext h.feasible h₂.feasible
    intro k u z hz
    rw [integral_map h.limit.aemeasurable_limit (hi k u z),
      integral_map h₂.limit.aemeasurable_limit (hj k u z)]
    have hc := isClosed_eq (h.density_continuous u) (h₂.density_continuous u)
    rw [← g.support] at hz
    exact Measure.support_subset_of_isClosed hc
      ((ae_map_iff g.limit.aemeasurable_limit hc.measurableSet).mpr (he k u)) hz
  intro he k u
  refine .of_forall fun x => ?_
  simp only [comp_apply, density]
  rw [← integral_map h.limit.aemeasurable_limit (hi k u (Z x)),
    ← integral_map h₂.limit.aemeasurable_limit (hj k u (Z x)), he]

/-- Vanishing total variation at the mixed scale is equivalent to
equality of the full joint law, including dependence. -/
theorem identifies {I : Type*} [Finite I] {T S : I → Type*}
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (S i)]
    {M : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (M i)]
    {P : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (P i)]
    {A B : ∀ i, T i → Y → ℝ} {D O : ∀ i, ℕ → Source (P i) Y}
    (h : ∀ i, Law (D i) (O i) p N (M i) (A i) (B i)) (i j : I) :
    Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n)) atTop
      (𝓝 0) ↔ (M i).map (fun ω => (A i ω, B i ω)) = (M j).map (fun ω => (A j ω, B j ω)) := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨_, _, _, _, _, g⟩ := null p
  exact (invisible_iff g h i j).trans (density_eq_iff g (h i) (h j))

end Rati.SLT.Phase.Panel.Marks
end

/-! ## Raw panel scaling without support restrictions -/

noncomputable section
namespace Rati.SLT.Phase.Panel.Marks

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Local

variable {Ω Ω' Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  [Fintype Y] {p q : ProbDist Y ℝ} {m : ℕ}
  {D : ℕ → Source P Y} {N : ℕ → ℕ} {U V : Ω' → Y → ℝ}

/-- Unconditional local scaling, including the boundary of the simplex.
No lower bounds on the finite rows. -/
structure Scaling (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (Q : Measure Ω') [IsProbabilityMeasure Q] (U V : Ω' → Y → ℝ) : Prop where
  grows : Tendsto N atTop atTop
  limit : TendstoInDistribution (parameters D D p N) atTop (fun ω => (U ω, V ω)) (fun _ => P) Q

namespace Scaling

def amount (m : ℕ) := ((m:ℝ) + 2)⁻¹ ^ 2

theorem pos (m : ℕ) : 0 < amount m := by unfold amount; positivity

theorem small (m : ℕ) : amount m < 1 := by
  unfold amount
  rw [inv_pow]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith [(Nat.cast_nonneg (α := ℝ) m)])
    (by decide))

theorem negligible (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (N n : ℝ) * amount (N n)) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
  refine squeeze_zero (fun _ => mul_nonneg (Nat.cast_nonneg _) (pos _).le) (fun n => ?_)
    (tendsto_atTop_add_const_right _ 2 ht).inv_tendsto_atTop
  simp only [comp_apply, amount, Pi.inv_apply]
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < ((N n:ℝ) + 2)^2),
    sq, inv_mul_cancel_left₀ (by positivity)]
  exact le_add_of_nonneg_right (by norm_num)

/-- Smooth a finite row toward its limiting value. -/
def smooth (p q : ProbDist Y ℝ) (m : ℕ) :=
  ProbDist.mix (amount m) (pos m).le (small m).le q p

theorem smooth_rare (p q : ProbDist Y ℝ) (m : ℕ) :
    rare p (smooth p q m) = (1 - amount m) • rare p q := by
  funext y
  by_cases hy : p y = 0 <;> simp [rare, hy, smooth, ProbDist.mix_apply]

theorem ordinary_total (p q : ProbDist Y ℝ) :
    total (ordinary p q) = 1 - total (rare p q) := by
  rw [eq_sub_iff_add_eq, add_comm, total, total, ← Finset.sum_add_distrib]
  change ∑ y, (rare p q + ordinary p q) y = 1
  rw [split, q.sum_eq_one]

theorem smooth_total (p q : ProbDist Y ℝ) (m : ℕ) :
    total (rare p (smooth p q m)) = (1 - amount m) * total (rare p q) := by
  simp only [smooth_rare, total, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem denominator (p q : ProbDist Y ℝ) (m : ℕ) :
    0 < 1 - total (rare p (smooth p q m)) := by
  rw [smooth_total]
  have ht := mul_le_of_le_one_right (sub_nonneg.mpr (small m).le) (rare_le_one p q)
  linarith only [ht, pos m]

def conditional (p q : ProbDist Y ℝ) (m : ℕ) : ProbDist Y ℝ where
  prob y := ordinary p (smooth p q m) y / (1 - total (rare p (smooth p q m)))
  nonneg y := div_nonneg (ite_nonneg le_rfl ((smooth p q m).nonneg _)) (denominator p q m).le
  sum_eq_one := by
    rw [← Finset.sum_div, ← total, ordinary_total, div_self (denominator p q m).ne']

theorem same (p q : ProbDist Y ℝ) (m : ℕ) : Same p (conditional p q m) := by
  intro y
  by_cases hy : p y = 0
  · simp [conditional, ordinary, hy]
  have hp := (p.nonneg y).lt_of_ne (Ne.symm hy)
  have hq := mul_nonneg (sub_nonneg.mpr (small m).le) (q.nonneg y)
  have ht : 0 < conditional p q m y := by
    apply div_pos _ (denominator p q m)
    simp only [ordinary, hy, ite_false, smooth, ProbDist.mix_apply]
    exact add_pos_of_nonneg_of_pos hq (mul_pos (pos m) hp)
  exact iff_of_false hy ht.ne'

theorem conditional_eq (p q : ProbDist Y ℝ) (m : ℕ) :
    ordinary p (smooth p q m) =
      (1 - total (rare p (smooth p q m))) • (conditional p q m).prob := by
  ext y
  exact (mul_div_cancel₀ _ (denominator p q m).ne').symm

def perturb (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (n : ℕ) : Source P Y where
  row ω := smooth p ((D n).row ω) (N n)
  measurable y := ((D n).measurable y).const_mul _ |>.add aemeasurable_const

def background (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (n : ℕ) : Source P Y where
  row ω := conditional p ((D n).row ω) (N n)
  measurable y := by
    let A := perturb D p N n
    have hm (y : Y) : AEMeasurable (fun ω => rare p (A.row ω) y) P := by
      by_cases he : p y = 0
      · simpa only [rare, he, ite_true] using A.measurable y
      simp only [rare, he, ite_false]
      exact aemeasurable_const
    have ho : AEMeasurable (fun ω => ordinary p (A.row ω) y) P := by
      by_cases he : p y = 0
      · simp only [ordinary, he, ite_true]
        exact aemeasurable_const
      simpa only [ordinary, he, ite_false] using A.measurable y
    exact ho.div (aemeasurable_const.sub (Finset.aemeasurable_fun_sum _
      (fun i _ => hm i)))

theorem perturb_tv (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => tvDist (observations D N n) (observations (perturb D p N) N n))
      atTop (𝓝 0) := by
  have hz := ((negligible hN).const_mul 2).comp (horizon (P := P))
  rw [mul_zero] at hz
  apply invisible
  refine squeeze_zero (fun x => mul_nonneg (Nat.cast_nonneg _)
    (ProbDist.hellingerSq_nonneg _ _)) (fun x => ?_) hz
  let q := (D x.1).row x.2
  let m := N x.1
  have ht : 1 - amount m ≤ bhattacharyya q (smooth p q m) :=
    ProbDist.affinity_lower (r := q)
      (fun y => mul_le_of_le_one_left (q.nonneg y) (sub_le_self _ (pos m).le))
      (fun y => le_add_of_nonneg_right (mul_nonneg (pos m).le (p.nonneg y))) (sub_pos.mpr (small m))
  change m * q.hellingerSq (smooth p q m) ≤ 2 * (m * amount m)
  rw [mul_left_comm, ProbDist.hellingerSq]
  exact mul_le_mul_of_nonneg_left (by linarith only [ht]) (Nat.cast_nonneg _)

theorem mark_diff (p q : ProbDist Y ℝ) (m : ℕ) (y : Y) :
    |m * rare p (smooth p q m) y - m * rare p q y| ≤ m * amount m := by
  have ht : rare p q y ≤ 1 := by
    unfold rare
    split
    · exact q.le_one y
    exact zero_le_one
  rw [smooth_rare, Pi.smul_apply, smul_eq_mul, show
    m * ((1 - amount m) * rare p q y) - m * rare p q y =
      -(m * amount m * rare p q y) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos m).le) (rare_nonneg _ _ y))]
  exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (pos _).le) ht

theorem row_diff (p q : ProbDist Y ℝ) (m : ℕ) (y : Y) :
    |conditional p q m y - q y| ≤ total (rare p q) + amount m := by
  let a := rare p (smooth p q m)
  let b := conditional p q m
  have ha : 0 ≤ a := rare_nonneg _ _
  have ht : 0 ≤ total a := Finset.sum_nonneg fun i _ => ha i
  have hl : total a ≤ total (rare p q) := by
    rw [show total a = _ from smooth_total p q m]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => rare_nonneg p q i)
      (sub_le_self _ (pos m).le)
  have he : a y + (1 - total a) * b y = smooth p q m y := by
    have h := split p (smooth p q m)
    rw [conditional_eq] at h
    exact congrFun h y
  refine (abs_sub_le _ (smooth p q m y) _).trans (add_le_add (le_trans ?_ hl) ?_)
  · change |b y - _| ≤ _
    have hub := mul_le_of_le_one_right ht (b.le_one y)
    have hlb := mul_nonneg ht (b.nonneg y)
    have hy : a y ≤ total a := Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ y)
    have hn : 0 ≤ a y := ha y
    rw [abs_le]
    constructor <;> linarith only [he, hy, hn, hub, hlb]
  simp only [smooth, ProbDist.mix_apply]
  rw [show (1 - amount m) * q y + amount m * p y - q y =
    amount m * (p y - q y) by ring, abs_mul, abs_of_pos (pos _)]
  exact mul_le_of_le_one_right (pos _).le (abs_le.mpr
    ⟨by linarith [p.nonneg y, q.le_one y], by linarith [q.nonneg y, p.le_one y]⟩)

/-- The total missing mass at the square-root scale vanishes even for
an unbounded random intensity. -/
theorem background_error (h : Scaling D p N Q U V) :
    Tendsto (fun x : ℕ × Ω =>
      √(N x.1) * (total (rare p ((D x.1).row x.2)) + amount (N x.1)))
      (inProbability P) (𝓝 0) := by
  let F (x : ℕ × Ω) := total (intensity p (N x.1) (D x.1) x.2)
  have ht : Tight P F := Tight.of_law (Q := Q) (Z := fun ω => total (U ω))
    (h.limit.continuous_comp (g := fun a : (Y → ℝ) × (Y → ℝ) => total a.1)
      (continuous_total.comp continuous_fst))
  have hn : Tendsto (fun x : ℕ × Ω => (N x.1 : ℝ)) (inProbability P) atTop :=
    tendsto_natCast_atTop_atTop.comp (h.grows.comp horizon)
  have hs := (tendsto_sqrt_atTop.comp hn).inv_tendsto_atTop
  have hh := (ht.mul_vanishing hs).add (((negligible h.grows).comp horizon).mul hs)
  rw [zero_mul, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with x hx
  have hp := sqrt_pos_of_pos hx
  simp only [F, total, intensity, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum, comp_apply, Pi.inv_apply]
  field_simp
  rw [sq_sqrt hx.le]

theorem law (h : Scaling D p N Q U V) :
    Law (perturb D p N) (background D p N) p N Q U V := by
  refine ⟨h.grows, .of_forall fun _ => .of_forall fun _ => same _ _ _,
    .of_forall fun _ => .of_forall fun _ => conditional_eq .., ?_⟩
  let R := parameters (perturb D p N) (background D p N) p N
  let S := parameters D D p N
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h.limit ?_ ?_
  · refine (tendsto_inProbability_iff (f := fun x => R x.1 x.2 - S x.1 x.2) (a := 0)).mp ?_
    rw [nhds_prod_eq, Filter.tendsto_prod_iff']
    refine ⟨tendsto_pi_nhds.mpr fun y => ?_, tendsto_pi_nhds.mpr fun y => ?_⟩
    · refine squeeze_zero_norm' (.of_forall fun x => ?_) ((negligible h.grows).comp horizon)
      rw [Real.norm_eq_abs]
      exact mark_diff p ((D x.1).row x.2) _ _
    refine squeeze_zero_norm' (.of_forall fun x => ?_) h.background_error
    change ‖√(N x.1) * (conditional p ((D x.1).row x.2) (N x.1) y - p y) -
      √(N x.1) * ((D x.1).row x.2 y - p y)‖ ≤ _
    rw [Real.norm_eq_abs, ← mul_sub, sub_sub_sub_cancel_right, abs_mul,
      abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (row_diff ..) (sqrt_nonneg _)
  intro n
  exact (intensity_measurable _ _ _).prodMk (AEMeasurable.of_eval fun y =>
    (((background D p N n).measurable y).sub_const (p y)).const_mul _)

variable {I α : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R] {Z : α → Y → ℝ}
  {T S : I → Type*} [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (S i)]
  {M : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (M i)]
  {P : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (P i)]
  {A B : ∀ i, T i → Y → ℝ} {D : ∀ i, ℕ → Source (P i) Y}
  [Nonempty I] (g : Null p R Z) (h : ∀ i, Scaling (D i) p N (M i) (A i) (B i))

include g h

/-- All continuous homogeneous column statistics converge, without
regularity assumptions on the latent rows beyond the weak limit. -/
theorem column_limit [Finite I] {f : (I → ℝ) → ℝ} (hf : Continuous f) (hh : Homogeneous f) :
    Tendsto (fun n => ∑ w, f (fun i => experiment D N n i w)) atTop
      (𝓝 (Marks.evaluate p M A B R Z f)) :=
  hh.transfer (W := fun n => Fin (N n) → Y) (D := experiment D N)
    (E := experiment (fun i => perturb (D i) p N) N) hf
    (fun i => perturb_tv (D i) p (h i).grows)
    (Marks.column_limit g (fun i => (h i).law) hf hh)

theorem values [Fintype I] :
    Channel.ValueLimit (experiment D N) atTop (Marks.profile p M A B R Z) := by
  intro s
  simp only [Channel.Menu.value, Channel.optimum_sum]
  exact column_limit g h (reward_continuous s.utility) (reward_homogeneous s.utility)

theorem information_limit [Fintype I] (prior : ProbDist I ℝ) :
    Tendsto (fun n => mutualInfo prior (experiment D N n)) atTop
      (𝓝 (entropy prior - Marks.evaluate p M A B R Z (uncertainty prior))) := by
  have hc : Continuous (uncertainty prior) := by unfold uncertainty entropyMass; fun_prop
  simp only [mutualInfo, uncertainty_sum]
  exact (column_limit g h hc (uncertainty_scale prior)).const_sub (entropy prior)

theorem risks [Finite I] (i j : I) :
    Channel.TwoState.RiskLimit (binary D N i j) atTop (risk p M A B R Z i j) := by
  intro t _
  have hh : Homogeneous (fun v : I → ℝ => min (v i * t) (v j * (1-t))) := by
    intro c hc v _
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_min_of_nonneg _ _ hc]
  exact column_limit g h (by fun_prop) hh

theorem overlap [Finite I] (i j : I) :
    Tendsto (fun n => 1 - tvDist (observations (D i) N n) (observations (D j) N n))
      atTop (𝓝 (Marks.evaluate p M A B R Z (fun v => min (v i) (v j)))) := by
  have hh : Homogeneous (fun v : I → ℝ => min (v i) (v j)) := by
    intro c hc v _
    exact (mul_min_of_nonneg _ _ hc).symm
  refine (column_limit g h (by fun_prop) hh).congr fun n => ?_
  exact sum_min_eq_one_sub_tvDist _ _

omit g [Nonempty I] in
/-- The experiment separates all distinct joint laws partially, and
none completely. -/
theorem variation [Finite I] (i j : I) :
    ∃ d ∈ Ico (0:ℝ) 1,
      Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n)) atTop (𝓝 d) ∧
      (d = 0 ↔ (M i).map (fun ω => (A i ω, B i ω)) = (M j).map (fun ω => (A j ω, B j ω))) := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨_, _, _, _, _, g⟩ := null p
  have hl := (overlap g h i j).const_sub 1
  have hc := (overlap_limit g (fun i => (h i).law) i j).const_sub 1
  simp only [sub_sub_cancel] at hl hc
  refine ⟨_, ⟨ge_of_tendsto hl (.of_forall fun n => tvDist_nonneg _ _),
    sub_lt_self _ (overlap_pos g (fun i => (h i).law) i j)⟩, hl, ?_⟩
  rw [← identifies (fun i => (h i).law)]
  exact ⟨fun he => he ▸ hc, tendsto_nhds_unique hc⟩

end Scaling
end Rati.SLT.Phase.Panel.Marks
