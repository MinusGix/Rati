/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.TerminalOrder

/-!
# Analyticity along rotations of the empirical field

Extend the two scalar transforms needed for the local free energy
and its derivative to the complex angle plane. The exponent is a
linear combination of two real variables with all exponential moments.
This gives an integrable local bound for the complex derivative.
Consequently any signed contrast of terminal free energies or of
limiting training losses is analytic along field rotations.

The result is useful even on infinite-dimensional degenerate Gaussian
supports. No smoothness of the field as a function of the chart
coordinate is used.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory ProbabilityTheory Real Set

namespace Rotation

def phase (a b : ℝ) (z : ℂ) := Complex.cos z * a + Complex.sin z * b

def tangent (a b : ℝ) (z : ℂ) := -Complex.sin z * a + Complex.cos z * b

theorem phase_derivative (a b : ℝ) (z : ℂ) :
    HasDerivAt (phase a b) (tangent a b z) z :=
  ((Complex.hasDerivAt_cos z).mul_const _).add ((Complex.hasDerivAt_sin z).mul_const _)

theorem phase_bound (a b : ℝ) {z : ℂ} {K : ℝ} (hc : ‖Complex.cos z‖ ≤ K)
    (hs : ‖Complex.sin z‖ ≤ K) :
    ‖phase a b z‖ ≤ K*(|a|+|b|) ∧ ‖tangent a b z‖ ≤ K*(|a|+|b|) := by
  rw [phase, tangent, mul_add]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : Ω → ℝ}

theorem integrable_envelope (ha : Measurable A) (hb : Measurable B)
    (hi : ∀ t, Integrable (fun p => exp (t * A p)) P)
    (hj : ∀ t, Integrable (fun p => exp (t * B p)) P)
    (m : ℝ) (hm : 0 ≤ m) :
    Integrable (fun p => exp (m * (|A p| + |B p|))) P := by
  have hx := integrable_exp_mul_abs (hi (2*m)) (hi _)
  have hy := integrable_exp_mul_abs (hj (2*m)) (hj _)
  refine (hx.add hy).mono' (by fun_prop) (.of_forall fun p => ?_)
  simp only [Real.norm_eq_abs, abs_of_pos (exp_pos _), Pi.add_apply]
  rcases le_total |A p| |B p| with h | h
  · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by nlinarith))
  exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le

/-- A common exponential envelope covers both the transform and
the insertion of the phase into the same transform. -/
theorem entire (ha : Measurable A) (hb : Measurable B)
    (hi : ∀ t, Integrable (fun p => exp (t * A p)) P)
    (hj : ∀ t, Integrable (fun p => exp (t * B p)) P)
    {f g : ℂ → ℂ} (hd : ∀ z, HasDerivAt f (g z) z) (hg : Measurable g)
    (hf : ∀ z, ‖f z‖ ≤ exp (2 * ‖z‖)) (h' : ∀ z, ‖g z‖ ≤ exp (2 * ‖z‖)) :
    Differentiable ℂ (fun z => ∫ p, f (phase (A p) (B p) z) ∂P) := by
  intro z
  let K := ‖Complex.cos z‖ + ‖Complex.sin z‖ + 1
  have hp : 0 < K := by unfold K; positivity
  let s := {w : ℂ | ‖Complex.cos w‖ ≤ K ∧ ‖Complex.sin w‖ ≤ K}
  have hs : s ∈ 𝓝 z := by
    have h₁ : ‖Complex.cos z‖ < K := by unfold K; linarith [norm_nonneg (Complex.sin z)]
    have h₂ : ‖Complex.sin z‖ < K := by unfold K; linarith [norm_nonneg (Complex.cos z)]
    exact inter_mem (Complex.continuous_cos.norm.continuousAt.eventually (ge_mem_nhds h₁))
      (Complex.continuous_sin.norm.continuousAt.eventually (ge_mem_nhds h₂))
  have hv : Measurable f :=
    (continuous_iff_continuousAt.mpr fun w => (hd w).continuousAt).measurable
  let F (w : ℂ) (p : Ω) := f (phase (A p) (B p) w)
  let G (w : ℂ) (p : Ω) := g (phase (A p) (B p) w) * tangent (A p) (B p) w
  have hm (w : ℂ) : Measurable (F w) := by unfold F phase; fun_prop
  have hm' (w : ℂ) : Measurable (G w) := by unfold G phase tangent; fun_prop
  have h₀ : Integrable (F z) P := by
    refine (integrable_envelope ha hb hi hj (2*K) (by positivity)).mono'
      (hm z).aestronglyMeasurable (.of_forall fun p => ?_)
    obtain ⟨hc, hs'⟩ := (mem_of_mem_nhds hs : z ∈ s)
    refine (hf _).trans (exp_le_exp.mpr ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (phase_bound _ _ hc hs').1 (by norm_num)
  have h₁ : ∀ᵐ p ∂P, ∀ w ∈ s, ‖G w p‖ ≤ exp (3*K * (|A p|+|B p|)) := by
    refine .of_forall fun p w hw => ?_
    obtain ⟨hv, ht⟩ := phase_bound (A p) (B p) hw.1 hw.2
    unfold G
    rw [norm_mul]
    refine (mul_le_mul (h' _) (ht.trans (by linarith [add_one_le_exp (K*(|A p|+|B p|))] :
      K * (|A p|+|B p|) ≤ exp (K*(|A p|+|B p|)))) (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    linarith
  have h₂ : ∀ᵐ p ∂P, ∀ w ∈ s, HasDerivAt (F · p) (G w p) w :=
    .of_forall fun p w _ => (hd _).comp w (phase_derivative _ _ w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (.of_forall fun w => (hm w).aestronglyMeasurable) h₀ (hm' z).aestronglyMeasurable h₁
    (integrable_envelope ha hb hi hj (3*K) (by positivity)) h₂).2.differentiableAt

def realPhase (A B : Ω → ℝ) (s : ℝ) (p : Ω) := cos s * A p + sin s * B p

theorem analytic_integral (ha : Measurable A) (hb : Measurable B)
    (hi : ∀ t, Integrable (fun p => exp (t * A p)) P)
    (hj : ∀ t, Integrable (fun p => exp (t * B p)) P)
    {f g : ℂ → ℂ} (hd : ∀ z, HasDerivAt f (g z) z) (hg : Measurable g)
    (hf : ∀ z, ‖f z‖ ≤ exp (2 * ‖z‖)) (h' : ∀ z, ‖g z‖ ≤ exp (2 * ‖z‖))
    {r : ℝ → ℝ} (hr : ∀ a : ℝ, f a = (r a : ℂ)) (s : ℝ) :
    AnalyticAt ℝ (fun t => ∫ p, r (realPhase A B t p) ∂P) s := by
  have he (t : ℝ) : (∫ p, f (phase (A p) (B p) (t : ℂ)) ∂P) =
      Complex.ofReal (∫ p, r (realPhase A B t p) ∂P) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [← hr, realPhase, phase, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_cos, Complex.ofReal_sin]
  have hu := ((entire ha hb hi hj hd hg hf h').analyticAt (s : ℂ)).re_ofReal
  simpa only [he, Complex.ofReal_re] using hu

theorem analytic_partition (ha : Measurable A) (hb : Measurable B)
    (hi : ∀ t, Integrable (fun p => exp (t * A p)) P)
    (hj : ∀ t, Integrable (fun p => exp (t * B p)) P) (s : ℝ) :
    AnalyticAt ℝ (fun t => ∫ p, exp (realPhase A B t p) ∂P) s := by
  have h (z : ℂ) : ‖Complex.exp z‖ ≤ exp (2 * ‖z‖) :=
    (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by linarith [norm_nonneg z]))
  exact analytic_integral ha hb hi hj Complex.hasDerivAt_exp Complex.continuous_exp.measurable
    h h (fun _ => (Complex.ofReal_exp _).symm) s

theorem analytic_insert (ha : Measurable A) (hb : Measurable B)
    (hi : ∀ t, Integrable (fun p => exp (t * A p)) P)
    (hj : ∀ t, Integrable (fun p => exp (t * B p)) P) (s : ℝ) :
    AnalyticAt ℝ (fun t => ∫ p, realPhase A B t p * exp (realPhase A B t p) ∂P) s := by
  let f (z : ℂ) := z * Complex.exp z
  let g (z : ℂ) := (1+z) * Complex.exp z
  have hd (z : ℂ) : HasDerivAt f (g z) z := by
    unfold g
    rw [add_mul]
    exact (hasDerivAt_id' z).mul (Complex.hasDerivAt_exp z)
  have hm : Measurable g := by unfold g; fun_prop
  refine analytic_integral ha hb hi hj hd hm ?_ ?_ (r := fun a => a * exp a)
    (fun a => by simp [f]) s
  · intro z
    unfold f
    rw [norm_mul, two_mul, exp_add]
    exact mul_le_mul (by linarith [add_one_le_exp ‖z‖]) (Complex.norm_exp_le_exp_norm _)
      (norm_nonneg _) (exp_pos _).le
  intro z
  unfold g
  rw [norm_mul, two_mul, exp_add]
  refine mul_le_mul ((norm_add_le _ _).trans ?_) (Complex.norm_exp_le_exp_norm _)
    (norm_nonneg _) (exp_pos _).le
  rw [norm_one, add_comm]
  exact add_one_le_exp _

end Rotation

namespace Basin
open Rotation

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {B : Basin q} {β : ℝ}

namespace Atlas
attribute [local instance] SingularLearningTheory.ResolutionAtlas.faceMetric
variable (A : B.Atlas)

omit [IsProbabilityMeasure q] in
theorem mark_arc (x y : A.R.ChartFunctions) (t : ℝ) :
    A.mark (arc x y t) = realPhase (A.mark x) (A.mark y) t := by
  funext p
  simp only [arc, mark, realPhase, Thermal.ray, SingularLearningTheory.ResolutionAtlas.chartFieldCM,
    ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem arc_denominator (x y : A.R.ChartFunctions) (t : ℝ) :
    AnalyticAt ℝ (fun s => mgf (A.mark (arc x y s)) A.referenceCone 1) t := by
  simp only [mgf, one_mul, mark_arc]
  exact analytic_partition (A.measurable_mark x) (A.measurable_mark y) (A.mark_exp x)
    (A.mark_exp y) t

theorem arc_cumulant : AlongArcs (fun z => A.cumulant z 1) := by
  intro x y t _
  exact (A.arc_denominator x y t).log (mgf_pos (A.mark_exp (arc x y t) 1))

theorem arc_derivative : AlongArcs (fun z => deriv (A.cumulant z) 1) := by
  intro x y t _
  have hs (s : ℝ) := deriv_cgf (A.mark_interior (arc x y s) 1)
  have hu : AnalyticAt ℝ (fun s => ∫ p, A.mark (arc x y s) p *
      exp (A.mark (arc x y s) p) ∂A.referenceCone) t := by
    simp only [mark_arc]
    exact analytic_insert (A.measurable_mark x) (A.measurable_mark y) (A.mark_exp x)
      (A.mark_exp y) t
  simp only [cumulant, hs, one_mul]
  exact hu.div (A.arc_denominator x y t) (mgf_pos (A.mark_exp (arc x y t) 1)).ne'

omit [IsProbabilityMeasure q] in
theorem scaled_arc (x y : A.R.ChartFunctions) (r t : ℝ) :
    r • arc x y t = arc (r • x) (r • y) t := by
  rw [arc, arc, smul_add, smul_comm r, smul_comm r]

theorem arc_energy (hp : 0 < β) : AlongArcs (A.terminal β) := by
  intro x y t ht
  have he (z : A.R.ChartFunctions) : A.cumulant z (√β) = A.cumulant (√β • z) 1 := by
    rw [cumulant_smul, one_mul]
  simp only [A.terminal_formula hp, he, A.scaled_arc]
  exact analyticAt_const.sub (A.arc_cumulant _ _ t ht)

theorem arc_mean (hp : 0 < β) : AlongArcs (A.terminalMoment 1 β) := by
  intro x y t ht
  have he (z : A.R.ChartFunctions) :
      deriv (A.cumulant z) (√β) = deriv (A.cumulant (√β • z)) 1 / √β := by
    rw [A.smul_derivative, one_mul, mul_div_cancel_right₀ _ (sqrt_pos.mpr hp).ne']
  simp only [A.thermal_formula hp, he, A.scaled_arc]
  exact analyticAt_const.sub (((A.arc_derivative _ _ t ht).div analyticAt_const
    (sqrt_pos.mpr hp).ne').div analyticAt_const (by positivity))

end Atlas

namespace ChartLaw

variable [Fintype I] {D : I → Basin q} {A : ∀ i, (D i).Atlas} {b : I → ℝ}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure q] in
theorem point_arc (x y : ChartSpace A) (t : ℝ) (i : I) :
    arc x y t i = arc (x i) (y i) t := rfl

theorem arc_potential (A : ∀ i, (D i).Atlas) (hp : ∀ i, 0 < b i) (c : I → ℝ) :
    AlongArcs (potential A b c) := by
  intro x y t ht
  simp only [potential, point_arc]
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    ((A i).arc_energy (hp i) (x i) (y i) t ht)

theorem arc_meanLoss (A : ∀ i, (D i).Atlas) (hp : ∀ i, 0 < b i) (c : I → ℝ) :
    AlongArcs (meanLoss A b c) := by
  intro x y t ht
  simp only [meanLoss, point_arc]
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    ((A i).arc_mean (hp i) (x i) (y i) t ht)

theorem density_iff_nonconstant (h : ChartLaw A Xs P μ)
    {f : ChartSpace A → ℝ} (hc : Continuous f) (ha : AlongArcs f) :
    μ.map f ≪ volume ↔ ¬ ∀ᵐ z ∂μ, f z = f 0 := by
  rw [h.density_iff hc ha]
  constructor
  · rintro ⟨z, hz, hn⟩ he
    apply hn
    simpa only [one_smul] using (h.constant_on_support hc).mp he z hz 1
  intro hn
  by_contra! hu
  apply hn
  filter_upwards [Measure.support_mem_ae] with z hz using hu z hz

theorem potential_density (h : ChartLaw A Xs P μ) (hiid : SingularLearningTheory.IsIIDSample q Xs P)
    (hp : ∀ i, 0 < b i) (c : I → ℝ) :
    μ.map (potential A b c) ≪ volume ↔ ¬ Cancels A b c := by
  rw [h.density_iff_nonconstant (continuous_potential A hp c) (arc_potential A hp c),
    h.potential_iff hiid hp c]

theorem thermal_density (h : ChartLaw A Xs P μ) (hiid : SingularLearningTheory.IsIIDSample q Xs P)
    (hp : ∀ i, 0 < b i) (c : I → ℝ) :
    μ.map (meanLoss A b c) ≪ volume ↔ ¬ Cancels A b (c/b) := by
  rw [h.density_iff_nonconstant (continuous_meanLoss A hp c) (arc_meanLoss A hp c),
    h.thermal_iff hiid hp c]

end ChartLaw
end Basin
end Rati.SLT.Phase
