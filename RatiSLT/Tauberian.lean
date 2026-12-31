/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import SLT.VolumeScaling.Laplace.Asymptotic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# From Laplace asymptotics to hard loss thresholds

A Karamata converse to the vendored forward Laplace theorem for
positive RLCT. A more general result works along an arbitrary filter,
with a different loss and density at each index. Only *integer*
Laplace probes of the rescaled loss are required. This allows both
a random empirical loss and a random effective sample size.

Compactify y by z = exp(-y). Polynomial approximation on [0, 2]
transfers the integer Laplace limits to continuous tests against
the exponentially tilted measures. Continuous upper and lower
bounds then transfer a cutoff including its boundary whenever the
limit has no atom there. Undoing the tilt gives exact volume
constants, including for moving sublevel sets.
-/

noncomputable section
namespace Rati.SLT.Tauberian

open MeasureTheory Set Filter Topology Real SingularLearningTheory Polynomial

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {f z : X → ℝ} {g y : Y → ℝ}
  {w u : I → X → ℝ} {l : Filter I}

/-- A positive integrable weight and a bounded real statistic.
Masses need not be normalized. -/
structure Bounded (μ : Measure X) (f z : X → ℝ) : Prop where
  pos : ∀ᵐ x ∂μ, 0 ≤ f x
  integrable : Integrable f μ
  measurable : Measurable z
  bound : ∀ᵐ x ∂μ, z x ∈ Icc 0 2

def test (μ : Measure X) (f z : X → ℝ) (φ : ℝ → ℝ) :=
  ∫ x, f x * φ (z x) ∂μ

namespace Bounded

variable (h : Bounded μ f z)
include h

theorem probe {φ : ℝ → ℝ} (hc : Continuous φ) :
    Integrable (fun x => f x * φ (z x)) μ := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc 0 2))
  exact h.integrable.mul_bdd (hc.measurable.comp h.measurable).aestronglyMeasurable
    (h.bound.mono fun _ hx => hD _ hx)

theorem polynomial (p : ℝ[X]) :
    test μ f z (fun t => p.eval t) =
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * test μ f z (fun t => t ^ i) := by
  unfold test
  simp_rw [eval_eq_sum_range, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ =>
    h.probe (φ := fun t => p.coeff i * t ^ i) (by fun_prop))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem approx {φ ψ : ℝ → ℝ} (hp : Continuous φ) (hq : Continuous ψ) {δ : ℝ}
    (hδ : ∀ t ∈ Icc 0 2, |φ t - ψ t| < δ) :
    |test μ f z φ - test μ f z ψ| ≤ δ * ∫ x, f x ∂μ := by
  rw [test, test, ← integral_sub (h.probe hp) (h.probe hq), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (h.integrable.const_mul δ) ?_)
  filter_upwards [h.pos, h.bound] with x hx hz
  rw [← mul_sub, abs_mul, abs_of_nonneg hx, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hδ _ hz).le hx

end Bounded

/-- Polynomial moments of arbitrary finite tilted distributions
determine convergence against continuous tests on a compact interval. -/
theorem continuous_test (hw : ∀ᶠ i in l, Bounded μ (w i) (u i)) (hg : Bounded ν g y)
    (hm : ∀ k : ℕ, Tendsto (fun i => test μ (w i) (u i) (fun t => t ^ k)) l
      (𝓝 (test ν g y (fun t => t ^ k)))) {φ : ℝ → ℝ} (hc : Continuous φ) :
    Tendsto (fun i => test μ (w i) (u i) φ) l (𝓝 (test ν g y φ)) := by
  have he (p : ℝ[X]) : Tendsto (fun i => test μ (w i) (u i) (fun t => p.eval t))
      l (𝓝 (test ν g y (fun t => p.eval t))) := by
    rw [hg.polynomial]
    refine (tendsto_finsetSum _ (fun k _ => (hm k).const_mul (p.coeff k))).congr' ?_
    filter_upwards [hw] with i hi using (hi.polynomial p).symm
  have h0 := hm 0
  simp only [test, pow_zero, mul_one] at h0
  let M := (∫ x, g x ∂ν) + 1
  have hp : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg_of_ae hg.pos) one_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 4 / M
  obtain ⟨p, hp'⟩ := exists_polynomial_near_of_continuousOn 0 2 φ hc.continuousOn δ
    (by unfold δ; positivity)
  have hd : δ * M = ε / 4 := div_mul_cancel₀ _ hp.ne'
  have hd' : 0 < δ := by unfold δ; positivity
  have hM : (∫ x, g x ∂ν) < M := lt_add_one _
  have hb := (hg.approx p.continuous hc hp').trans
    ((mul_le_mul_of_nonneg_left hM.le hd'.le).trans_eq hd)
  filter_upwards [hw, h0.eventually_le_const hM, (Metric.tendsto_nhds.mp (he p))
    (ε/4) (by positivity)] with i hi hmi hpi
  have ha := (hi.approx p.continuous hc hp').trans
    ((mul_le_mul_of_nonneg_left hmi hd'.le).trans_eq hd)
  rw [Real.dist_eq] at hpi ⊢
  rw [abs_le] at ha hb
  rw [abs_lt] at hpi ⊢
  constructor <;> linarith only [ha, hb, hpi, hε]

private def ramp (n : ℕ) (x : ℝ) := min 1 (max 0 (n * x))

private theorem ramp_mem (n : ℕ) (x : ℝ) : ramp n x ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem ramp_zero {x : ℝ} (h : x ≤ 0) (n : ℕ) : ramp n x = 0 := by
  rw [ramp, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h),
    min_eq_right zero_le_one]

private theorem ramp_one {x : ℝ} (h : 0 < x) : ∀ᶠ n : ℕ in atTop, ramp n x = 1 := by
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h).eventually_ge_atTop 1]
    with n hn
  exact min_eq_left (le_max_of_le_right hn)

private def step (upper : Bool) (c : ℝ) (n : ℕ) (x : ℝ) :=
  if upper then 1 - ramp n (c - x) else ramp n (x - c)

private theorem step_cont (b : Bool) (c : ℝ) (n : ℕ) : Continuous (step b c n) := by
  unfold step ramp
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> fun_prop

private theorem step_mem (b : Bool) (c : ℝ) (n : ℕ) (x : ℝ) : step b c n x ∈ Icc 0 1 := by
  unfold step
  split
  · exact ⟨sub_nonneg.mpr (ramp_mem _ _).2, sub_le_self _ (ramp_mem _ _).1⟩
  exact ramp_mem _ _

private theorem step_sandwich {φ : ℝ → ℝ} (hp : ∀ t, 0 ≤ φ t) (c : ℝ) (n : ℕ) (x : ℝ) :
    step false c n x * φ x ≤ (Ici c).indicator φ x ∧
      (Ici c).indicator φ x ≤ step true c n x * φ x := by
  by_cases h : c ≤ x
  · rw [indicator_of_mem h]
    refine ⟨mul_le_of_le_one_left (hp x) (step_mem _ _ _ _).2, ?_⟩
    simp only [step, ite_true, ramp_zero (sub_nonpos.mpr h), sub_zero, one_mul, le_refl]
  rw [indicator_of_notMem h]
  exact ⟨by simp only [step, Bool.false_eq_true, ite_false, ramp_zero (sub_nonpos.mpr
    (le_of_not_ge h)), zero_mul, le_refl], mul_nonneg (step_mem _ _ _ _).1 (hp x)⟩

private theorem step_limit (hg : Bounded ν g y) {c : ℝ} (hn : ∀ᵐ x ∂ν, y x ≠ c)
    {φ : ℝ → ℝ} (hc : Continuous φ) (b : Bool) :
    Tendsto (fun n => test ν g y (fun t => step b c n t * φ t))
      atTop (𝓝 (test ν g y ((Ici c).indicator φ))) := by
  have hi := hg.probe hc
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (hg.probe ((step_cont b c n).mul hc)).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [mul_left_comm, norm_mul, norm_eq_abs (step _ _ _ _),
      abs_of_nonneg (step_mem _ _ _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (step_mem _ _ _ _).2
  filter_upwards [hn] with x hx
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [ramp_one (sub_pos.mpr h)] with n hn
    rw [indicator_of_notMem h.not_ge]
    simp only [step, hn, ramp_zero (sub_nonpos.mpr h.le), sub_self, ite_self, zero_mul]
  filter_upwards [ramp_one (sub_pos.mpr h)] with n hn
  rw [indicator_of_mem h.le]
  simp only [step, hn, ramp_zero (sub_nonpos.mpr h.le), sub_zero, ite_self, one_mul]

private theorem bounds (h : Bounded μ f z) {φ : ℝ → ℝ}
    (hc : Continuous φ) (hp : ∀ t, 0 ≤ φ t) (c : ℝ) (n : ℕ) :
    test μ f z (fun t => step false c n t * φ t) ≤ test μ f z ((Ici c).indicator φ) ∧
    test μ f z ((Ici c).indicator φ) ≤ test μ f z (fun t => step true c n t * φ t) := by
  have hi : Integrable (fun x => f x * (Ici c).indicator φ (z x)) μ := by
    refine ((h.probe hc).indicator (h.measurable (measurableSet_Ici (a := c)))).congr
      (ae_of_all _ fun x => ?_)
    simp only [indicator, mem_preimage]
    split <;> simp
  exact ⟨integral_mono_ae (h.probe ((step_cont false c n).mul hc)) hi
      (h.pos.mono fun x hx => mul_le_mul_of_nonneg_left (step_sandwich hp c n (z x)).1 hx),
    integral_mono_ae hi (h.probe ((step_cont true c n).mul hc))
      (h.pos.mono fun x hx => mul_le_mul_of_nonneg_left (step_sandwich hp c n (z x)).2 hx)⟩

/-- Continuous weighted cutoffs at any continuity point. The input
measures may assign mass to the boundary at every index. -/
theorem cutoff (hw : ∀ᶠ i in l, Bounded μ (w i) (u i)) (hg : Bounded ν g y)
    (hm : ∀ k : ℕ, Tendsto (fun i => test μ (w i) (u i) (fun t => t ^ k)) l
      (𝓝 (test ν g y (fun t => t ^ k)))) {c : ℝ} (hn : ∀ᵐ x ∂ν, y x ≠ c)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hp : ∀ t, 0 ≤ φ t) :
    Tendsto (fun i => test μ (w i) (u i) ((Ici c).indicator φ)) l
      (𝓝 (test ν g y ((Ici c).indicator φ))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n, hn'⟩ := ((step_limit hg hn hc false).eventually (lt_mem_nhds ha)).exists
    have ht := continuous_test hw hg hm ((step_cont false c n).mul hc)
    filter_upwards [hw, ht.eventually (lt_mem_nhds hn')] with i hi hx
    exact lt_of_lt_of_le hx (bounds hi hc hp c n).1
  intro a ha
  obtain ⟨n, hn'⟩ := ((step_limit hg hn hc true).eventually (gt_mem_nhds ha)).exists
  have ht := continuous_test hw hg hm ((step_cont true c n).mul hc)
  filter_upwards [hw, ht.eventually (gt_mem_nhds hn')] with i hi hx
  exact lt_of_le_of_lt (bounds hi hc hp c n).2 hx

/-! ## A moving loss and the Gamma law -/

/-- Probe for the rescaled loss using its compactification. -/
def tilted (z : X → ℝ) (x : X) := exp (-z x)

def load (f z : X → ℝ) (x : X) := f x * tilted z x

/-- A triangular family of Laplace limits along an arbitrary filter.
The scaled loss u may be negative down to -log 2. Only positive
integer Laplace arguments occur. C is a density coefficient and can
vanish. -/
structure Probes (μ : Measure X) (w u : I → X → ℝ) (l : Filter I) (a C : ℝ) : Prop where
  shape : 0 < a
  coeff : 0 ≤ C
  good : ∀ᶠ i in l, Integrable (w i) μ ∧ (∀ᵐ x ∂μ, 0 ≤ w i x) ∧ Measurable (u i) ∧
    ∀ᵐ x ∂μ, -log 2 ≤ u i x
  limits : ∀ k : ℕ, Tendsto
    (fun i => ∫ x, w i x * exp (-((k + 1 : ℝ) * u i x)) ∂μ) l
      (𝓝 (C * Gamma a * (k + 1 : ℝ) ^ (-a)))

variable {a C : ℝ}

private theorem probe_eq (μ : Measure X) (f z : X → ℝ) (k : ℕ) :
    test μ (load f z) (tilted z) (fun t => t ^ k) =
      ∫ x, f x * exp (-((k + 1 : ℝ) * z x)) ∂μ := by
  unfold test
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [load, tilted]
  rw [← exp_nat_mul, mul_assoc, ← exp_add]
  congr 2
  ring

local notation "ρ" => (volume.restrict (Ioi (0:ℝ)))
private def density (a C x : ℝ) := C * x ^ (a - 1)

private theorem target (ha : 0 < a) (hc : 0 ≤ C) :
    Bounded ρ (load (density a C) id) (tilted id) where
  pos := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 0 < x at hx
    unfold load density tilted
    positivity
  integrable := by
    refine ((GammaIntegral_convergent ha).const_mul C).congr (ae_of_all _ fun x => ?_)
    simp only [load, tilted, density, id_eq]
    ring
  measurable := measurable_id.neg.exp
  bound := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact ⟨(exp_pos _).le, (exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hx))).trans
      (by norm_num : (1:ℝ) ≤ 2)⟩

private theorem target_probe (ha : 0 < a) (C : ℝ) (k : ℕ) :
    test ρ (load (density a C) id) (tilted id) (fun t => t ^ k) =
      C * Gamma a * (k + 1 : ℝ) ^ (-a) := by
  rw [probe_eq]
  simp only [id_eq, density, mul_assoc]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi ha (by positivity : 0 < (k+1:ℝ)),
    one_div, inv_rpow (by positivity), rpow_neg (by positivity), mul_comm _ (Gamma a)]

private theorem target_atom (r : ℝ) : ∀ᵐ x ∂ρ, tilted id x ≠ exp (-r) := by
  apply ae_restrict_of_ae
  simp only [tilted, id_eq]
  rw [ae_iff]
  simp

private theorem cutoff_eq (μ : Measure X) (f z : X → ℝ) (hz : Measurable z)
    (φ : ℝ → ℝ) (r : ℝ) :
    test μ (load f z) (tilted z) ((Ici (exp (-r))).indicator φ) =
      ∫ x in {x | z x ≤ r}, f x * exp (-z x) * φ (exp (-z x)) ∂μ := by
  rw [test, ← integral_indicator (measurableSet_le hz measurable_const)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [indicator, mem_ofPred_eq, mem_Ici, load, tilted, exp_le_exp, neg_le_neg_iff]
  split <;> simp

namespace Probes

variable (h : Probes μ w u l a C)
include h

theorem bounded : ∀ᶠ i in l, Bounded μ (load (w i) (u i)) (tilted (u i)) := by
  filter_upwards [h.good] with i hi
  obtain ⟨hf, hp, hm, hb⟩ := hi
  have ht : ∀ᵐ x ∂μ, tilted (u i) x ∈ Icc 0 2 := by
    filter_upwards [hb] with x hx
    refine ⟨(exp_pos _).le, ?_⟩
    rw [tilted, ← le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    linarith
  exact ⟨hp.mono fun _ hx => mul_nonneg hx (exp_pos _).le,
    hf.mul_bdd hm.neg.exp.aestronglyMeasurable (c := 2)
      (ht.mono fun x hx => by rw [norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2),
    hm.neg.exp, ht⟩

private theorem moments (k : ℕ) :
    Tendsto (fun i => test μ (load (w i) (u i)) (tilted (u i)) (fun t => t ^ k)) l
      (𝓝 (test ρ (load (density a C) id) (tilted id) (fun t => t ^ k))) := by
  rw [target_probe h.shape]
  simp_rw [probe_eq]
  exact h.limits k

theorem tilted_test {φ : ℝ → ℝ} (hc : Continuous φ) :
    Tendsto (fun i => ∫ x, w i x * exp (-u i x) * φ (exp (-u i x)) ∂μ) l
      (𝓝 (∫ x in Ioi (0:ℝ), C * x ^ (a - 1) * exp (-x) * φ (exp (-x)))) :=
  continuous_test h.bounded (target h.shape h.coeff) h.moments hc

theorem below {φ : ℝ → ℝ} (hc : Continuous φ) (hp : ∀ t, 0 ≤ φ t) (r : ℝ) :
    Tendsto (fun i => ∫ x in {x | u i x ≤ r},
      w i x * exp (-u i x) * φ (exp (-u i x)) ∂μ) l
      (𝓝 (∫ x in Ioc (0:ℝ) r, C * x ^ (a - 1) * exp (-x) * φ (exp (-x)))) := by
  have ht := cutoff h.bounded (target h.shape h.coeff) h.moments (target_atom r) hc hp
  rw [cutoff_eq _ _ _ measurable_id, Measure.restrict_restrict
    (measurableSet_le measurable_id measurable_const)] at ht
  have he : {x : ℝ | id x ≤ r} ∩ Ioi 0 = Ioc 0 r := by ext; simp [and_comm]
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [h.good] with i hi
  exact cutoff_eq _ _ _ hi.2.2.1 _ _

/-- Limiting mass of every closed sublevel. In particular this does
not require the level sets at finite indices to have zero measure. -/
theorem sublevel {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => ∫ x in {x | u i x ≤ r}, w i x ∂μ) l (𝓝 (C * (r ^ a / a))) := by
  let φ (t : ℝ) := (max t (exp (-r)))⁻¹
  have hp (t : ℝ) : 0 < max t (exp (-r)) := lt_max_of_lt_right (exp_pos _)
  have hc : Continuous φ := (continuous_id.max continuous_const).inv₀ fun x => (hp x).ne'
  have he (t z : ℝ) (hz : z ≤ r) : t * exp (-z) * φ (exp (-z)) = t := by
    rw [show φ (exp (-z)) = (exp (-z))⁻¹ by
      unfold φ
      rw [max_eq_left (exp_le_exp.mpr (neg_le_neg hz))], mul_inv_cancel_right₀ (exp_pos _).ne']
  have ht := h.below hc (fun t => (inv_pos.mpr (hp t)).le) r
  have hi : (∫ x in Ioc (0:ℝ) r, C * x ^ (a - 1) * exp (-x) * φ (exp (-x))) =
      C * (r ^ a / a) := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun x => C * x ^ (a - 1)) (fun x hx => he _ _ hx.2),
      integral_const_mul, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith [h.shape])),sub_add_cancel, zero_rpow h.shape.ne',sub_zero]
  rw [hi] at ht
  refine ht.congr' ?_
  filter_upwards [h.good] with i hi
  exact setIntegral_congr_fun (measurableSet_le hi.2.2.1 measurable_const) fun x hx => he _ _ hx

end Probes

/-! ## The positive-index Karamata theorem with exact constants -/

variable {m : ℝ}

/-- The slowly varying factor drops out of a constant dilation. -/
theorem dilation {r : ℝ} (hr : 0 < r) (a m : ℝ) :
    Tendsto (fun t => laplaceScale a m (t * r) / laplaceScale a m t)
      atTop (𝓝 (r ^ (-a))) := by
  have ht := (tendsto_llcScale_div_const_ratio (lam := a) (theta := m) hr).comp
    tendsto_inv_atTop_nhdsGT_zero
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t hh
  simp only [Function.comp_apply, laplaceScale_eq_llcScale_inv (mul_pos hh hr),
    laplaceScale_eq_llcScale_inv hh, mul_inv, div_eq_mul_inv]

/-- The forward hypothesis may be given only on a germ, and the
leading constant may be zero. -/
theorem of_transform (ha : 0 < a) (hc : 0 ≤ C) (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (hz : Measurable z) (hz₀ : 0 ≤ᵐ[μ] z)
    (ht : Tendsto (fun t => (∫ x, f x * exp (-(t * z x)) ∂μ) / laplaceScale a m t)
      atTop (𝓝 (C * Gamma a))) :
    Probes μ (fun t x => f x / laplaceScale a m t) (fun t x => t * z x) atTop a C := by
  refine ⟨ha, hc, ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with t hh
    refine ⟨hf.div_const _, hf₀.mono fun x hx => div_nonneg hx (laplaceScale_pos hh).le,
      hz.const_mul _, ?_⟩
    filter_upwards [hz₀] with x hx
    exact le_trans (neg_nonpos.mpr (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
      (mul_nonneg (one_pos.trans hh).le hx)
  intro k
  have hp : 0 < (k + 1 : ℝ) := by positivity
  have hs := (tendsto_id : Tendsto (@id ℝ) atTop atTop).atTop_mul_const hp
  refine ((ht.comp hs).mul (dilation hp a m)).congr' ?_
  filter_upwards [hs.eventually_gt_atTop 1] with t hh
  change 1 < t * (k + 1 : ℝ) at hh
  simp only [Function.comp_apply, id_eq]
  rw [div_mul_div_cancel₀ (laplaceScale_pos hh).ne', ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [div_mul_eq_mul_div, mul_comm t, mul_assoc]

/-- Invert a Laplace limit into a weighted hard sublevel law.
No continuity of the loss or absolute continuity of the measure. -/
theorem sublevel_limit (ha : 0 < a) (hc : 0 ≤ C) (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (hz : AEMeasurable z μ) (hz₀ : 0 ≤ᵐ[μ] z)
    (ht : Tendsto (fun t => (∫ x, f x * exp (-(t * z x)) ∂μ) / laplaceScale a m t)
      atTop (𝓝 (C * Gamma a))) :
    Tendsto (fun ε => (∫ x in {x | z x ≤ ε}, f x ∂μ) / llcScale a m ε) (𝓝[>] 0)
      (𝓝 (C / a)) := by
  have h₀ : 0 ≤ᵐ[μ] hz.mk z := hz₀.trans_eq hz.ae_eq_mk
  have hi : Tendsto (fun t => (∫ x, f x * exp (-(t * hz.mk z x)) ∂μ) / laplaceScale a m t)
      atTop (𝓝 (C * Gamma a)) := by
    refine ht.congr fun t => ?_
    exact congrArg (· / laplaceScale a m t)
      (integral_congr_ae (hz.ae_eq_mk.mono fun x hx => by simp only [hx]))
  have h := ((of_transform ha hc hf hf₀ hz.measurable_mk h₀ hi).sublevel one_pos).comp
    tendsto_inv_nhdsGT_zero
  rw [one_rpow, ← mul_div_assoc, mul_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  simp only [Function.comp_apply, integral_div,
    laplaceScale_eq_llcScale_inv (inv_pos.mpr hε), inv_inv]
  congr 1
  apply setIntegral_congr_set
  filter_upwards [hz.ae_eq_mk] with x hx
  simp only [inv_mul_le_iff₀ hε, mul_one, hx]

open scoped ENNReal in
/-- Exact converse to HasLLCOn.laplace_div_tendsto at positive
learning coefficient. The logarithmic exponent is an arbitrary real
and the prior may have atoms. -/
theorem laplace_iff {S : Set X} (ha : 0 < a) (hc : 0 < C) (hμ : μ S ≠ ∞)
    (hz : AEMeasurable z (μ.restrict S)) (hz₀ : 0 ≤ᵐ[μ.restrict S] z) :
    HasLLCOn μ S z a m C ↔
      Tendsto (fun t => (∫ x in S, exp (-(t * z x)) ∂μ) / laplaceScale a m t)
        atTop (𝓝 (C * Gamma (a + 1))) := by
  refine ⟨fun h => h.laplace_div_tendsto hc hz hz₀ hμ, fun h => ?_⟩
  rw [Gamma_add_one ha.ne', ← mul_assoc] at h
  have ht := sublevel_limit (f := fun _ => 1) (C := C * a) (m := m) ha (mul_pos hc ha).le
    (integrableOn_const hμ) (ae_of_all _ fun _ => zero_le_one)
    hz hz₀ (by simpa only [one_mul] using h)
  rw [mul_div_cancel_right₀ _ ha.ne'] at ht
  refine ht.congr fun ε => ?_
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply₀ (nullMeasurableSet_le hz aemeasurable_const), inter_comm]
  rfl

end Rati.SLT.Tauberian
