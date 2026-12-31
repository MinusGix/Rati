/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Probability
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Tight

/-!
# Recovering temperature responses from evidence

Positive-temperature partition functions determine all the moments
of the total loss under exponential tilting. Convergence at fixed
temperatures already controls every moment on compact subintervals,
including powers chosen after observing the sample. The argument
allows unbounded losses, unnormalised measures and different parameter
spaces at each stage.

A local transfer lemma handles random limits. It suffices to work on
each refinement of the probability filter where the driving field
approaches a single function. Weak convergence of that field on a
Polish space lets us recombine the estimates.
-/

noncomputable section
namespace Rati.SLT.Phase.Thermal

open Filter Topology MeasureTheory ProbabilityTheory Set Real

variable {α : Type*} {l : Filter α} {β : ℝ}

def constant (k : ℕ) (β : ℝ) : ℝ := k.factorial / (β/4)^k

def band (β : ℝ) := Icc (β/2) (β + β/2)

theorem inside (hp : 0 < β) : β ∈ interior (band β) := by
  rw [band, interior_Icc]
  exact ⟨by linarith, by linarith⟩

theorem dominated (k : ℕ) (hp : 0 < β) {t : ℝ} (ht : t ∈ band β) (y : ℝ) :
    |y ^ k * exp (t*y)| ≤ constant k β * (exp (β/4*y) + exp (2*β*y)) := by
  obtain ⟨hl, hu⟩ := ht
  have hc : 0 ≤ constant k β := by unfold constant; positivity
  rw [abs_mul, abs_pow, abs_of_pos (exp_pos _)]
  have he : |y| ^ k ≤ constant k β * exp (β/4*|y|) := by
    have h := Real.pow_div_factorial_le_exp _ (show 0 ≤ β/4*|y| by positivity) k
    rw [mul_pow, div_le_iff₀ (by positivity), mul_comm ((β/4)^k)] at h
    rw [constant, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm (k.factorial : ℝ)]
    exact h
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  rcases le_total 0 y with hy | hy
  · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
    rw [abs_of_nonneg hy]
    nlinarith
  · refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
    rw [abs_of_nonpos hy]
    nlinarith

/-- A partition function at order zero, and its derivative sequence.
The estimate records the two additional probes that suffice for all
local derivative bounds. -/
structure Family (F : ℕ → ℝ → ℝ) : Prop where
  slope : ∀ k : ℕ, ∀ {b}, 0 < b → HasDerivAt (F k) (F (k+1) b) b
  bound : ∀ k, ∀ {b}, 0 < b → ∀ {t}, t ∈ band b →
    |F k t| ≤ constant k b * (F 0 (b/4) + F 0 (2*b))

section Integral
variable {W : Type*} [MeasurableSpace W] {ν : Measure W} {Y : W → ℝ}

def raw (ν : Measure W) (Y : W → ℝ) (k : ℕ) (b : ℝ) :=
  ∫ w, Y w ^ k * exp (b*Y w) ∂ν

@[simp] theorem zero (ν : Measure W) (Y : W → ℝ) (b : ℝ) :
    raw ν Y 0 b = mgf Y ν b := by simp [raw, mgf]

theorem interior_pos (h : ∀ t : ℝ, 0 < t → Integrable (fun w => exp (t*Y w)) ν)
    (hp : 0 < β) : β ∈ interior (integrableExpSet Y ν) :=
  mem_interior_iff_mem_nhds.mpr (mem_of_superset (lt_mem_nhds hp) (fun t ht => h t ht))

theorem family (h : ∀ t : ℝ, 0 < t → Integrable (fun w => exp (t*Y w)) ν) :
    Family (raw ν Y) where
  slope k _ hp := hasDerivAt_integral_pow_mul_exp_real (interior_pos h hp) k
  bound k b hp t ht := by
    have hi : 0 < t := lt_of_lt_of_le (half_pos hp) ht.1
    rw [zero, zero, mgf, mgf, ← integral_add (h _ (by positivity)) (h _ (by positivity)),
      ← integral_const_mul, raw]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (interior_pos h hi) k).abs
      (((h _ (by positivity)).add (h _ (by positivity))).const_mul _) fun w => ?_)
    exact dominated k hp ht _

end Integral

namespace Family

variable {F G : ℕ → ℝ → ℝ}

theorem scale (h : Family F) {c : ℝ} (hc : 0 ≤ c) :
    Family (fun k b => c * F k b) where
  slope k _ hp := (h.slope k hp).const_mul _
  bound k b hp t ht := by
    rw [abs_mul, abs_of_nonneg hc, ← mul_add, mul_left_comm (constant k b)]
    exact mul_le_mul_of_nonneg_left (h.bound k hp ht) hc

theorem lipschitz (h : Family F) (k : ℕ) (hp : 0 < β) {a b : ℝ}
    (ha : a ∈ band β) (hb : b ∈ band β) :
    |F k b - F k a| ≤ constant (k+1) β * (F 0 (β/4) + F 0 (2*β)) * |b-a| := by
  have hs (t : ℝ) (ht : t ∈ band β) := h.slope k ((half_pos hp).trans_le ht.1)
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hs t ht).differentiableAt) (fun t ht => ?_) (convex_Icc _ _) ha hb
  rw [Real.norm_eq_abs, (hs t ht).deriv]
  exact h.bound _ hp ht

theorem secant (h : Family F) (k : ℕ) (hp : 0 < β) {t : ℝ}
    (ht : t ∈ Ioo β (β + β / 2)) :
    |(F k t - F k β)/(t-β) - F (k+1) β| ≤
      constant (k+2) β * (F 0 (β/4) + F 0 (2*β)) * (t-β) := by
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope (F k) ht.1
    (fun b hb => (h.slope k (hp.trans_le hb.1)).continuousAt.continuousWithinAt)
    (fun b hb => (h.slope k (hp.trans hb.1)).differentiableAt.differentiableWithinAt)
  rw [← he, (h.slope k (hp.trans hs.1)).deriv]
  have hsc : s ∈ band β := ⟨(half_lt_self hp).le.trans hs.1.le, (hs.2.trans ht.2).le⟩
  have hβ := interior_subset (inside hp)
  refine (h.lipschitz (k+1) hp hβ hsc).trans ?_
  rw [abs_of_pos (sub_pos.mpr hs.1)]
  exact mul_le_mul_of_nonneg_left (by linarith [hs.2])
    ((abs_nonneg _).trans (h.bound _ hp hβ))

end Family

section Limits

variable {U : α → ℕ → ℝ → ℝ} {V : ℕ → ℝ → ℝ}
  (hu : ∀ᶠ x in l, Family (U x)) (hv : Family V)
  (he : ∀ b, 0 < b → Tendsto (fun x => U x 0 b) l (𝓝 (V 0 b)))

include hu hv he

/-- Derivative convergence by fixed secants with a locally uniform
remainder. No bound on derivatives is imposed on the input sequence. -/
theorem fixed (k : ℕ) : ∀ b, 0 < b → Tendsto (fun x => U x k b) l (𝓝 (V k b)) := by
  induction k with
  | zero => exact he
  | succ k ih =>
    intro b hb
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let M := constant (k+2) b * (V 0 (b/4) + V 0 (2*b))
    have hs := (hv.slope k hb).tendsto_slope.mono_left (nhdsGT_le_nhdsNE b)
    have ht : Tendsto (fun t => M * (t-b) + dist (slope (V k) b t) (V (k+1) b))
        (𝓝[>] b) (𝓝 0) := by
      have hi : Tendsto (fun t => t) (𝓝[>] b) (𝓝 b) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ((hi.sub_const b).const_mul M).add
        (hs.dist (tendsto_const_nhds (x := V (k+1) b)))
    have hi : Ioo b (b+b/2) ∈ 𝓝[>] b := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨t, h, ht'⟩ := ((ht.eventually (gt_mem_nhds hε)).and hi).exists
    change t ∈ Ioo b (b+b/2) at ht'
    have hlim := ((((he (b/4) (by positivity)).add (he (2*b) (by positivity))).const_mul
      (constant (k+2) b)).mul_const (t-b)).add
      ((((ih t (hb.trans ht'.1)).sub (ih b hb)).div_const (t-b)).dist
        (tendsto_const_nhds (x := V (k+1) b)))
    rw [slope_def_field] at h
    filter_upwards [hu, hlim.eventually (gt_mem_nhds h)] with x hx hε'
    refine lt_of_le_of_lt ((dist_triangle _ _ _).trans (add_le_add ?_ le_rfl)) hε'
    rw [dist_comm, Real.dist_eq]
    exact hx.secant _ hb ht'

/-- Compact positive-temperature convergence extends to every order
and to moving evaluation points. -/
theorem moving (k : ℕ) (hp : 0 < β) {b : α → ℝ} (hb : Tendsto b l (𝓝 β)) :
    Tendsto (fun x => U x k (b x)) l (𝓝 (V k β)) := by
  have hM := (((he (β/4) (by positivity)).add (he (2*β) (by positivity))).const_mul
    (constant (k+1) β)).mul (hb.sub_const β).abs
  rw [sub_self, abs_zero, mul_zero] at hM
  have h0 : Tendsto (fun x => U x k (b x) - U x k β) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hM
    filter_upwards [hu, hb.eventually (mem_interior_iff_mem_nhds.mp (inside hp))] with x hx hx'
    rw [Real.norm_eq_abs]
    exact hx.lipschitz _ hp (interior_subset (inside hp)) hx'
  simpa only [sub_add_cancel, zero_add] using h0.add (fixed hu hv he k β hp)

end Limits

section Local

variable {E : Type*} [TopologicalSpace E] {Y : α → E} {K : Set E}
  {p : α → Prop}

/-- Local estimates on refinements of a filter hold throughout
a neighbourhood of any compact set of limiting arguments. -/
theorem localize (hc : IsCompact K)
    (h : ∀ z ∈ K, ∀ l' ≤ l, Tendsto Y l' (𝓝 z) → ∀ᶠ x in l', p x) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧ ∀ᶠ x in l, Y x ∈ U → p x := by
  have hl (z : K) : ∃ U : Set E, IsOpen U ∧ z.val ∈ U ∧ ∀ᶠ x in l, Y x ∈ U → p x := by
    have he := h _ z.property (l ⊓ comap Y (𝓝 z.val)) inf_le_left
      (tendsto_iff_comap.mpr inf_le_right)
    obtain ⟨s, hs, t, ht, heq⟩ := mem_inf_iff.mp he
    obtain ⟨v, hv, hv'⟩ := mem_comap.mp ht
    obtain ⟨u, hu, ho, hz⟩ := mem_nhds_iff.mp hv
    refine ⟨u, ho, hz, ?_⟩
    filter_upwards [hs] with x hx h'
    exact show x ∈ {a | p a} from heq.symm ▸ (show x ∈ s ∩ t from ⟨hx, hv' (hu h')⟩)
  choose V ho hz hp using hl
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover V ho (fun z he =>
    mem_iUnion.mpr ⟨⟨z, he⟩, hz _⟩)
  refine ⟨_, isOpen_biUnion fun z _ => ho z, hs, ?_⟩
  filter_upwards [(eventually_all_finset s).mpr (fun z _ => hp z)] with x hx hu
  obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.mp hu
  exact hx z hz hz'

theorem compact (hc : IsCompact K) (hy : ∀ᶠ x in l, Y x ∈ K)
    (h : ∀ z ∈ K, ∀ l' ≤ l, Tendsto Y l' (𝓝 z) → ∀ᶠ x in l', p x) : ∀ᶠ x in l, p x := by
  obtain ⟨_, _, hs, he⟩ := localize hc h
  exact (he.and hy).mono fun _ hx => hx.1 (hs hx.2)

end Local

section Random

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MetricSpace E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {Y : ℕ → Ω → E} {Z : Ω' → E}

/-- Test a high-probability statement locally at fixed fields.
The limit distribution alone needs to be tight. There is no joint
measurability or uniformity requirement on the exceptional events. -/
theorem transfer (hy : TendstoInDistribution Y atTop Z (fun _ => P) Q) {p : ℕ × Ω → Prop}
    (h : ∀ z, ∀ l ≤ inProbability P, Tendsto (Function.uncurry Y) l (𝓝 z) →
      ∀ᶠ x in l, p x) : ∀ᶠ x in inProbability P, p x := by
  refine eventually_inProbability.mpr fun ε hε => ?_
  have he := half_pos hε
  obtain ⟨K, hc, hm⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := Q.map Z)) _ (ENNReal.ofReal_pos.mpr (half_pos he))
  obtain ⟨U, ho, hs, hf⟩ := localize hc (fun z _ => h z)
  have ht : Q.map Z Uᶜ < ENNReal.ofReal (ε/2) :=
    ((measure_mono (compl_subset_compl.mpr hs)).trans (hm _ rfl)).trans_lt
      (ENNReal.ofReal_lt_ofReal_iff he |>.mpr (half_lt_self he))
  have hh := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hy.tendsto ho.isClosed_compl
  filter_upwards [eventually_lt_of_limsup_lt (hh.trans_lt ht),
    eventually_inProbability.mp hf _ he] with n hn hn'
  change P.map (Y n) Uᶜ < ENNReal.ofReal (ε/2) at hn
  rw [Measure.map_apply_of_aemeasurable (hy.forall_aemeasurable n)
    ho.isClosed_compl.measurableSet] at hn
  have hu : P.real (Y n ⁻¹' Uᶜ) ≤ ε/2 := ENNReal.toReal_le_of_le_ofReal he.le hn.le
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hu hn').trans_eq (add_halves ε)))
  intro ω hw
  exact or_iff_not_imp_left.mpr fun ha hi => hw (hi (not_not.mp ha))

variable {U : ℕ × Ω → ℕ → ℝ → ℝ} {V : E → ℕ → ℝ → ℝ}

def jet (F : ℕ → ℝ → ℝ) (b : ℝ) (k : ℕ) := F k b

/-- Any continuous function of the temperature derivatives converges
uniformly in outer probability on compact subsets of the positive
axis. Continuity is needed only at the limit jets. -/
theorem response (hy : TendstoInDistribution Y atTop Z (fun _ => P) Q)
    (hu : ∀ᶠ x in inProbability P, Family (U x)) (hv : ∀ z, Family (V z))
    (hc : ∀ b, 0 < b → Continuous (fun z => V z 0 b))
    (he : ∀ b, 0 < b → Tendsto (fun x => U x 0 b - V (Y x.1 x.2) 0 b)
      (inProbability P) (𝓝 0))
    {K : Set ℝ} (hk : IsCompact K) (hp : K ⊆ Ioi 0)
    {F : Type*} [PseudoMetricSpace F] {g : (ℕ → ℝ) → F}
    (hg : ∀ z, ∀ b ∈ K, ContinuousAt g (jet (V z) b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ b ∈ K,
      dist (g (jet (U x) b)) (g (jet (V (Y x.1 x.2)) b)) < ε := by
  refine transfer hy fun z l hl hz => ?_
  have ha : ∀ᶠ w in l ×ˢ 𝓟 K, w.2 ∈ K :=
    tendsto_snd.eventually (eventually_mem_set.mpr (mem_principal.mpr Subset.rfl))
  have ha' : ∀ᶠ w in l ×ˢ 𝓟 K,
      dist (g (jet (U w.1) w.2)) (g (jet (V (Y w.1.1 w.1.2)) w.2)) < ε := by
    refine compact hk ha fun b hb l' hl' ht => ?_
    have hf : Tendsto Prod.fst l' l := tendsto_fst.mono_left hl'
    have hz' := hz.comp hf
    have he' : ∀ a, 0 < a → Tendsto
        (fun w => V (Y w.1.1 w.1.2) 0 a) l' (𝓝 (V z 0 a)) :=
      fun a ha => (hc a ha).continuousAt.tendsto.comp hz'
    have ht' : ∀ a, 0 < a → Tendsto (fun w => U w.1 0 a) l' (𝓝 (V z 0 a)) := by
      intro a h
      have H := (((he a h).mono_left hl).comp hf).add (he' a h)
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using H
    have H1 : Tendsto (fun w => jet (U w.1) w.2) l' (𝓝 (jet (V z) b)) :=
      tendsto_pi_nhds.mpr fun k => moving (hf.eventually (hu.filter_mono hl)) (hv z) ht'
        k (hp hb) ht
    have H2 : Tendsto (fun w => jet (V (Y w.1.1 w.1.2)) w.2) l' (𝓝 (jet (V z) b)) :=
      tendsto_pi_nhds.mpr fun k => moving (U := fun w : (ℕ × Ω) × ℝ => V (Y w.1.1 w.1.2))
        (Eventually.of_forall fun w => hv _)
        (hv z) he' k (hp hb) ht
    have H := ((hg z b hb).tendsto.comp H1).dist ((hg z b hb).tendsto.comp H2)
    rw [dist_self] at H
    exact H.eventually (gt_mem_nhds hε)
  obtain ⟨s, hs, t, ht, hs'⟩ := mem_prod_iff.mp ha'
  filter_upwards [hs] with x hx b hb
  exact hs' (a := (x, b)) ⟨hx, mem_principal.mp ht hb⟩

end Random

end Rati.SLT.Phase.Thermal
