/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LossWeight
import RatiSLT.Phase.Basin
import RatiSLT.Phase.Transition
import SLT.VolumeScaling.PowerComp
import SLT.StandardForm.Defs
import Mathlib.Probability.Independence.InfinitePi

/-!
# Analytic models with prescribed singular geometry and a loss offset

The data have a constant first bit and a fair second bit. The model gets
the first bit right with probability `exp (-c)`. Its conditional second
bit has mean sign `u(w)/2`, for any analytic signal bounded by one on the
parameter region. Thus the optimal loss is `log 2 + c`, but the excess
loss and its singular geometry are independent of `c`. The model is
realizable for `c = 0` and misspecified for `c > 0`.

The random log density ratio has two different analytic branches. Its
expectation is comparable to `u²`, so all volume exponents transfer under
arbitrary priors. This file has no dependency on global resolution.
-/

noncomputable section

namespace Rati.SLT.Signal

open MeasureTheory SingularLearningTheory Filter Topology ProbabilityTheory Set
open scoped ENNReal

abbrev Observation := Bool × Bool

/-- The fair sign which supplies the randomness in the experiment. -/
def fair : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure fair :=
  ⟨by simp [fair, ENNReal.inv_two_add_inv_two]⟩

/-- Actual sampling law. The event that the first bit is false is null. -/
def q : Measure Observation := fair.map (fun b => (true, b))

instance : IsProbabilityMeasure q :=
  ⟨by rw [q, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
      exact measure_univ⟩

/-- A concrete infinite sample space, shared across all models. -/
def P : Measure (ℕ → Bool) := Measure.infinitePi fun _ => fair

instance : IsProbabilityMeasure P := by unfold P; infer_instance

def sample (n : ℕ) (ω : ℕ → Bool) : Observation := (true, ω n)

theorem iid : IsIIDSample q sample P where
  measurePreserving n := by
    have h : MeasurePreserving (fun b => (true, b)) fair q := ⟨measurable_of_countable _, rfl⟩
    exact h.comp (measurePreserving_eval_infinitePi (fun _ => fair) n)
  indep := iIndepFun_infinitePi (P := fun _ => fair) (X := fun _ b => (true, b))
    fun _ => measurable_of_countable _

theorem integral_q (f : Observation → ℝ) :
    ∫ x, f x ∂q = f (true, true) / 2 + f (true, false) / 2 := by
  rw [q, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    Measure.smul_finite _ (by norm_num)
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    Measure.smul_finite _ (by norm_num)
  rw [fair, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [div_eq_inv_mul]

theorem ae_first : ∀ᵐ x ∂q, x.1 = true := by
  rw [q, ae_map_iff (measurable_of_countable _).aemeasurable (by measurability)]
  exact ae_of_all _ fun _ => rfl

variable {d : ℕ} {W : Set (Fin d → ℝ)} {u : (Fin d → ℝ) → ℝ} {w₀ w : Fin d → ℝ}
  {c : ℝ}

/-- Model mass function, normalized on all four outcomes. -/
def p (u : (Fin d → ℝ) → ℝ) (c : ℝ) (w : Fin d → ℝ) (x : Observation) : ℝ :=
  (if x.1 then Real.exp (-c) else 1 - Real.exp (-c)) *
    ((1 + if x.2 then u w / 2 else -(u w / 2)) / 2)

theorem normalized (u : (Fin d → ℝ) → ℝ) (c : ℝ) (w : Fin d → ℝ) :
    ∑ x, p u c w x = 1 := by
  simp [Fintype.sum_prod_type, p]
  ring

theorem nonneg (hc : 0 ≤ c) (hw : |u w| ≤ 1) (x : Observation) : 0 ≤ p u c w x := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)
  apply mul_nonneg
  · split
    · exact (Real.exp_pos _).le
    · exact sub_nonneg.mpr he
  · obtain ⟨hl, hu⟩ := abs_le.mp hw
    split <;> linarith

theorem reference (hw : u w₀ = 0) (c : ℝ) (b : Bool) :
    p u c w₀ (true, b) = Real.exp (-c) / 2 := by
  simp [p, hw, div_eq_mul_inv]

/-- At zero offset the reference model is exactly the law of the data. -/
theorem realizes (hw : u w₀ = 0) (x : Observation) :
    ENNReal.ofReal (p u 0 w₀ x) = q {x} := by
  obtain ⟨a, b⟩ := x
  rw [q, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  cases a <;> cases b <;>
    simp [p, hw, fair]

/-- Population loss at the reference parameter. -/
theorem reference_loss (hw : u w₀ = 0) (c : ℝ) :
    expectedNegativeLogLikelihood q (p u c) w₀ = Real.log 2 + c := by
  rw [expectedNegativeLogLikelihood, integral_q, reference hw, reference hw,
    Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
  ring

/-- The reference fit is nonrandom on the concrete sample. -/
theorem sample_loss (hw : u w₀ = 0) (c : ℝ) {n : ℕ} (hn : 0 < n) (ω : ℕ → Bool) :
    empiricalNegativeLogLikelihood (p u c) sample n ω w₀ = Real.log 2 + c := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [empiricalNegativeLogLikelihood, sample, reference hw,
    Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- The open neighborhood where both sign likelihoods are strictly positive. -/
def domain (u : (Fin d → ℝ) → ℝ) := {w | |u w| < 2}

theorem pos (hw : w ∈ domain u) (c : ℝ) (b : Bool) : 0 < p u c w (true, b) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (show |u w| < 2 from hw)
  apply mul_pos (Real.exp_pos _)
  cases b <;> simp <;> linarith

theorem ratio (hw₀ : u w₀ = 0) (c : ℝ) (b : Bool) :
    logDensityRatio (p u c) w₀ (true, b) w =
      -Real.log (1 + if b then u w / 2 else -(u w / 2)) := by
  rw [logDensityRatio, reference hw₀]
  have he := (Real.exp_pos (-c)).ne'
  rw [← Real.log_inv]
  congr 1
  unfold p
  cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    field_simp

theorem excess (hw₀ : u w₀ = 0) (hw : w ∈ domain u) (c : ℝ) :
    excessLoss q (p u c) w₀ w = -Real.log (1 - (u w / 2) ^ 2) / 2 := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (show |u w| < 2 from hw)
  rw [excessLoss, integral_q, ratio hw₀, ratio hw₀]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  rw [show 1 - (u w / 2) ^ 2 = (1 + u w / 2) * (1 + -(u w / 2)) by ring,
    Real.log_mul (by linarith) (by linarith)]
  ring

theorem lower (hw₀ : u w₀ = 0) (hw : w ∈ domain u) (c : ℝ) :
    (u w) ^ 2 ≤ 8 * excessLoss q (p u c) w₀ w := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (show |u w| < 2 from hw)
  rw [excess hw₀ hw]
  have hx : 0 < 1 - (u w / 2) ^ 2 := by nlinarith [sq_lt_sq' hl hu]
  linarith [Real.log_le_sub_one_of_pos hx]

theorem mem_domain (hw : |u w| ≤ 1) : w ∈ domain u :=
  hw.trans_lt (by norm_num : (1 : ℝ) < 2)

theorem upper (hw₀ : u w₀ = 0) (hw : |u w| ≤ 1) (c : ℝ) :
    excessLoss q (p u c) w₀ w ≤ (u w) ^ 2 := by
  rw [excess hw₀ (mem_domain hw)]
  have hu := (sq_le_one_iff_abs_le_one _).mpr hw
  have hx : 0 < 1 - (u w / 2) ^ 2 := by linarith
  have hi : (1 - (u w / 2) ^ 2)⁻¹ ≤ 1 + (u w) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hx]
    nlinarith [mul_nonneg (sq_nonneg (u w)) (sub_nonneg.mpr hu)]
  linarith [Real.one_sub_inv_le_log_of_pos hx, sq_nonneg (u w)]

/-- Actual misspecification for every positive offset. -/
theorem misspecified (hc : 0 < c) (u : (Fin d → ℝ) → ℝ) (w : Fin d → ℝ) :
    ¬ ∀ x, ENNReal.ofReal (p u c w x) = q {x} := by
  intro h
  have hz (b : Bool) : p u c w (false, b) ≤ 0 := by
    have he := h (false, b)
    rw [q, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at he
    simpa [fair] using he
  have ha := hz true
  have hb := hz false
  simp [p] at ha hb
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)]

private theorem log_bound {x : ℝ} (hl : -(1 / 2) ≤ x) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have h : 0 < 1 + x := by linarith
  have hu := Real.log_le_sub_one_of_pos h
  have hd := Real.one_sub_inv_le_log_of_pos h
  have hi : (1 + x)⁻¹ ≤ 1 + 2 * |x| := by
    rw [inv_le_iff_one_le_mul₀ h]
    nlinarith [neg_le_abs x, mul_nonneg (abs_nonneg x) (by linarith : 0 ≤ 1 + 2 * x)]
  rw [abs_le]
  constructor <;> linarith [le_abs_self x, abs_nonneg x]

theorem memLp (f : Observation → ℝ) (s : ℝ≥0∞) : MemLp f s q := by
  refine MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable
    (max ‖f (true, true)‖ ‖f (true, false)‖) ?_
  filter_upwards [ae_first] with x hx
  obtain ⟨a, b⟩ := x
  change a = true at hx
  subst a
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

theorem second_moment (hw₀ : u w₀ = 0) (hb : |u w| ≤ 1) (c : ℝ) :
    ∫ x, logDensityRatio (p u c) w₀ x w ^ 2 ∂q ≤ 8 * excessLoss q (p u c) w₀ w := by
  have hd := mem_domain hb
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  have hs (b : Bool) : (logDensityRatio (p u c) w₀ (true, b) w) ^ 2 ≤ (u w) ^ 2 := by
    rw [ratio hw₀, sq_le_sq, abs_neg]
    apply le_trans (log_bound (by split <;> linarith))
    cases b <;> simp [abs_div] <;> linarith
  rw [integral_q]
  linarith [hs true, hs false, lower hw₀ hd c]

theorem variance (hw₀ : u w₀ = 0) (hb : ∀ w ∈ W, |u w| ≤ 1) (c : ℝ) :
    RelativelyFiniteVariance q (p u c) w₀ W := by
  refine ⟨1 / 8, by norm_num, fun w hw => ⟨memLp _ _, ?_⟩⟩
  linarith [second_moment hw₀ (hb w hw) c]

/-- Sufficient geometric inputs. There is no condition on the rank of
the signal derivative or on the dimension of its zero locus. -/
structure Geometry (u : (Fin d → ℝ) → ℝ) (W : Set (Fin d → ℝ)) (w₀ : Fin d → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ u univ
  nontrivial : ∃ v, u v ≠ 0
  bounded : ∀ w ∈ W, |u w| ≤ 1
  compact : IsCompact W
  semi : Semianalytic W
  mem : w₀ ∈ W
  zero : u w₀ = 0

namespace Geometry

variable (G : Geometry u W w₀)
include G

theorem continuous : Continuous u := continuous_iff_continuousAt.mpr fun w =>
  (G.analytic w (mem_univ _)).continuousAt

theorem isOpen_domain : IsOpen (domain u) := isOpen_lt G.continuous.abs continuous_const

theorem subset : W ⊆ domain u := fun w hw => mem_domain (G.bounded w hw)

theorem measurable (c : ℝ) : Measurable (Function.uncurry (p u c)) := by
  have hm := G.continuous.measurable
  refine measurable_from_prod_countable_left ?_
  rintro ⟨a, b⟩
  cases a <;> cases b <;>
    simp only [Function.uncurry_apply_pair, p, Bool.false_eq_true, ite_true, ite_false] <;>
    fun_prop

/-- Analyticity of each observed log ratio as a scalar function. -/
theorem analytic_branch (b : Bool) :
    AnalyticOnNhd ℝ (fun w => -Real.log (1 + if b then u w / 2 else -(u w / 2)))
      (domain u) := by
  intro v hv
  obtain ⟨hl, hu⟩ := abs_lt.mp (show |u v| < 2 from hv)
  have ha : AnalyticAt ℝ (fun w => u w / 2) v := by
    simp_rw [div_eq_mul_inv]
    exact (G.analytic v (mem_univ _)).mul analyticAt_const
  have hp : 0 < 1 + if b then u v / 2 else -(u v / 2) := by split <;> linarith
  apply AnalyticAt.neg
  refine (analyticAt_log hp).comp
    (f := fun w => 1 + if b then u w / 2 else -(u w / 2)) ?_
  cases b
  · exact analyticAt_const.add ha.neg
  · exact analyticAt_const.add ha

/-- The two indicator vectors span the `Lˢ(q)`-valued log ratio.
This works at all exponents used in the Watanabe theorems. -/
theorem conditionI (c : ℝ) (s : ℝ≥0∞) [Fact (1 ≤ s)] (hs : 2 ≤ s) :
    FundamentalConditionI s q (logDensityRatio (p u c) w₀) (excessLoss q (p u c) w₀) W where
  two_le := hs
  K_eq _ := rfl
  ls_analytic := by
    let a (b : Bool) (v : Fin d → ℝ) :=
      -Real.log (1 + if b then u v / 2 else -(u v / 2))
    let e (b : Bool) := indicatorConstLp s (measurableSet_singleton (true, b))
      (measure_ne_top q _) (1 : ℝ)
    refine ⟨domain u, G.isOpen_domain, G.subset,
      fun v => a true v • e true + a false v • e false, ?_, ?_⟩
    · intro v hv
      exact ((G.analytic_branch true v hv).smul analyticAt_const).add
        ((G.analytic_branch false v hv).smul analyticAt_const)
    · intro v hv
      refine ((Lp.coeFn_add _ _).trans
        (((Lp.coeFn_smul _ _).trans (EventuallyEq.rfl.smul indicatorConstLp_coeFn)).add
          ((Lp.coeFn_smul _ _).trans (EventuallyEq.rfl.smul indicatorConstLp_coeFn)))).trans ?_
      filter_upwards [ae_first] with x hx
      obtain ⟨i, b⟩ := x
      change i = true at hx
      subst i
      cases b <;> simp [a, ratio G.zero]

theorem standing (c : ℝ) (s : ℝ≥0∞) [Fact (1 ≤ s)] (hs : 2 ≤ s) :
    StandingAssumptions s q (p u c) W w₀ where
  measurable := G.measurable c
  compact := G.compact
  pos := by
    filter_upwards [ae_first] with x hx w hw
    obtain ⟨i, b⟩ := x
    change i = true at hx
    subst i
    exact Signal.pos (G.subset hw) c b
  mem := G.mem
  rfv := variance G.zero G.bounded c
  conditionI := G.conditionI c s hs
  continuousOn := by
    filter_upwards [ae_first] with x hx
    obtain ⟨i, b⟩ := x
    change i = true at hx
    subst i
    exact ((G.analytic_branch b).continuousOn.mono G.subset).congr
      fun _ _ => ratio G.zero c b

theorem loss_germ (c : ℝ) {v : Fin d → ℝ} (hv : v ∈ W) :
    ¬excessLoss q (p u c) w₀ =ᶠ[𝓝 v] 0 := by
  intro h
  have he : u =ᶠ[𝓝 v] 0 := by
    filter_upwards [h, G.isOpen_domain.mem_nhds (G.subset hv)] with w hw hw'
    have hl := lower G.zero hw' c
    rw [hw, Pi.zero_apply, mul_zero] at hl
    exact (sq_eq_zero_iff.mp (le_antisymm hl (sq_nonneg _)))
  obtain ⟨a, ha⟩ := G.nontrivial
  exact ha (congrFun (G.analytic.eq_of_eventuallyEq analyticOnNhd_const he) a)

/-- Transfer the two exponents from the squared signal, with no
regularity hypothesis on the measure used for volume scaling. -/
theorem transfer {μ : Measure (Fin d → ℝ)} {l m : ℝ}
    (h : HasLLCExponentsOn μ W (fun v => (u v) ^ 2) l m) (c : ℝ) :
    HasLLCExponentsOn μ W (excessLoss q (p u c) w₀) l m := by
  refine h.of_mutually_dominated (by norm_num : (0 : ℝ) < 8) one_pos
    (fun _ hw => lower G.zero (G.subset hw) c) ?_
  intro v hv
  rw [one_mul]
  exact upper G.zero (G.bounded v hv) c

end Geometry

/-- Sublevel positivity for the *strict* threshold in the resolution
hypotheses follows from the volume law for closed sublevels. -/
theorem sublevel_mass_of_exponents {φ K : (Fin d → ℝ) → ℝ} {l m : ℝ}
    (h : HasLLCExponentsOn (priorMeasure φ univ) W K l m) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫⁻ w in W ∩ {w | K w < ε}, ENNReal.ofReal (φ w) := by
  obtain ⟨a, ha, _, _, he⟩ := hasLLCExponentsOn_iff_eventually_bounds.mp h
  obtain ⟨δ, hd, hs, hδ⟩ := (he.and ((llcScale_eventually_pos
    (lam := l) (theta := m)).and (Ioo_mem_nhdsGT hε))).exists
  have hl := (mul_pos ha hs).trans_le hd.1
  have hsub : W ∩ {w | K w ≤ δ} ⊆ W ∩ {w | K w < ε} :=
    fun _ hw => ⟨hw.1, lt_of_le_of_lt hw.2 hδ.2⟩
  rw [sublevelVol, priorMeasure, Measure.restrict_univ, withDensity_apply'] at hl
  exact (ENNReal.toReal_pos_iff.mp hl).1.trans_le
    (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)

/-- Weighting by the `r`th moment of the squared signal. The zeroth
weight is the ordinary flat prior. -/
def weight (u : (Fin d → ℝ) → ℝ) (r : ℕ) (w : Fin d → ℝ) := (u w ^ 2) ^ r

@[simp] theorem weight_zero (u : (Fin d → ℝ) → ℝ) : weight u 0 = 1 := by
  funext w
  simp [weight]

theorem weight_mul (u : (Fin d → ℝ) → ℝ) (r s : ℕ) :
    weight u r * weight u s = weight u (r + s) := by
  funext w
  exact (pow_add _ r s).symm

namespace Geometry

variable (G : Geometry u W w₀)
include G

theorem analytic_weight (r : ℕ) : AnalyticOnNhd ℝ (weight u r) univ :=
  fun v hv => ((G.analytic v hv).fun_pow 2).fun_pow r

theorem prior (r : ℕ) : FundamentalConditionII (weight u r) W where
  semianalytic := G.semi
  factor := ⟨univ, isOpen_univ, subset_univ _, fun _ => 1, weight u r, fun _ _ => one_pos,
    contDiffOn_const, fun _ _ => pow_nonneg (sq_nonneg _) _, G.analytic_weight r,
    fun _ _ => (one_mul _).symm⟩

theorem weight_germ (r : ℕ) (v : Fin d → ℝ) : ¬weight u r =ᶠ[𝓝 v] 0 := by
  intro he
  obtain ⟨a, ha⟩ := G.nontrivial
  have h := congrFun ((G.analytic_weight r).eq_of_eventuallyEq analyticOnNhd_const he) a
  exact pow_ne_zero r (pow_ne_zero 2 ha) h

/-- A single volume computation discharges the exponent hypotheses for
every posterior moment. -/
theorem weighted {l m : ℝ}
    (h : HasLLCExponentsOn volume W (fun v => (u v) ^ 2) l m) (hl : 0 < l)
    (r : ℕ) :
    HasLLCExponentsOn (priorMeasure (weight u r) univ) W
      (fun v => u v ^ 2) (l + r) m := by
  have hw := weightedPrior_loss_power h hl G.compact.measurableSet
    G.compact.measure_lt_top.ne (G.continuous.pow 2).measurable
    (fun _ _ => sq_nonneg _) (Nat.cast_nonneg r)
  simpa only [priorMeasure, Measure.restrict_univ, weightedPrior, weight,
    Real.rpow_natCast] using hw

theorem exponents {l m : ℝ}
    (h : HasLLCExponentsOn volume W (fun v => (u v) ^ 2) l m) (hl : 0 < l)
    (c : ℝ) (r : ℕ) :
    HasLLCExponentsOn (priorMeasure (weight u r) univ) W
      (excessLoss q (p u c) w₀) (l + r) m :=
  G.transfer (G.weighted h hl r) c

theorem zeroSet {l m : ℝ}
    (h : HasLLCExponentsOn volume W (fun v => (u v) ^ 2) l m) (hl : 0 < l)
    (c : ℝ) (r : ℕ) :
    ZeroSetConditions (excessLoss q (p u c) w₀) (weight u r) W where
  loss_germ _ hv _ := G.loss_germ c hv
  prior_germ v _ _ := G.weight_germ r v
  sublevel_mass _ hε := sublevel_mass_of_exponents (G.exponents h hl c r) hε

end Geometry

open Phase

/-- A signal with known volume exponents. This is geometric input only.
It supplies a full local SLT problem for every nonnegative loss offset. -/
structure Model where
  d : ℕ
  u : (Fin d → ℝ) → ℝ
  W : Set (Fin d → ℝ)
  w₀ : Fin d → ℝ
  φ : (Fin d → ℝ) → ℝ
  lam : ℝ
  m : ℕ
  geometry : Geometry u W w₀
  prior : FundamentalConditionII φ W
  germ : ∀ v ∈ W, ¬ φ =ᶠ[𝓝 v] 0
  scaling : HasLLCExponentsOn (priorMeasure φ univ) W (fun w => u w ^ 2) lam m

theorem Geometry.power (G : Geometry u W w₀) (k : ℕ) :
    Geometry (fun v => u v ^ (k + 1)) W w₀ where
  analytic v hv := (G.analytic v hv).fun_pow _
  nontrivial := by
    obtain ⟨v, hv⟩ := G.nontrivial
    exact ⟨v, pow_ne_zero _ hv⟩
  bounded v hv := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (G.bounded v hv)
  compact := G.compact
  semi := G.semi
  mem := G.mem
  zero := by simp [G.zero]

/-- Raising the signal to power `k+1` divides the RLCT by `k+1`.
The prior vanishes to order `2r` in the *original* signal. -/
def Geometry.model (G : Geometry u W w₀) {l : ℝ} {m : ℕ}
    (h : HasLLCExponentsOn volume W (fun v => u v ^ 2) l m) (hl : 0 < l)
    (k r : ℕ) : Model where
  d := d
  u v := u v ^ (k + 1)
  W := W
  w₀ := w₀
  φ := weight u r
  lam := (l + r) / ((k : ℝ) + 1)
  m := m
  geometry := G.power k
  prior := G.prior r
  germ v _ := G.weight_germ r v
  scaling := by
    have hs := (G.weighted h hl r).rpow_comp
      (show 0 < ((k + 1 : ℕ) : ℝ) by positivity) (fun _ _ => sq_nonneg _)
    have he (v : Fin d → ℝ) :
        (u v ^ 2) ^ ((k + 1 : ℕ) : ℝ) = (u v ^ (k + 1)) ^ 2 := by
      rw [Real.rpow_natCast, ← pow_mul, Nat.mul_comm, pow_mul]
    simp only [he] at hs
    simpa only [Nat.cast_add, Nat.cast_one] using hs

namespace Model

variable (M : Model)

/-- The concrete loss penalty is admissible for all `c ≥ 0`. The SLT
hypotheses concern the observed support and hold even for real `c`. -/
def basin (c : ℝ) : Basin q where
  d := M.d
  p := p M.u c
  W := M.W
  w₀ := M.w₀
  φ := M.φ
  lam := M.lam
  m := M.m
  standing := M.geometry.standing c 2 le_rfl
  prior := M.prior
  zeroSet := {
    loss_germ := fun _ hv _ => M.geometry.loss_germ c hv
    prior_germ := fun v hv _ => M.germ v hv
    sublevel_mass := fun _ hε => sublevel_mass_of_exponents
      (M.geometry.transfer M.scaling c) hε }
  exponents := M.geometry.transfer M.scaling c

theorem loss (c : ℝ) : (M.basin c).loss = Real.log 2 + c :=
  reference_loss M.geometry.zero c

theorem noise (β c : ℝ) : (M.basin c).noise β sample = 0 := by
  funext ⟨n, ω⟩
  cases n with
  | zero => simp [Basin.noise]
  | succ n =>
    have hf : (M.basin c).fit sample (n + 1, ω) = Real.log 2 + c :=
      sample_loss M.geometry.zero c (Nat.succ_pos _) _
    simp only [Basin.noise, hf, loss, sub_self, mul_zero, Pi.zero_apply]

theorem log_shift (n : ℕ) (ω : ℕ → Bool) (c : ℝ) :
    ∀ v ∈ M.W, ∀ i ∈ Finset.range n, Real.log (p M.u c v (sample i ω)) =
      Real.log (p M.u 0 v (sample i ω)) - c := by
  intro v hv i _
  have he : p M.u c v (sample i ω) =
      Real.exp (-c) * p M.u 0 v (sample i ω) := by simp [p, sample]
  change Real.log (p M.u c v (sample i ω)) = Real.log (p M.u 0 v (sample i ω)) - c
  have hp : 0 < p M.u 0 v (sample i ω) := pos (M.geometry.subset hv) 0 _
  rw [he, Real.log_mul (Real.exp_ne_zero _) hp.ne', Real.log_exp]
  ring

theorem shift (n : ℕ) (hn : 0 < n) :
    ∀ᵐ ω ∂P, ∀ β c, (M.basin c).energy β sample (n, ω) =
      (M.basin 0).energy β sample (n, ω) + n * β * c := by
  have hr := ae_regular (M.basin 0).standing (M.basin 0).prior (M.basin 0).zeroSet iid n
  filter_upwards [hr] with ω hω β c
  exact energy_shift (p' := p M.u c) M.geometry.compact.measurableSet hn (hω β).2
    (M.log_shift n ω c)

variable {I : Type*} (D : I → Model)

/-- Actual free energies for a family of possibly different dimensions.
Only the two-bit observation space and the data stream are shared. -/
def energies (β : ℝ) (δ : I → ℝ) (x : ℕ × (ℕ → Bool)) (i : I) : ℝ :=
  ((D i).basin (δ i)).energy β sample x

def profiles (β : ℝ) (i : I) : Profile :=
  Profile.basin β (Real.log 2) (D i).lam (D i).m

theorem offsetLaw [Countable I] (β : ℝ) : OffsetLaw P (energies D β) β := by
  refine eventually_of_ae ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  filter_upwards [ae_all_iff.mpr fun i => (D i).shift n hn] with ω hω δ _ i
  exact hω i β (δ i)

/-- Common misspecification does not affect the posterior. The same
event works for every offset and every temperature simultaneously. -/
theorem posterior_translation [Fintype I] [Nonempty I] {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂P, ∀ (β : ℝ) (δ : I → ℝ) (t : ℝ) (i : I),
      posterior (energies D β (fun k => δ k + t) (n, ω)) i =
        posterior (energies D β δ (n, ω)) i := by
  filter_upwards [ae_all_iff.mpr fun i => (D i).shift n hn] with ω hω β δ t i
  rw [posterior_eq_inv_sum, posterior_eq_inv_sum]
  apply congrArg (fun v : ℝ => v⁻¹)
  apply Finset.sum_congr rfl
  intro j _
  unfold energies
  rw [hω i β (δ i + t), hω j β (δ j + t), hω i β (δ i), hω j β (δ j)]
  apply congrArg Real.exp
  ring

theorem measurable (β : ℝ) (δ : ℕ → I → ℝ) (n : ℕ) (i : I) :
    AEMeasurable (fun ω => energies D β (δ n) (n, ω) i) P :=
  ((D i).basin (δ n i)).measurable_energy iid β n

end Model

/-! ## Misspecification depending on the observed sign

The mass of the unobserved outcome may depend on the sign. Changing
it independently for each sign preserves *all* local singular geometry,
while introducing nonconstant contrasts between competing references.
-/

/-- A different positive offset on the two signs. -/
def conditional (u : (Fin d → ℝ) → ℝ) (δ : Bool → ℝ) (w : Fin d → ℝ) (x : Observation) :=
  p u (δ x.2) w x

theorem conditional_normalized (δ : Bool → ℝ) (u : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) :
    ∑ x, conditional u δ v x = 1 := by
  simp [Fintype.sum_prod_type, conditional, p]
  ring

variable {δ : Bool → ℝ}

theorem conditional_nonneg (hδ : ∀ b, 0 < δ b) (hw : |u w| ≤ 1) (x : Observation) :
    0 ≤ conditional u δ w x :=
  nonneg (hδ x.2).le hw x

theorem conditional_misspecified (hδ : ∀ b, 0 < δ b) (hw : |u w| ≤ 1) :
    ¬ ∀ x, ENNReal.ofReal (conditional u δ w x) = q {x} := by
  intro h
  have he := h (false, true)
  rw [q, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at he
  have hp : 0 < conditional u δ w (false, true) := by
    simp only [conditional, p, Bool.false_eq_true, ite_false, ite_true]
    exact mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hδ true))))
      (by linarith [(abs_le.mp hw).1])
  exact (ENNReal.ofReal_pos.mpr hp).ne' (by simpa [fair] using he)

theorem conditional_ratio (hδ : ∀ b, 0 < δ b) :
    logDensityRatio (conditional u δ) w₀ = logDensityRatio (p u 1) w₀ := by
  funext x v
  have hp {a : ℝ} (ha : 0 < a) :
      (if x.1 then Real.exp (-a) else 1 - Real.exp (-a)) ≠ 0 := by
    split
    · exact Real.exp_ne_zero _
    · exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))).ne'
  simp only [logDensityRatio, conditional, p, mul_div_mul_left _ _ (hp (hδ x.2)),
    mul_div_mul_left _ _ (hp one_pos)]

theorem conditional_excess (hδ : ∀ b, 0 < δ b) :
    excessLoss q (conditional u δ) w₀ = excessLoss q (p u 1) w₀ := by
  funext v
  simp only [excessLoss, conditional_ratio hδ]

theorem Geometry.conditional_standing (G : Geometry u W w₀) (hδ : ∀ b, 0 < δ b)
    (s : ℝ≥0∞) [Fact (1 ≤ s)] (hs : 2 ≤ s) :
    StandingAssumptions s q (conditional u δ) W w₀ where
  measurable := by
    have hm := G.continuous.measurable
    refine measurable_from_prod_countable_left ?_
    rintro ⟨a, b⟩
    cases a <;> cases b <;>
      simp only [Function.uncurry_apply_pair, conditional, p,
        Bool.false_eq_true, ite_true, ite_false] <;> fun_prop
  compact := G.compact
  pos := by
    filter_upwards [ae_first] with x hx v hv
    obtain ⟨i, b⟩ := x
    change i = true at hx
    subst i
    exact pos (G.subset hv) (δ b) b
  mem := G.mem
  rfv := by
    rw [RelativelyFiniteVariance, conditional_ratio hδ, conditional_excess hδ]
    exact (G.standing 1 s hs).rfv
  conditionI := by
    rw [conditional_ratio hδ, conditional_excess hδ]
    exact G.conditionI 1 s hs
  continuousOn := by
    rw [conditional_ratio hδ]
    exact (G.standing 1 s hs).continuousOn

namespace Model

variable (M : Model) (hδ : ∀ b, 0 < δ b)

/-- Identical local asymptotics for every sign-dependent offset. -/
def biased (hδ : ∀ b, 0 < δ b) : Basin q where
  d := M.d
  p := conditional M.u δ
  W := M.W
  φ := M.φ
  w₀ := M.w₀
  lam := M.lam
  m := M.m
  standing := M.geometry.conditional_standing hδ 2 le_rfl
  prior := M.prior
  zeroSet := by rw [conditional_excess hδ]; exact (M.basin 1).zeroSet
  exponents := by rw [conditional_excess hδ]; exact (M.basin 1).exponents

theorem biased_reference (b : Bool) :
    (M.biased hδ).reference (true, b) = -δ b - Real.log 2 := by
  change Real.log (p M.u (δ b) M.w₀ (true, b)) = _
  rw [reference M.geometry.zero, Real.log_div (Real.exp_ne_zero _) two_ne_zero, Real.log_exp]

theorem biased_loss :
    (M.biased hδ).loss = Real.log 2 + (δ true + δ false) / 2 := by
  change -(∫ x, (M.biased hδ).reference x ∂q) = _
  rw [integral_q, M.biased_reference, M.biased_reference]
  ring

theorem biased_distinct (N : Model) {γ : Bool → ℝ} (hγ : ∀ b, 0 < γ b) (he : δ ≠ γ) :
    ¬ (M.biased hδ).reference =ᵐ[q] (N.biased hγ).reference := by
  intro h
  apply he
  funext b
  have hp : q {(true, b)} ≠ 0 := by
    rw [q, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    cases b <;> norm_num [fair]
  obtain ⟨x, hx, h'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp (ae_restrict_of_ae h)
  obtain rfl := mem_singleton_iff.mp hx
  rw [M.biased_reference, N.biased_reference] at h'
  exact neg_injective (sub_left_inj.mp h')

end Model

end Rati.SLT.Signal
