/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Detection

/-!
# Predicting evidence from a single posterior expectation

At a fraction u of the target power b, multiply the posterior
mean of total negative log likelihood by b. Its random corrections
are -√(b/u) H and -b Q. The evidence corrections are -2√b H
and -b Q. Thus the right fraction is one quarter, with an exact
accuracy criterion even for data-dependent choices of u.

Only the deterministic population excess curve enters the correction.
It cancels from the odds for common curves. At these ties the raw
quarter-power readings reproduce the full hidden panel experiment
in total variation through the quadratic detection window.
-/

noncomputable section

namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Panel SingularLearningTheory

variable {X Ω I Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {b u : ℕ × Ω → ℝ} {B C : Basin q} {c : ℝ}

/-- Deterministic correction at effective sample size t. -/
def slopeBias (B : Basin q) (t u : ℝ) :=
  -log (B.population t) - B.populationSlope (t*u) / u

/-- Predict the local free energy at b using one empirical
posterior expectation at bu and the population correction. -/
def fromWBIC (B : Basin q) (Xs : ℕ → Ω → X) (b u : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  b x * B.wbic Xs x (b x * u x) + B.slopeBias (x.1 * b x) (u x)

private theorem bias_identity {b u : ℝ} (hb : 0 < b) (hu : 0 < u)
    (L T S Z R H Q : ℝ) :
    T - (S / (b*u) - (H / √(b*u) + Q)) + ((R - Z - 2 * √b * H) / b - Q) =
      (b * (L + T) + (-Z - S/u) - (b * L - R)) / b - (2 - 1/√u)/√b * H := by
  rw [sqrt_mul hb.le]
  generalize hv : √b = v
  have hh := sq_sqrt hb.le
  rw [hv] at hh
  have hp : 0 < v := hv ▸ sqrt_pos.mpr hb
  rw [← hh]
  field_simp
  ring

namespace Atlas

variable (A : B.Atlas) (F : C.Atlas)

/-- All stochastic terms of order b agree, for every limiting
fraction. The only possible obstruction is the linear score. -/
theorem fromWBIC_expansion (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b)
    (hc : 0 < c) (hu : Tendsto u (inProbability P) (𝓝 c)) :
    Tendsto (fun x => (B.fromWBIC Xs b u x - B.energy (b x) Xs x) / b x -
      (2 - 1/√(u x))/√(b x) * A.score Xs x) (inProbability P) (𝓝 0) := by
  have he := (A.training_response hiid (hb.rescale hc hu)).add (A.evidence_response hiid hb)
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [hb.pos, hu.eventually_const_lt hc,
    eventually_of_ae (.of_forall fun n => (B.ae_valid hiid).mono fun _ h => h n)] with x hp hq hv
  rw [hv.energy_identity, log_div (hv.positive _).ne' (B.population_pos _).ne',
    ← mul_assoc (x.1:ℝ)]
  exact bias_identity hp hq _ _ _ _ _ _ _

/-- At distinct influences, reciprocal absolute contrasts are tight
even though no inverse moment need exist. -/
theorem reciprocal_contrast (hiid : IsIIDSample q Xs P)
    (hne : ¬ A.influence =ᵐ[q] F.influence) :
    (∀ᶠ x in inProbability P, 0 < |A.score Xs x - F.score Xs x|) ∧
    Tight P (fun x => |A.score Xs x - F.score Xs x|⁻¹) := by
  let w := fun x => |A.score Xs x - F.score Xs x|
  let μ := gaussianReal 0 Var[A.influence - F.influence; q].toNNReal
  have hd : TendstoInDistribution (fun n ω => w (n, ω)) atTop abs (fun _ => P) μ :=
    (A.contrast_clt F hiid).continuous_comp (g := fun z : ℝ => |z|) continuous_abs
  have hz : ∀ᵐ z ∂μ, 0 < |z| := by
    have he : μ {0} = 0 := gaussianReal_absolutelyContinuous _
      (toNNReal_pos.mpr (A.variance_pos F hne)).ne' (measure_singleton _)
    exact (ae_iff.mpr (by simpa using he) : ∀ᵐ z ∂μ, z ≠ 0).mono fun _ hx => abs_pos.mpr hx
  exact ⟨(positive_law hd hz).1, inverse_tight hd hz⟩

/-- Division by the empirical contrast is legitimate in probability
even if the two powers were chosen on the very same observations. -/
theorem contrast_cancel (hiid : IsIIDSample q Xs P)
    (hne : ¬ A.influence =ᵐ[q] F.influence) {v : ℕ × Ω → ℝ} :
    Tendsto (fun x => v x * (A.score Xs x - F.score Xs x)) (inProbability P) (𝓝 0) ↔
      Tendsto v (inProbability P) (𝓝 0) := by
  refine ⟨fun h => ?_, fun h => (((A.score_tight hiid).sub
    (F.score_tight hiid)).mul_vanishing h).congr (fun x => mul_comm _ _)⟩
  obtain ⟨hp, ht⟩ := A.reciprocal_contrast F hiid hne
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ha := (tendsto_zero_iff_abs_tendsto_zero _).mp h
  refine (ht.mul_vanishing ha).congr' ?_
  filter_upwards [hp] with x hx
  simp only [comp_apply, abs_mul]
  rw [mul_comm |v x|, inv_mul_cancel_left₀ hx.ne']

end Atlas

private theorem fraction_iff (b : ℕ × Ω → ℝ) (hc : 0 < c)
    (hu : Tendsto u (inProbability P) (𝓝 c)) :
    Tendsto (fun x => (2 - 1/√(u x))/√(b x)) (inProbability P) (𝓝 0) ↔
      Tendsto (fun x => (u x - 1/4)/√(b x)) (inProbability P) (𝓝 0) := by
  let r : ℝ → ℝ := fun t => √t * (√t + 1/2) / 2
  have hr : Tendsto (fun x => r (u x)) (inProbability P) (𝓝 (r c)) :=
    (hu.sqrt.mul (hu.sqrt.add_const _)).div_const _
  have he : ∀ᶠ x in inProbability P, (2 - 1/√(u x))/√(b x) * r (u x) =
      (u x - 1/4)/√(b x) := by
    filter_upwards [hu.eventually_const_lt hc] with x hx
    rw [div_mul_eq_mul_div]
    congr 1
    unfold r
    field_simp
    nlinarith [sq_sqrt hx.le]
  constructor
  · intro h
    simpa only [zero_mul] using (h.mul hr).congr' he
  intro h
  have h₀ := h.div hr (by unfold r; positivity)
  rw [zero_div] at h₀
  refine h₀.congr' ?_
  filter_upwards [he, hu.eventually_const_lt hc] with x hx hp
  rw [Pi.div_apply, ← hx, mul_div_cancel_right₀ _ (by unfold r; positivity : r (u x) ≠ 0)]

/-- Exact criterion for getting empirical log odds right through order
b. A data-dependent deviation of order √b at a first-order contrast
is large enough to affect the quadratic correction. -/
theorem Atlas.prediction_iff (A : B.Atlas) (F : C.Atlas) (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b)
    (hc : 0 < c) (hu : Tendsto u (inProbability P) (𝓝 c)) :
    Tendsto (fun x => (B.fromWBIC Xs b u x - C.fromWBIC Xs b u x -
      (B.energy (b x) Xs x - C.energy (b x) Xs x)) / b x) (inProbability P) (𝓝 0) ↔
      A.influence =ᵐ[q] F.influence ∨
      Tendsto (fun x => (u x - 1/4)/√(b x)) (inProbability P) (𝓝 0) := by
  let v := fun x => (2 - 1/√(u x))/√(b x)
  have h₀ := (A.fromWBIC_expansion hiid hb hc hu).sub (F.fromWBIC_expansion hiid hb hc hu)
  rw [sub_self] at h₀
  have hh : Tendsto (fun x => v x * (A.score Xs x - F.score Xs x))
      (inProbability P) (𝓝 0) ↔ A.influence =ᵐ[q] F.influence ∨
        Tendsto (fun x => (u x - 1/4)/√(b x)) (inProbability P) (𝓝 0) := by
    by_cases ha : A.influence =ᵐ[q] F.influence
    · refine iff_of_true (tendsto_const_nhds.congr' ?_) (.inl ha)
      filter_upwards [A.same_scores F hiid ha] with x hx
      rw [hx, sub_self, mul_zero]
    rw [A.contrast_cancel F hiid ha, or_iff_right ha]
    exact fraction_iff b hc hu
  rw [← hh]
  constructor
  · intro h
    have ht := h.sub h₀
    rw [sub_self] at ht
    exact ht.congr fun x => by unfold v; ring
  intro h
  have ht := h.add h₀
  rw [add_zero] at ht
  exact ht.congr fun x => by unfold v; ring

/-- One posterior expectation per basin suffices. The error is
small even compared with the quadratic fluctuation scale. -/
theorem quarter_energy (B : Basin q) (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) :
    Tendsto (fun x => (B.fromWBIC Xs b (fun _ => 1/4) x - B.energy (b x) Xs x) / b x)
      (inProbability P) (𝓝 0) := by
  obtain ⟨A⟩ := B.has_atlas
  have h := A.fromWBIC_expansion hiid hb (by norm_num : (0:ℝ) < 1/4) tendsto_const_nhds
  simpa only [show (2:ℝ) - 1/√(1/4) = 0 by rw [sqrt_div (by norm_num)]; norm_num,
    zero_div, zero_mul, sub_zero] using h

theorem negLog_derivative (B : Basin q) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s => -log (B.population s)) (B.populationSlope t / t) t := by
  have h := deriv_curve (B := B) B.standing.conditionI.continuousOn_K 0 t
  rw [B.populationSlope_eq ht, div_right_comm,
    mul_div_cancel_left₀ _ (zero_lt_one.trans ht).ne']
  unfold curve at h
  simpa only [tiltedMean, ← B.population_eq, mul_zero, zero_sub, zero_add] using h

/-- Proportional population curves have identical slopes, regardless
of the two empirical references and the dimensions of the basins. -/
theorem slope_proportional {r : ℝ} (hr : 0 < r)
    (hp : ∀ t > (1 : ℝ), B.population t = r * C.population t) {t : ℝ} (ht : 1 < t) :
    B.populationSlope t = C.populationSlope t := by
  have he := (C.negLog_derivative ht).sub_const (log r)
  have hh : (fun s => -log (B.population s)) =ᶠ[𝓝 t]
      fun s => -log (C.population s) - log r := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [hp s hs, log_mul hr.ne' (C.population_pos _).ne']
    ring
  exact (div_left_inj₀ (zero_lt_one.trans ht).ne').mp
    ((B.negLog_derivative ht).unique (he.congr_of_eventuallyEq hh))

/-- Predict the raw energy difference with known relative prior masses
and only a quarter-power empirical average per component. -/
theorem quarter_gap (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) {r : ℝ} (hr : 0 < r)
    (hp : ∀ t > (1 : ℝ), B.population t = r * C.population t) :
    Tendsto (fun x => (b x * (B.wbic Xs x (b x/4) - C.wbic Xs x (b x/4)) - log r -
      (B.energy (b x) Xs x - C.energy (b x) Xs x)) / b x) (inProbability P) (𝓝 0) := by
  have he := (B.quarter_energy hiid hb).sub (C.quarter_energy hiid hb)
  rw [sub_self] at he
  refine he.congr' ?_
  filter_upwards [hb.scale.eventually_gt_atTop 4] with x hx
  have h : 1 < x.1 * b x := by linarith
  simp only [fromWBIC, slopeBias, hp _ h, log_mul hr.ne' (C.population_pos _).ne',
    slope_proportional hr hp (show 1 < x.1 * b x * (1/4) by linarith),
    show b x * (1/4) = b x/4 by ring]
  ring

section Family

variable [Fintype I] [Nonempty I] {D : I → Basin q} {F G : ℕ × Ω → I → ℝ}

/-- Uniform additive error in every pair of log odds. -/
def Accurate (P : Measure Ω) [IsProbabilityMeasure P] (b : ℕ × Ω → ℝ)
    (F G : ℕ × Ω → I → ℝ) : Prop :=
  ∀ i j, Tendsto (fun x => (F x i - F x j - (G x i - G x j)) / b x)
    (inProbability P) (𝓝 0)

omit [Nonempty I] [Fintype I] in
theorem quarter_accurate (D : I → Basin q) (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) :
    Accurate P b (fun x i => (D i).fromWBIC Xs b (fun _ => 1/4) x)
      (fun x => energies D (b x) Xs x) := by
  intro i j
  have h := ((D i).quarter_energy hiid hb).sub ((D j).quarter_energy hiid hb)
  rw [sub_self] at h
  exact h.congr fun x => by unfold energies; ring

/-- Readings without any population input. -/
def quarterReadings (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) (i : I) :=
  b x * (D i).wbic Xs x (b x/4)

omit [Nonempty I] [Fintype I] in
theorem readings_accurate (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b)
    (hp : ∀ i j t, 1 < t → (D i).population t = (D j).population t) :
    Accurate P b (quarterReadings D Xs b) (fun x => energies D (b x) Xs x) := by
  intro i j
  have h := quarter_gap (B := D i) (C := D j) hiid hb zero_lt_one
    (fun t ht => (hp i j t ht).trans (one_mul _).symm)
  simpa only [quarterReadings, energies, log_one, sub_zero, mul_sub] using h

namespace Accurate

/-- One event controls every positive tilt and every nonnegative
observable, uniformly over the population simplex. -/
theorem posterior (h : Accurate P b F G)
    (hp : ∀ᶠ x in inProbability P, 0 < b x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, PosteriorBounds (exp (ε * b x)) (F x) (G x) := by
  have ha := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ((h i j).abs.eventually_le_const (by rwa [abs_zero] : |(0:ℝ)| < ε))
  filter_upwards [ha, hp] with x hx hv
  refine posterior_bounds fun i j => ?_
  simpa only [abs_div, abs_of_pos hv, div_le_iff₀ hv] using hx i j

variable [Fintype Y]

private theorem sqrt_bound {d p q : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p ≤ exp d * q) :
    √p - √q ≤ d * √(p+q) := by
  have hx : exp d ≤ (1+d)^2 := by
    have hl : d < 1 := by linarith
    apply (exp_bound_div_one_sub_of_interval hd hl).trans
    rw [div_le_iff₀ (by linarith : 0 < 1-d)]
    nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hd'),
      mul_nonneg hd (sub_nonneg.mpr hd')]
  have hh := sqrt_le_sqrt (he.trans (mul_le_mul_of_nonneg_right hx hq))
  rw [sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), add_mul, one_mul] at hh
  have hh' := sqrt_le_sqrt (show q ≤ p+q from le_add_of_nonneg_left hp)
  linarith [mul_le_mul_of_nonneg_left hh' hd]

/-- Dimension-free bound. It also controls cells of arbitrarily small
probability and holds for every reporting channel. -/
theorem information {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1 / 2)
    {f g : I → ℝ} (h : PosteriorBounds (exp d) f g) (w : I → ℝ) (K : Channel I Y ℝ) :
    ProbDist.hellingerSq ((Phase.posterior (f+w)).bind K)
      ((Phase.posterior (g+w)).bind K) ≤ 2 * d^2 := by
  let p := (Phase.posterior (f+w)).bind K
  let r := (Phase.posterior (g+w)).bind K
  have hi (y : Y) : (√(p y) - √(r y))^2 ≤ d^2 * (p y + r y) := by
    have he : p y ≤ exp d * r y ∧ r y ≤ exp d * p y :=
      h w (fun i => K i y) (fun i => (K i).nonneg y)
    have hp := p.nonneg y
    have hr := r.nonneg y
    have hy : |√(p y) - √(r y)| ≤ d * √(p y + r y) := by
      rw [abs_sub_le_iff]
      exact ⟨sqrt_bound hd hd' hp hr he.1, by rw [add_comm]; exact sqrt_bound hd hd' hr hp he.2⟩
    simpa only [sq_abs, mul_pow, sq_sqrt (add_nonneg hp hr)] using
      pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [ProbDist.hellingerSq_eq]
  refine (Finset.sum_le_sum fun y _ => hi y).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, p.sum_eq_one, r.sum_eq_one]
  exact le_of_eq (by ring)

/-- Information distance is little-o of the squared error scale,
uniformly in the choice of prior shifts and sensor. -/
theorem information_limit (h : Accurate P b F G) (hb : ResponseWindow (inProbability P) b)
    (w : ℕ × Ω → I → ℝ) (K : ℕ × Ω → Channel I Y ℝ) :
    Tendsto (fun x => ProbDist.hellingerSq ((Phase.posterior (F x+w x)).bind (K x))
      ((Phase.posterior (G x+w x)).bind (K x)) / (b x)^2) (inProbability P) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun r hr => .of_forall fun _ => hr.trans_le
    (div_nonneg (ProbDist.hellingerSq_nonneg _ _) (sq_nonneg _)), fun r hr => ?_⟩
  let ε := √(r/4)
  have he : 0 < ε := by unfold ε; positivity
  have hz := hb.zero.const_mul ε
  rw [mul_zero] at hz
  filter_upwards [h.posterior hb.pos he, hb.pos,
    hz.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with x hx hp ht
  rw [div_lt_iff₀ (by positivity : 0 < (b x)^2)]
  apply (information (mul_pos he hp).le ht hx (w x) (K x)).trans_lt
  rw [mul_pow, show ε^2 = r/4 from sq_sqrt (by positivity), ← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

/-- Report an arbitrary time-dependent channel from local costs plus
log prior shifts, conditionally independently across a panel. -/
def source (P : Measure Ω) [IsProbabilityMeasure P]
    (F w : ℕ × Ω → I → ℝ) (K : ℕ → Channel I Y ℝ)
    (hF : ∀ n i, AEMeasurable (fun ω => F (n, ω) i) P)
    (hw : ∀ n i, AEMeasurable (fun ω => w (n, ω) i) P) (n : ℕ) : Source P Y where
  row ω := (Phase.posterior (F (n, ω) + w (n, ω))).bind (K n)
  measurable y := by
    simp only [ProbDist.bind_apply]
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      (integrable_posterior P (fun ω => F (n, ω) + w (n, ω))
        (fun j => (hF n j).add (hw n j)) i).aemeasurable.mul_const _

theorem equivalent (h : Accurate P b F G) (hb : ResponseWindow (inProbability P) b)
    (w : ℕ × Ω → I → ℝ) (K : ℕ → Channel I Y ℝ)
    (hF : ∀ n i, AEMeasurable (fun ω => F (n, ω) i) P)
    (hG : ∀ n i, AEMeasurable (fun ω => G (n, ω) i) P)
    (hw : ∀ n i, AEMeasurable (fun ω => w (n, ω) i) P) {N : ℕ → ℕ}
    (hN : Tight P (fun x => N x.1 * (b x) ^ 2)) :
    Tendsto (fun n => tvDist (observations (source P F w K hF hw) N n)
      (observations (source P G w K hG hw) N n)) atTop (𝓝 0) := by
  apply invisible
  refine (hN.mul_vanishing (h.information_limit hb w (fun x => K x.1))).congr' ?_
  filter_upwards [hb.pos] with x hx
  rw [mul_assoc, mul_div_cancel₀ _ (by positivity : (b x)^2 ≠ 0)]
  rfl

end Accurate

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem measurable_wbic (B : Basin q) (hiid : IsIIDSample q Xs P) (n : ℕ)
    {β : Ω → ℝ} (hb : AEMeasurable β P) :
    AEMeasurable (fun ω => B.wbic Xs (n, ω) (β ω)) P := by
  have ht := ((B.measurable_training hiid n hb.measurable_mk).aemeasurable (μ := P))
  refine (((B.measurable_fit hiid n).aemeasurable.const_mul (n:ℝ)).add ht).congr ?_
  filter_upwards [hb.ae_eq_mk] with ω h
  rw [wbic, h]
  rfl

variable [Fintype Y]

/-- Through the full second-order detection window, hidden panels of
quarter-power readings and true draws agree in total variation. No
restriction on the empirical reference fluctuations or prior shifts. -/
theorem quarter_panel (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hp : ∀ i j t, 1 < t → (D i).population t = (D j).population t)
    (w : ℕ × Ω → I → ℝ) (K : ℕ → Channel I Y ℝ)
    (hw : ∀ n i, AEMeasurable (fun ω => w (n, ω) i) P) {N : ℕ → ℕ}
    (hN : Tight P (fun x => N x.1 * (b x) ^ 2)) :
    let U := Accurate.source P (quarterReadings D Xs b) w K
      (fun n i => (hm n).mul ((D i).measurable_wbic hiid n ((hm n).div_const _))) hw
    let V := Accurate.source P (fun x => energies D (b x) Xs x) w K
      (fun n i => adaptive_energy_measurable (D i).standing.measurable
        (D i).prior_integrable hiid (hm n) n) hw
    Tendsto (fun n => tvDist (observations U N n) (observations V N n)) atTop (𝓝 0) :=
  (readings_accurate hiid hb hp).equivalent hb w K _ _ hw hN

end Family

section Locate

open Diagram

variable {s w : ℕ × Ω → ℝ}

/-- Replace the empirical reference loss by the indicated reading.
The slope uses only one empirical average and a population quantity. -/
def readSlope (B : Basin q) (Xs : ℕ → Ω → X) (w : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  (w x * B.wbic Xs x (w x) - B.populationSlope (x.1 * w x)) / (x.1 * w x)

def readDiagram (B C : Basin q) (Xs : ℕ → Ω → X) (w : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.diagram C - fun t => t * (B.loss - C.loss - (B.readSlope Xs w x - C.readSlope Xs w x))

/-- The curve in the root search is fixed by the two readings.
The solver never needs to query the empirical posterior again. -/
def readRoot (B C : Basin q) (Xs : ℕ → Ω → X) (w s : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  highRoot (B.readDiagram C Xs w x) (s x) (B.loss-C.loss)

theorem measurable_populationSlope (B : Basin q) : Measurable B.populationSlope := by
  let : IsFiniteMeasure (priorMeasure B.φ B.W) :=
    isFiniteMeasure_withDensity_ofReal B.prior_integrable.hasFiniteIntegral
  have hh (a : ℝ) (g : (Fin B.d → ℝ) → ℝ) (hg : Measurable g) :
      Measurable (fun t => B.moment a t g) := by
    have he : Measurable (fun z : ℝ × (Fin B.d → ℝ) =>
        g z.2 * exp (-(z.1 * excessLoss q B.p B.w₀ z.2))) :=
      (hg.comp measurable_snd).mul
        (measurable_fst.mul (B.excess_measurable.comp measurable_snd)).neg.exp
    have hm := (he.stronglyMeasurable.integral_prod_right' (ν := priorMeasure B.φ B.W)).measurable
    simp only [B.prior_integral] at hm
    have hv : Measurable (fun t : ℝ => t ^ a / laplaceScale B.lam B.m t) := by
      unfold laplaceScale
      fun_prop
    exact hv.mul hm
  exact (hh 1 _ B.excess_measurable).div (hh 0 1 measurable_const)

omit [IsProbabilityMeasure P] in
theorem measurable_readRoot (B C : Basin q) (hiid : IsIIDSample q Xs P)
    {n : ℕ} (hw : AEMeasurable (fun ω => w (n, ω)) P)
    (hs : AEMeasurable (fun ω => s (n, ω)) P) :
    AEMeasurable (fun ω => B.readRoot C Xs w s (n, ω)) P := by
  have ht := hw.const_mul (n:ℝ)
  have hm (D : Basin q) : AEMeasurable (fun ω => D.readSlope Xs w (n, ω)) P :=
    ((hw.mul (D.measurable_wbic hiid n hw)).sub
      (D.measurable_populationSlope.comp_aemeasurable ht)).div ht
  exact Crossing.measurable_cut (E := fun ω t => B.readDiagram C Xs w (n, ω) t - s (n, ω))
    (hs.div_const _) (fun t => (((((hm B).sub (hm C)).const_sub _).const_mul t).const_sub _).sub hs)

theorem readSlope_limit (hiid : IsIIDSample q Xs P) (hi : Integrable B.reference q)
    (hw : ResponseWindow (inProbability P) w) :
    Tendsto (B.readSlope Xs w) (inProbability P) (𝓝 B.loss) := by
  have ht := ((B.tempering hiid hw.zero hw.scale).training_limit.sub
    (B.slope_at_infinity.comp hw.scale)).div_atTop hw.scale
  have hh := ht.add (B.fit_tendsto hiid hi)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hw.pos, horizon.eventually_gt_atTop 0] with x hx hn
  change 0 < x.1 at hn
  simp only [Function.comp_apply, readSlope, wbic]
  field_simp
  ring

private theorem line_limit {J : Type*} {l : Filter J} {a : J → ℝ}
    (ha : Tendsto a l (𝓝 0)) :
    ProfileLimit l 0 (fun i t => t * a i) 0 := by
  have hd (i : J) (t : ℝ) : deriv (fun s => s * a i) t = a i := by
    simp
  refine ⟨analyticOnNhd_const, .of_forall fun _ => by fun_prop,
    .of_forall fun _ => by simp, by simp, fun t => ?_, ?_, fun t => ?_, ?_, ?_⟩
  · simpa using ((tendsto_snd : Tendsto Prod.snd (l ×ˢ 𝓝 t) (𝓝 t)).mul
      (ha.comp tendsto_fst))
  · refine (ha.comp tendsto_fst).congr' ?_
    filter_upwards [tendsto_snd.eventually (eventually_gt_atTop (0:ℝ))] with z hz
    rw [mul_div_cancel_left₀ _ (ne_of_gt hz)]
    rfl
  · simp only [hd, deriv_zero, Pi.zero_apply]
    exact ha.comp tendsto_fst
  · simp only [deriv_zero]
    exact tendsto_const_nhds
  simp only [hd]
  exact ha.comp tendsto_fst

theorem readDiagram_limit (hiid : IsIIDSample q Xs P)
    (hl : Integrable B.reference q) (hr : Integrable C.reference q)
    (hw : ResponseWindow (inProbability P) w) :
    ProfileLimit (inProbability P) (B.diagram C) (B.readDiagram C Xs w) (B.loss-C.loss) := by
  have hh := ((readSlope_limit hiid hl hw).sub
    (readSlope_limit hiid hr hw)).const_sub (B.loss-C.loss)
  rw [sub_self] at hh
  simpa only [sub_zero] using!
    ((diagram_limit hiid hl hr).stationary (inProbability P)).sub (line_limit hh)

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
private theorem read_identity (B C : Basin q) (Xs : ℕ → Ω → X)
    {x : ℕ × Ω} (hn : 0 < x.1) (hw : 0 < w x) (ht : 0 < b x) (hu : u x = w x / b x) :
    B.readDiagram C Xs w x (x.1 * b x) =
      B.fromWBIC Xs b u x - C.fromWBIC Xs b u x := by
  simp only [readDiagram, diagram, Pi.sub_apply, profileEnergy_eq, fromWBIC, slopeBias,
    hu, mul_div_cancel₀ _ ht.ne', mul_assoc, readSlope]
  field_simp
  ring

namespace Contest

variable (h : B.Contest C Xs P)

local notation "τ" => B.empiricalRoot C Xs s
local notation "β" => B.rootPower C Xs s
local notation "ρ" => B.readRoot C Xs w s
local notation "Δ" => B.loss - C.loss

include h

/-- The same sharp query condition characterizes third-scale accuracy
of the *switch itself*, including its quadratic displacement. -/
theorem readRoot_iff (A : B.Atlas) (F : C.Atlas)
    (hs : ResponseWindow (inProbability P) (fun x => s x / x.1))
    (hc : 0 < c) (hw : Tendsto (fun x => w x / β x) (inProbability P) (𝓝 c)) :
    Tendsto (fun x => (τ x - ρ x) / β x) (inProbability P) (𝓝 0) ↔
      A.influence =ᵐ[q] F.influence ∨
      Tendsto (fun x => (w x / β x - 1/4)/√(β x)) (inProbability P) (𝓝 0) := by
  have hb := h.root_window hs
  have hW : ResponseWindow (inProbability P) w :=
    (hb.rescale hc hw).congr (hb.pos.mono fun _ hx => mul_div_cancel₀ _ hx.ne')
  have hl := readDiagram_limit h.iid h.left h.right hW
  have hd := diagram_limit h.iid h.left h.right
  have hp := sub_pos.mpr h.gap
  have ht := hs.effective horizon
  obtain ⟨R, hR⟩ := hl.high hp
  obtain ⟨S, hS⟩ := hd.high hp
  let a (x : ℕ × Ω) := chord (B.readDiagram C Xs w x) (ρ x) (τ x)
  have ha : Tendsto a (inProbability P) (𝓝 Δ) :=
    hl.chord_tail (hl.high_limit hp ht).1 (hd.high_limit hp ht).1
  let v := fun x => w x / β x
  have he : (fun x => (B.fromWBIC Xs β v x - C.fromWBIC Xs β v x -
      (B.energy (β x) Xs x - C.energy (β x) Xs x)) / β x) =ᶠ[inProbability P]
      fun x => a x * ((τ x - ρ x) / β x) := by
    filter_upwards [hR, hS, ht.eventually_ge_atTop R, ht.eventually_ge_atTop S,
      hb.pos, hW.pos, horizon.eventually_gt_atTop 0] with x hr hr' hv hu hx hx' hn
    have hn' : (x.1:ℝ) ≠ 0 := by positivity
    have h₀ : B.readDiagram C Xs w x (ρ x) = s x := (hr _ hv).1.value
    have h₁ : B.energy (β x) Xs x - C.energy (β x) Xs x = s x := (hr' _ hu).1.value
    have h₂ := read_identity (b := β) (u := v) B C Xs hn hx' hx rfl
    rw [show (x.1:ℝ) * β x = τ x from mul_div_cancel₀ _ hn'] at h₂
    unfold a
    rw [h₁, ← h₂, ← mul_div_assoc, chord_mul, h₀]
  rw [← A.prediction_iff F h.iid hb hc hw, tendsto_congr' he]
  constructor
  · intro hh
    simpa only [mul_zero] using ha.mul hh
  intro hh
  have hv := hh.div ha hp.ne'
  rw [zero_div] at hv
  refine hv.congr' ?_
  filter_upwards [ha.eventually_const_lt hp] with x hx
  rw [Pi.div_apply, mul_div_cancel_left₀ _ hx.ne']

/-- The query power uses the population gap and the log prior
advantage. It is fixed *before* the root search. One reading per
basin suffices even if the prior advantage is data-dependent. -/
theorem quarter_switch (hs : ResponseWindow (inProbability P) (fun x => s x / x.1)) :
    let w (x : ℕ × Ω) := s x / x.1 / Δ / 4
    Tendsto (fun x => (τ x - B.readRoot C Xs w s x) / β x) (inProbability P) (𝓝 0) := by
  obtain ⟨A⟩ := B.has_atlas
  obtain ⟨F⟩ := C.has_atlas
  let r := fun x => Δ * τ x / s x
  let w := fun x => s x / x.1 / Δ / 4
  have hp := sub_pos.mpr h.gap
  have hb := h.root_window hs
  have hv := h.power_precision hs
  have hr : Tendsto r (inProbability P) (𝓝 1) := by
    have hh := (hv.mul hb.zero.sqrt).add_const 1
    rw [zero_mul, zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hb.pos] with x hx
    rw [div_mul_cancel₀ _ (sqrt_pos.mpr hx).ne', sub_add_cancel]
  have he : (fun x => w x / β x) =ᶠ[inProbability P] fun x => (1/4) / r x := by
    filter_upwards [hb.pos, horizon.eventually_gt_atTop 0,
      (hs.effective horizon).eventually_gt_atTop 0] with x hx hn hs'
    change 0 < x.1 at hn
    have ht : 0 < τ x := by
      simpa using (lt_div_iff₀ (by positivity : (0:ℝ) < x.1)).mp hx
    simp only [r, w, rootPower]
    field_simp
  have hw := (tendsto_const_nhds (x := (1:ℝ)/4)).div hr one_ne_zero
  rw [div_one] at hw
  refine (h.readRoot_iff A F hs (by norm_num : (0:ℝ) < 1/4) (hw.congr' he.symm)).mpr
    (.inr ?_)
  have ht := (hv.div hr one_ne_zero).div_const (-4)
  rw [zero_div, zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [he, hr.eventually_const_lt zero_lt_one] with x hx hy
  rw [hx, Pi.div_apply]
  change (r x - 1) / √(β x) / r x / (-4) = _
  have hh : 0 < r x := hy
  field_simp
  ring

end Contest
end Locate

end Rati.SLT.Phase.Basin
