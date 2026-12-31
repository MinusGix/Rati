/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.AnnealedFace
import RatiSLT.Phase.ReadoutThreshold

/-!
# The random decision boundary under annealing

A signed prior tilt can select between any two decisions. For
each realized sample the boundary is unique. Even wrong guesses
of its scale can be ruled out by testing finitely many moments.

The normalized displacement has a Gaussian polynomial limit at
the first surviving moment. Its numerator includes the drift in
the leading weights. The denominator is the sensitivity of the
leading decision to the tilt. For the canonical tilt this is the
variance of the readout across the leading basins.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Coexistence

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory
open ReadoutThreshold

variable {I X Ω : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  {b H : ℕ × Ω → ℝ} {d : ℕ × Ω → I → ℝ}
  {a δ u v : I → ℝ} {k : ℕ} {r : ℝ}

def offset (u : I → ℝ) (r : ℝ) (i : I) := u i - r

theorem score_at_zero (a u v : I → ℝ) (r : ℝ) :
    ReadoutThreshold.score a (offset u r) v 0 = ∑ i, contrast a u r i := by
  rw [ReadoutThreshold.score_zero]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem tied (hc : Vanishes A (contrast a u r) 0) :
    ∑ i, contrast a u r i = 0 := by
  obtain ⟨_, _, he⟩ := hc
  simpa only [moment_zero] using he 0 Fin.elim0 (fun j => j.elim0) 0

/-- Divide the unnormalized slope by the leading mass. -/
def slope (a u v : I → ℝ) (r : ℝ) := ReadoutThreshold.sensitivity ((∑ i, a i)⁻¹ • a) (offset u r) v

theorem slope_eq (a u v : I → ℝ) (r : ℝ) :
    slope a u v r = (∑ i, a i * ((u i - r) * v i)) / ∑ i, a i := by
  simp only [slope, ReadoutThreshold.sensitivity, offset, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum, div_eq_inv_mul]

theorem slope_variance (a u : I → ℝ) (r : ℝ) :
    slope a u (offset u r) r = (∑ i, a i * (u i - r)^2) / ∑ i, a i := by
  simp only [slope_eq, offset, sq]

/-- Binary readouts admit a slope independent of the parameterization. -/
theorem slope_binary (hu : ∀ i, u i = 0 ∨ u i = 1)
    (ha : 0 < ∑ i, a i) (hz : ∑ i, contrast a u r i = 0) :
    slope a u (offset u r) r = r * (1 - r) := by
  rw [slope_variance, div_eq_iff ha.ne']
  have he (i : I) : a i * (u i - r)^2 = r * (1 - r) * a i + (1 - 2*r) * contrast a u r i := by
    unfold contrast
    rcases hu i with hi|hi <;> rw [hi] <;> ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero]

namespace Balance

variable (h : Balance D Xs P b H d k a δ) (hiid : IsIIDSample q Xs P)
  (hb : MomentWindow (inProbability P) b k) (hk : 0 < k)

include h hb hk

theorem nonneg (i : I) : 0 ≤ a i :=
  ge_of_tendsto (h.reference_limit hb hk i) (.of_forall fun _ =>
    (mul_pos (exp_pos _) ((D i).population_pos _)).le)

/-- A contrast visible at a positive order admits a canonical
switch for every finite dataset. -/
theorem crosses (hc : First A (contrast a u r) k) : Crosses a (offset u r) (offset u r) := by
  have hz := score_at_zero a u (offset u r) r
  rw [ReadoutThreshold.score_zero, tied (hc.lower 0 hk)] at hz
  refine canonical (h.nonneg hb hk) hz ?_
  by_contra! he
  apply hc.visible
  have ht (i : I) : contrast a u r i = 0 := by
    rcases (h.nonneg hb hk i).eq_or_lt with hi|hi
    · rw [contrast, ← hi, mul_zero]
    exact mul_eq_zero_of_left (he i hi) _
  exact ⟨univ, univ_mem, fun _ _ _ _ => by simp [moment, ht]⟩

include hiid in
theorem weight_limit (A : ∀ i, (D i).Atlas) (i : I) :
    Tendsto (fun x => weight D Xs b H d x i) (inProbability P) (𝓝 (a i)) := by
  simpa only [weight, mul_one] using (h.reference_limit hb hk i).mul
    ((A i).factor_limit hiid hb.zero hb.scale)

variable [Nonempty I]

include hiid in
theorem probabilities (A : ∀ i, (D i).Atlas) (i : I) :
    Tendsto (fun x : ℕ × Ω => empirical D Xs b d x.1 x.2 i) (inProbability P)
      (𝓝 (((∑ j, a j)⁻¹ • a) i)) := by
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  exact ((h.weight_limit hiid hb hk A i).div (h.total_limit hiid hb hk A) h.mass.ne').congr'
    ((valid hiid D).mono fun _ hv => (empirical_eq hv _ _ _ i).symm)

end Balance

variable [Nonempty I]

/-- Shift the prior charge by a multiple of a signed tilt. -/
def tilted (d : ℕ × Ω → I → ℝ) (v : I → ℝ) (t : ℝ) (x : ℕ × Ω) := shifted (d x) v t

def boundary (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (u v : I → ℝ) (r : ℝ) (x : ℕ × Ω) :=
  threshold (energies D (b x) Xs x + d x) (offset u r) v

def displacement (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (k : ℕ) (u v : I → ℝ) (r : ℝ) (x : ℕ × Ω) :=
  boundary D Xs b d u v r x / scale b k x

theorem signed_posterior (F u : I → ℝ) (r : ℝ) :
    read (offset u r) (posterior F).prob = read u (posterior F).prob - r := by
  simp only [read, offset, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    (posterior F).sum_eq_one, mul_one]

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
/-- Exact three-way decision on the empirical posterior. The
prior multiplier for basin i is exp(t vᵢ). -/
theorem decision (hv : Crosses a (offset u r) v)
    (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (x : ℕ × Ω) (t : ℝ) :
    let y := read u (empirical D Xs b (tilted d v t) x.1 x.2)
    let θ := boundary D Xs b d u v r x
    (y < r ↔ t < θ) ∧ (y = r ↔ t = θ) ∧ (r < y ↔ θ < t) := by
  let F := energies D (b x) Xs x + d x
  have he : energies D (b x) Xs x + tilted d v t x = shifted F v t := by
    funext i
    simp only [F, tilted, shifted, Pi.add_apply, add_sub_assoc]
  have ht := hv.posterior_switch F t
  have hs : advantage F (offset u r) v t = read u (posterior (shifted F v t)).prob - r :=
    signed_posterior _ _ _
  rw [hs, sub_neg, sub_eq_zero, sub_pos] at ht
  simp only [empirical, he]
  exact ht

namespace Balance

variable (h : Balance D Xs P b H d k a δ) (hiid : IsIIDSample q Xs P)
  (hb : MomentWindow (inProbability P) b k) (hk : 0 < k) (g : ChartLaw A Xs P μ)
  (hv : Crosses a (offset u r) v)

include hv

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem secant_identity (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (k : ℕ) (x : ℕ × Ω) :
    displacement D Xs b d k u v r x * secant (empirical D Xs b d x.1 x.2)
      (offset u r) v (boundary D Xs b d u v r x) = -scaled D Xs b d k u r x := by
  rw [displacement, div_mul_eq_mul_div, scaled, ← neg_div]
  let F := energies D (b x) Xs x + d x
  have ht := (hv.positive (posterior_pos F)).displacement
  rw [score_at_zero] at ht
  have hs : ∑ i, contrast (posterior F).prob u r i = read u (posterior F).prob - r :=
    signed_posterior _ _ _
  rw [hs] at ht
  exact congrArg (· / scale b k x) ht

include h in
omit [Nonempty I] [IsProbabilityMeasure q] in
theorem positive_slope : 0 < slope a u v r :=
  (hv.rescale (inv_pos.mpr h.mass)).sensitivity_pos

include h hiid hb hk

theorem zero_boundary (hc : Vanishes A (contrast a u r) 0) :
    Tendsto (boundary D Xs b d u v r) (inProbability P) (𝓝 0) := by
  have hv' := hv.rescale (inv_pos.mpr h.mass)
  have ht := hv'.cut_tendsto (h.probabilities hiid hb hk A)
    (.of_forall fun _ => hv.positive (posterior_pos _))
  rw [← hv'.eq.mp (by rw [score_smul, score_at_zero, tied hc, mul_zero] :
    ReadoutThreshold.score _ _ _ 0 = 0)] at ht
  exact ht

omit hv in
theorem secant_limit (A : ∀ i, (D i).Atlas)
    (ht : Tendsto (boundary D Xs b d u v r) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => secant (empirical D Xs b d x.1 x.2) (offset u r) v
      (boundary D Xs b d u v r x)) (inProbability P) (𝓝 (slope a u v r)) :=
  secant_tendsto (h.probabilities hiid hb hk A) ht _ _

include g

/-- No prior assumption on the center. Tightness of the boundary
forces an order-zero tie as well as all intervening cancellations. -/
theorem displacement_tight_iff :
    Tight P (displacement D Xs b d k u v r) ↔ ∀ j < k, Vanishes A (contrast a u r) j := by
  constructor
  · intro ht
    have hz : Tendsto (boundary D Xs b d u v r) (inProbability P) (𝓝 0) := by
      refine (ht.mul_vanishing (scale_small hb hk)).congr' ?_
      filter_upwards [scale_pos hb k] with x hx
      rw [displacement, div_mul_cancel₀ _ hx.ne']
    have hs := h.secant_limit hiid hb hk A hz
    apply (h.tight_iff hiid hb hk g).mp
    refine (ht.mul (Tight.bounded (hs.abs.eventually_le_const (lt_add_one _)))).neg.congr ?_
    exact .of_forall fun x => by dsimp only; rw [secant_identity hv, neg_neg]
  intro hc
  have ht := (h.tight_iff hiid hb hk g).mpr hc
  have hs := h.secant_limit hiid hb hk A (h.zero_boundary hiid hb hk hv (hc 0 hk))
  have hp := h.positive_slope hv
  refine (ht.neg.mul (Tight.bounded ((hs.inv₀ hp.ne').abs.eventually_le_const
    (lt_add_one _)))).congr ?_
  filter_upwards [hs.eventually_const_lt hp] with x hx
  rw [← secant_identity hv, mul_inv_cancel_right₀ hx.ne']

/-- Uniformly applicable to a data-dependent temperature and
charges. The two fluctuations come from the same sample. -/
theorem displacement_track (hc : ∀ j < k, Vanishes A (contrast a u r) j) :
    Tendsto (fun x => displacement D Xs b d k u v r x -
      -limit A a δ u r k (fields A Xs x.1 x.2) / slope a u v r) (inProbability P) (𝓝 0) := by
  have ht := (h.displacement_tight_iff hiid hb hk g hv).mpr hc
  have hs := (h.secant_limit hiid hb hk A
    (h.zero_boundary hiid hb hk hv (hc 0 hk))).const_sub (slope a u v r)
  rw [sub_self] at hs
  have he := ((ht.mul_vanishing hs).sub (h.track hiid hb hk g hc)).div_const (slope a u v r)
  rw [sub_zero, zero_div] at he
  refine he.congr fun x => ?_
  rw [mul_sub, secant_identity hv]
  have := h.positive_slope hv
  field_simp
  ring

/-- The same observation tensor controls the readout and its
phase boundary. -/
def shift (A : ∀ i, (D i).Atlas) (a δ u v : I → ℝ) (r : ℝ) (k : ℕ) (z : ChartSpace A) :=
  -limit A a δ u r k z / slope a u v r

omit h hiid hb hk g hv [Nonempty I] in
theorem continuous_shift (A : ∀ i, (D i).Atlas) (a δ u v : I → ℝ) (r : ℝ) (k : ℕ) :
    Continuous (shift A a δ u v r k) :=
  (continuous_limit A a δ u r k).neg.div_const _

omit hb [Nonempty I] in
theorem shift_density :
    μ.map (shift A a δ u v r k) ≪ volume ↔ ¬ Vanishes A (contrast a u r) k := by
  have ht : Rotation.AlongArcs (shift A a δ u v r k) :=
    fun x y t ht => ((arc_limit A a δ u r k x y t ht).neg).div_const
  rw [g.density_iff_nonconstant (continuous_shift _ _ _ _ _ _ _) ht,
    ← h.limit_iff hiid hk g]
  simp only [shift, div_left_inj₀ (h.positive_slope hv).ne', neg_inj]

omit g in
/-- Exact deterministic limit test for the scaled boundary. -/
theorem displacement_iff (A : ∀ i, (D i).Atlas) (y : ℝ) :
    Tendsto (displacement D Xs b d k u v r) (inProbability P) (𝓝 y) ↔
      (∀ j ≤ k, Vanishes A (contrast a u r) j) ∧
        y = -(drift δ u r / ∑ i, a i) / slope a u v r := by
  obtain ⟨μ, hμ, g⟩ := chart_law A hiid
  have he := Blocks.deterministic
    (g.limit.continuous_comp (g := shift A a δ u v r k) (continuous_shift _ _ _ _ _ _ _)) y
  change Tendsto (fun x : ℕ × Ω => shift A a δ u v r k (fields A Xs x.1 x.2))
    (inProbability P) (𝓝 y) ↔ ∀ᵐ z ∂μ, shift A a δ u v r k z = y at he
  rw [g.deterministic_iff (continuous_shift _ _ _ _ _ _ _)] at he
  have hc : (∀ᵐ z ∂μ, shift A a δ u v r k z = shift A a δ u v r k 0) ↔
      Vanishes A (contrast a u r) k := by
    simpa only [shift, div_left_inj₀ (h.positive_slope hv).ne', neg_inj] using
      h.limit_iff (u := u) (r := r) hiid hk g
  rw [hc, shift, at_zero _ _ _ _ _ hk] at he
  constructor
  · intro ht
    have hl := (h.displacement_tight_iff hiid hb hk g hv).mp
      (Tight.bounded (ht.abs.eventually_le_const (lt_add_one _)))
    have hz := ht.sub (h.displacement_track hiid hb hk g hv hl)
    simp only [sub_zero, sub_sub_cancel] at hz
    obtain ⟨hk', hy⟩ := he.mp hz
    exact ⟨fun j hj => hj.eq_or_lt.elim (fun hh => hh.symm ▸ hk') (hl j), hy⟩
  rintro ⟨hw, hy⟩
  have ht := (h.displacement_track hiid hb hk g hv (fun j hj => hw j hj.le)).add
    (he.mpr ⟨hw k le_rfl, hy⟩)
  simpa only [shift, sub_add_cancel, zero_add] using ht

variable (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
  (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)

include hm hd

omit h hb hk g [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_displacement (k n : ℕ) :
    AEMeasurable (fun ω => displacement D Xs b d k u v r (n, ω)) P := by
  have hx : AEMeasurable (fun ω => energies D (b (n, ω)) Xs (n, ω) + d (n, ω)) P :=
    AEMeasurable.of_eval fun i =>
      (adaptive_energy_measurable (D i).standing.measurable (D i).prior_integrable
        hiid (hm n) n).add (hd i n)
  exact (hv.continuous_threshold.measurable.comp_aemeasurable hx).div
    ((hm n).sqrt.pow_const _)

theorem displacement_law (hc : ∀ j < k, Vanishes A (contrast a u r) j) :
    TendstoInDistribution (fun n ω => displacement D Xs b d k u v r (n, ω)) atTop
      (shift A a δ u v r k) (fun _ => P) μ := by
  have ht := g.limit.continuous_comp (continuous_shift A a δ u v r k)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    (tendsto_inProbability_iff.mp (h.displacement_track hiid hb hk g hv hc))
    (measurable_displacement hiid hv hm hd k)

/-- Simultaneous calibration at all deterministic cutoffs, including
cutoffs that move with sample size. -/
theorem displacement_uniform (hc : First A (contrast a u r) k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, |P.real {ω | displacement D Xs b d k u v r (n, ω) ≤ t} -
      cdf (μ.map (shift A a δ u v r k)) t| < ε :=
  uniform_cdf (h.displacement_law hiid hb hk g hv hm hd hc.lower)
    (fun t => (h.shift_density hiid hk g hv).mpr hc.visible (measure_singleton t)) hε

/-- A moving prior whose tilt is measured at the response scale.
The nonstrict decision at each sample includes exact ties. -/
theorem decision_probability (hc : First A (contrast a u r) k) (t : ℝ) :
    Tendsto (fun n => P.real {ω | r ≤ read u
      (empirical D Xs b (tilted d v (scale b k (n, ω) * t)) n ω)})
      atTop (𝓝 (cdf (μ.map (shift A a δ u v r k)) t)) := by
  have ht : Tendsto (fun n => P.real {ω | displacement D Xs b d k u v r (n, ω) ≤ t})
      atTop (𝓝 (cdf (μ.map (shift A a δ u v r k)) t)) :=
    Metric.tendsto_nhds.mpr fun _ hε => (h.displacement_uniform hiid hb hk g hv hm hd hc hε).mono
      fun _ he => by rw [Real.dist_eq]; exact he t
  refine Contact.probability_transfer ?_ ht
  filter_upwards [scale_pos hb k] with x hx
  simp only [Prod.mk.eta, displacement, div_le_iff₀ hx, mul_comm t]
  exact not_lt.symm.trans ((not_congr (decision hv D Xs b d x (scale b k x * t)).1).symm.trans
    not_lt)

omit hv in
/-- With zero signed drift, every odd order gives equal asymptotic
probability to the two strict decisions. -/
theorem odd_win (hc : First A (contrast a u r) k) (ho : Odd k) (hz : drift δ u r = 0) :
    Tendsto (fun n => P.real {ω | r < read u (empirical D Xs b d n ω)})
      atTop (𝓝 (1 / 2)) := by
  let L := limit A a δ u r k
  have hm' := (continuous_limit A a δ u r k).measurable
  have ht := h.law hiid hb hk g hm hd hc.lower
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hm'.aemeasurable).mpr inferInstance
  have hl : TendstoInDistribution (fun n ω => scaled D Xs b d k u r (n, ω)) atTop id
      (fun _ => P) (μ.map L) :=
    ⟨ht.forall_aemeasurable, aemeasurable_id, by simpa only [Measure.map_id] using ht.tendsto⟩
  have he : (μ.map L).real (Ioi 0) = 1 / 2 := by
    rw [← odd_half g hiid ho hc.visible, measureReal_def, measureReal_def,
      Measure.map_apply hm' measurableSet_Ioi,
      Measure.map_apply (continuous_moment _ _ _).measurable measurableSet_Ioi]
    have hp : 0 < (k.factorial : ℝ) := by positivity
    simp only [Set.preimage, mem_Ioi, limit, hz, add_zero, lt_div_iff₀ h.mass, lt_div_iff₀ hp,
      zero_mul]
  rw [← he]
  refine Contact.probability_transfer ?_
    (probability_win ((h.density hiid hk g).mpr hc.visible (measure_singleton _)) hl)
  filter_upwards [scale_pos hb k] with x hx
  simp only [Prod.mk.eta, scaled, lt_div_iff₀ hx, zero_mul, sub_pos]

end Balance
end Rati.SLT.Phase.Basin.Coexistence
