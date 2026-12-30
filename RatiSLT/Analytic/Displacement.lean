/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Diagram

/-!
# Fluctuations of the global switch

Center the empirical crossing by its *exact* population location,
rather than truncating the expansion in log prior odds. At the
reference fluctuation scale this works for every diverging shift,
including powers going to infinity. At the singular fluctuation
scale we retain the exact population Laplace transforms, replacing
the reference losses by their empirical values. Both shifts use the
same data and the two Gaussian terms can be correlated.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Real Set SingularLearningTheory
open Diagram

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} {x : ℕ × Ω} {B C : Basin q}

/-- Approximate the empirical energy by the exact population integral
with the empirical reference loss. -/
def fitted (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (t : ℝ) :=
  B.profileEnergy t + t * (B.fit Xs x - B.loss)

omit [IsProbabilityMeasure q] in
theorem fitted_eq (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (t : ℝ) :
    B.fitted Xs x t = t * B.fit Xs x - log (B.population t) := by
  rw [fitted, profileEnergy_eq]
  ring

theorem population_pos (B : Basin q) (t : ℝ) : 0 < B.population t := by
  rw [B.population_eq]
  exact integral_prior_pos (B := B) B.standing.conditionI.continuousOn_K t

omit [IsProbabilityMeasure q] in
theorem Valid.sample_error (hv : B.Valid Xs x) (hn : 0 < x.1) (t : ℝ) :
    B.sampleEnergy Xs x t - B.fitted Xs x t =
      log (B.population t) - log (B.relative (t/x.1) Xs x) := by
  rw [sampleEnergy, hv.energy_identity, fitted_eq, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity : (x.1:ℝ) ≠ 0)]
  ring

private def logStep (B : Basin q) (t a n : ℝ) :=
  (log (B.population t) - log (B.population (t * (1 + a / √n)))) * √n / t

private theorem slack {n t D ε : ℝ} (hn : 0 < n) (ht : 0 < t) (hd : 0 ≤ D)
    (he : 0 < ε) :
    D / (4 * ((D+1)/ε / √n)) * (t/n) ≤ ε/2 * t / √n := by
  field_simp
  rw [sq_sqrt hn.le]
  nlinarith

/-- No expansion at a fixed inverse temperature would by itself
control this comparison for superlinear t. -/
private theorem trap {D t ε : ℝ} (hv : B.Valid Xs x) (hd : B.Deviation Xs x D)
    (hn : 0 < x.1) (hp : 0 ≤ D) (ht : 0 < t) (he : 0 < ε) :
    logStep B t (-((D+1)/ε)) x.1 - ε/2 ≤
      (B.sampleEnergy Xs x t - B.fitted Xs x t) * √x.1 / t ∧
    (B.sampleEnergy Xs x t - B.fitted Xs x t) * √x.1 / t ≤
      logStep B t ((D+1)/ε) x.1 + ε/2 := by
  have hn' : 0 < (x.1:ℝ) := by positivity
  have hs : 0 < √(x.1:ℝ) := by positivity
  obtain ⟨hl, hu⟩ := B.partition_bounds_with_slack hv hd hp (by positivity)
    (by positivity) (slack hn' ht hp he)
  rw [mul_div_cancel₀ _ hn'.ne'] at hl hu
  have h₁ := Real.log_le_log (mul_pos (exp_pos _) (B.population_pos _)) hl
  have h₂ := Real.log_le_log (hv.positive _) hu
  rw [log_mul (exp_ne_zero _) (B.population_pos _).ne', log_exp] at h₁ h₂
  have hc : ε/2 * t / √x.1 * √x.1 / t = ε/2 := by
    rw [div_mul_cancel₀ _ hs.ne', mul_div_cancel_right₀ _ ht.ne']
  have hh {a b : ℝ} (h : a ≤ b) : a * √x.1 / t ≤ b * √x.1 / t :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hs.le) ht.le
  rw [hv.sample_error hn, logStep, logStep, neg_div, ← sub_eq_add_neg]
  constructor
  · linear_combination hh h₂ + hc
  · linear_combination hh h₁ + hc

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {u s : ℕ × Ω → ℝ}

/-- The population correction has derivative vanishing at infinity.
Perturb the argument by a tight multiple of its relative standard
error. No rate assumption on the population Laplace asymptotics. -/
private theorem logStep_limit (B : Basin q) (hu : Tendsto u (inProbability P) atTop)
    {a : ℕ × Ω → ℝ} (ha : Tight P a) :
    Tendsto (fun x => logStep B (u x) (a x) x.1) (inProbability P) (𝓝 0) := by
  have hz := ha.mul_vanishing (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
    (Contest.root_scale (P := P)))
  simp only [mul_one_div] at hz
  have hh := hz.const_add 1
  rw [add_zero] at hh
  have hv := hu.atTop_mul_pos one_pos hh
  have ht := (B.population_profile.stationary (inProbability P)).chord_tail hu hv
  have hl := ht.sub_const B.loss
  rw [sub_self] at hl
  refine (ha.mul_vanishing hl).congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0, Contest.root_scale.eventually_gt_atTop 0] with x hx hn
  let v := u x * (1 + a x / √x.1)
  have he := chord_mul B.profileEnergy (u x) v
  rw [profileEnergy_eq, profileEnergy_eq] at he
  have hs : (v - u x) * √x.1 = u x * a x := by unfold v; field_simp; ring
  change a x * (chord B.profileEnergy (u x) v - B.loss) =
    (log (B.population (u x)) - log (B.population v)) * √x.1 / u x
  rw [eq_div_iff hx.ne']
  linear_combination √x.1 * he - (chord B.profileEnergy (u x) v - B.loss) * hs

/-- Reference-scale expansion for arbitrary adaptive effective sizes
going to infinity. In particular this includes unbounded powers and
the entire range of slowly diverging sizes. -/
theorem reference_scale (B : Basin q) (hiid : IsIIDSample q Xs P)
    (hu : Tendsto u (inProbability P) atTop) :
    Tendsto (fun x => (B.sampleEnergy Xs x (u x) - B.fitted Xs x (u x)) * √x.1 / u x)
      (inProbability P) (𝓝 0) := by
  obtain ⟨D, hD, hp, hd⟩ := B.deviation_tight hiid
  have h₁ : ∀ᶠ x in inProbability P, B.Valid Xs x ∧ 0 < x.1 ∧ B.Deviation Xs x (D x) :=
    eventually_of_ae ((eventually_gt_atTop 0).mono fun n hn =>
      ((B.ae_valid hiid).and hd).mono fun ω h => ⟨h.1 n, hn, h.2 n hn⟩)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ha := (hD.add (Tight.bounded (U := fun _ => 1) (K := 1)
    (Eventually.of_forall fun _ => by norm_num))).div_const he
  filter_upwards [h₁, hu.eventually_gt_atTop 0,
    (logStep_limit B hu ha).eventually (gt_mem_nhds (half_pos he)),
    (logStep_limit B hu ha.neg).eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos he)))]
    with x hx ht hh hl
  obtain ⟨h₂, h₃⟩ := trap hx.1 hx.2.2 hx.2.1 (hp x) ht he
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-! ## Inverting the global curve -/

/-- Replace a random slope by its nonzero limit in a linear expansion. -/
theorem pullback_noise {v a y : ℕ × Ω → ℝ} {d : ℝ} (hd : d ≠ 0)
    (ha : Tendsto a (inProbability P) (𝓝 d)) (hy : Tight P y)
    (he : Tendsto (fun x => a x * v x - y x) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => d * v x - y x) (inProbability P) (𝓝 0) := by
  have hr := (tendsto_const_nhds (x := d)).div ha hd
  rw [div_self hd] at hr
  have hs := hr.sub_const 1
  rw [sub_self] at hs
  have ht := (he.mul hr).add (hy.mul_vanishing hs)
  rw [zero_mul, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [ha.eventually_ne hd] with x hx
  simp only [Pi.div_apply]
  field_simp
  ring

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_populationRoot (B C : Basin q) {r : Ω → ℝ} (hr : AEMeasurable r P) :
    AEMeasurable (fun ω => B.populationRoot C (r ω)) P :=
  Crossing.measurable_cut (E := fun ω t => B.diagram C t - r ω)
    (hr.div_const _) (fun _ => aemeasurable_const.sub hr)

/-- Displacement from the exact population threshold, in the
reference unit τ(r)/(d√n). -/
def referenceMove (B C : Basin q) (Xs : ℕ → Ω → X) (s : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  (B.loss-C.loss) * ((B.empiricalRoot C Xs s x - B.populationRoot C (s x)) * √x.1 /
    B.populationRoot C (s x))

namespace Contest

variable (h : B.Contest C Xs P)
include h

theorem roots_top (hs : Tendsto s (inProbability P) atTop) :
    Tendsto (fun x => B.populationRoot C (s x)) (inProbability P) atTop ∧
    Tendsto (B.empiricalRoot C Xs s) (inProbability P) atTop := by
  have hp := sub_pos.mpr h.gap
  have hl := diagram_limit h.iid h.left h.right
  exact ⟨((hl.stationary (inProbability P)).high_limit hp hs).1, (hl.high_limit hp hs).1⟩

/-- Exact leading shift even for adaptive prior log odds much smaller
than log n or much larger than n. -/
theorem reference_limit (hs : Tendsto s (inProbability P) atTop) :
    Tendsto (fun x => B.referenceMove C Xs s x - B.fitNoise C Xs x)
      (inProbability P) (𝓝 0) := by
  let t := fun x => B.populationRoot C (s x)
  let v := B.empiricalRoot C Xs s
  obtain ⟨ht, hv⟩ := h.roots_top hs
  have hl := diagram_limit h.iid h.left h.right
  have hp := sub_pos.mpr h.gap
  have hch := hl.chord_tail ht hv
  refine pullback_noise (v := fun x => (v x-t x)*√x.1/t x) hp.ne' hch h.fit_tight ?_
  have he := (C.reference_scale h.iid ht).sub (B.reference_scale h.iid ht)
  rw [sub_zero] at he
  obtain ⟨R, hR⟩ := global_switch h.iid h.left h.right h.gap
  refine he.congr' ?_
  filter_upwards [hR, hs.eventually_ge_atTop R, hs.eventually (population_crossing h.gap).1,
    ht.eventually_gt_atTop 0] with x hx hr hl ht'
  have hm : t x ≠ 0 := ht'.ne'
  have hc := chord_mul (B.sampleDiagram C Xs x) (t x) (v x)
  have h₁ : B.sampleDiagram C Xs x (v x) = s x := (hx _ hr).value
  have h₂ : B.diagram C (t x) = s x := hl.value
  rw [h₁, ← h₂] at hc
  simp only [diagram, sampleDiagram, Pi.sub_apply] at hc
  change (C.sampleEnergy Xs x (t x) - C.fitted Xs x (t x)) * √x.1 / t x -
    (B.sampleEnergy Xs x (t x) - B.fitted Xs x (t x)) * √x.1 / t x =
    chord (B.sampleDiagram C Xs x) (t x) (v x) * ((v x-t x)*√x.1/t x) -
      B.fitNoise C Xs x
  rw [← mul_div_assoc, ← mul_assoc, sampleDiagram, hc]
  simp only [fitted, fitNoise]
  field_simp
  ring

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_referenceMove {n : ℕ} (hs : AEMeasurable (fun ω => s (n, ω)) P) :
    AEMeasurable (fun ω => B.referenceMove C Xs s (n, ω)) P := by
  have hm := B.measurable_populationRoot C hs
  exact ((((B.measurable_empiricalRoot C h.iid s n hs).sub hm).mul_const (√n)).div hm).const_mul _

/-- The shift is asymptotically normal. An adaptive design need not
have a limiting growth rate relative to n. -/
theorem reference_clt (hs : Tendsto s (inProbability P) atTop)
    (hm : ∀ n, AEMeasurable (fun ω => s (n, ω)) P) :
    TendstoInDistribution (fun n ω => B.referenceMove C Xs s (n, ω)) atTop id (fun _ => P)
      (gaussianReal 0 Var[B.contrast C; q].toNNReal) := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h.fit_clt ?_
    (fun n => h.measurable_referenceMove (hm n))
  exact tendsto_inProbability_iff.mp (h.reference_limit hs)

end Contest

/-! ## Centering at the exact Laplace transform -/

/-- Linearization of a log ratio by the two tangent inequalities. -/
theorem log_delta {Z W a y : ℕ × Ω → ℝ} {A : ℝ}
    (hp : 0 < A) (hz : Tendsto Z (inProbability P) (𝓝 A))
    (hw : Tendsto W (inProbability P) (𝓝 A)) (ha : ∀ᶠ x in inProbability P, 0 < a x)
    (hy : Tight P y)
    (he : Tendsto (fun x => (Z x - W x) / a x - A * y x) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => (log (Z x) - log (W x)) / a x - y x) (inProbability P) (𝓝 0) := by
  have h (V : ℕ × Ω → ℝ) (hv : Tendsto V (inProbability P) (𝓝 A)) :
      Tendsto (fun x => (Z x - W x) / V x / a x - y x) (inProbability P) (𝓝 0) := by
    have hr := (tendsto_const_nhds (x := A)).div hv hp.ne'
    rw [div_self hp.ne'] at hr
    have hs := hr.sub_const 1
    rw [sub_self] at hs
    have ht := (he.div hv hp.ne').add (hy.mul_vanishing hs)
    rw [zero_div, add_zero] at ht
    refine ht.congr fun x => ?_
    simp only [Pi.div_apply]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h Z hz) (h W hw) ?_ ?_
  · filter_upwards [hz.eventually (lt_mem_nhds hp), hw.eventually (lt_mem_nhds hp), ha]
      with x hZ hW hA
    have h₁ := log_le_sub_one_of_pos (div_pos hW hZ)
    rw [log_div hW.ne' hZ.ne'] at h₁
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ hA.le
    rw [sub_div, div_self hZ.ne']
    linarith
  filter_upwards [hz.eventually (lt_mem_nhds hp), hw.eventually (lt_mem_nhds hp), ha]
    with x hZ hW hA
  have h₁ := log_le_sub_one_of_pos (div_pos hZ hW)
  rw [log_div hZ.ne' hW.ne'] at h₁
  apply sub_le_sub_right
  apply div_le_div_of_nonneg_right _ hA.le
  rw [sub_div, div_self hW.ne']
  exact h₁

namespace Atlas

open Perturbation

variable (A : B.Atlas) {b : ℕ × Ω → ℝ}

local notation "L" => laplaceScale B.lam B.m

omit [MeasurableSpace Ω] in
/-- Keeping the exact deterministic integral prevents the radial
error on the unit insertion from being divided by √β. -/
private theorem linear_control {M D : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ (Xs : ℕ → Ω → X) x,
      A.Control Xs x M D (A.field Xs x) → ∀ β : ℝ, t = x.1 * β → 0 < β → β ≤ 1 →
      |(B.relative β Xs x / L t - B.population t / L t) / √β -
        B.amplitude * (2 * A.score Xs x)| ≤ C * (√β + 1/log t) := by
  obtain ⟨c, hc, h₁⟩ := A.expansion (Ω := Ω) hm hd
  have hv := B.population_scaled (tendsto_id : Tendsto (@id ℝ) atTop atTop)
    tendsto_const_nhds (show (0 : ℝ) < 1/2 by norm_num)
  let R := B.amplitude * (1/2 : ℝ) ^ (-B.lam) + 1
  have hh : 0 < R := by have := B.amplitude_pos; unfold R; positivity
  let S := 64 * D * exp D * R
  have hs : 0 ≤ S := by unfold S; positivity
  refine ⟨S+c, add_nonneg hs hc, ?_⟩
  filter_upwards [h₁, hv.eventually_le_const (show B.amplitude * (1/2 : ℝ) ^ (-B.lam) < R by
    unfold R; linarith), eventually_gt_atTop 1] with t ht hp ht' Xs x hx β htβ hb hb'
  have he := integrated hx.valid hx.deviation hd hb.le hb' htβ ht'
    (by norm_num : |(1:ℝ)| ≤ 1) (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(0:ℝ)| ≤ 1)
  have hbnd : 64 * D * exp D * β * (B.population (t * (1/2)) / L t) ≤ S * β := by
    refine (mul_le_mul_of_nonneg_left hp (show 0 ≤ 64 * D * exp D * β by positivity)).trans_eq ?_
    unfold S
    ring
  have hlin := (ht Xs x _ hx).fluctuation
  have hu : B.moment 0 t 1 = B.population t / L t := by
    simp only [moment, rpow_zero, Pi.one_apply, one_mul, population,
      SingularLearningTheory.laplaceIntegral, mul_one, div_eq_inv_mul]
  have hr : raw B Xs x t 1 0 0 = B.relative β Xs x / L t := htβ.symm ▸ raw_one B Xs x β
  simp only [hr, linear, hu, one_mul, zero_mul, add_zero, sub_zero] at he
  have he' := he.trans hbnd
  have h₃ : |(B.relative β Xs x / L t - B.population t / L t) / √β -
      B.moment (1/2) t (B.perturbation Xs x)| ≤ S * √β := by
    rw [div_sub' (by positivity : √β ≠ 0)]
    rw [abs_div, abs_of_pos (sqrt_pos.mpr hb), div_le_iff₀ (by positivity), mul_assoc,
      mul_self_sqrt hb.le, sub_sub]
    exact he'
  have heq : B.amplitude * (2 * A.score Xs x) = A.responseCoefficient (A.field Xs x) := by
    have := B.amplitude_pos
    rw [score, correction_eq]
    field_simp
  rw [heq]
  refine (abs_sub_le _ _ _).trans ((add_le_add h₃ hlin).trans ?_)
  have hl : 0 < 1/log t := by have := log_pos ht'; positivity
  rw [div_eq_mul_one_div c]
  nlinarith [mul_nonneg hs hl.le, mul_nonneg hc (sqrt_nonneg β)]

theorem relative_response (hiid : IsIIDSample q Xs P)
    (hb : Tendsto b (inProbability P) (𝓝 0))
    (ht : Tendsto (fun x => x.1 * b x) (inProbability P) atTop) :
    Tendsto (fun x =>
      (B.relative (b x) Xs x / L (x.1*b x) - B.population (x.1*b x) / L (x.1*b x)) / √(b x) -
        B.amplitude * (2 * A.score Xs x)) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_inProbability.mpr fun δ hδ => ?_
  obtain ⟨M, hm, D, hd, hD⟩ := A.control hiid (half_pos hδ)
  obtain ⟨C, hc, hC⟩ := A.linear_control (Ω := Ω) hm hd
  have hlim := (hb.sqrt.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_log_atTop.comp ht))).const_mul C
  rw [sqrt_zero, add_zero, mul_zero] at hlim
  have hs := ((ht.eventually hC).and ((B.tempering hiid hb ht).pos.and
    ((hb.eventually_le_const zero_lt_one).and (hlim.eventually (gt_mem_nhds he)))))
  filter_upwards [hD, eventually_inProbability.mp hs _ (half_pos hδ)] with n hn hu
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hu).trans_eq (add_halves δ)))
  intro ω hw
  refine or_iff_not_imp_left.mpr fun hx h => hw ?_
  rw [Real.dist_eq, sub_zero]
  exact (h.1 Xs (n, ω) (not_not.mp hx) _ rfl h.2.1 h.2.2.1).trans_lt h.2.2.2

/-- Empirical singular displacement in exact population coordinates.
No lower bound on β log n is needed for this centering. -/
theorem fitted_response (hiid : IsIIDSample q Xs P)
    (ht : Tendsto u (inProbability P) atTop)
    (hb : Tendsto (fun x => u x / x.1) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => (B.fitted Xs x (u x) - B.sampleEnergy Xs x (u x)) /
      (2*√(u x / x.1)) - A.score Xs x) (inProbability P) (𝓝 0) := by
  let β := fun x => u x / x.1
  have hn := (horizon (P := P)).eventually_gt_atTop 0
  have hs : Tendsto (fun x => x.1 * β x) (inProbability P) atTop := by
    refine ht.congr' ?_
    filter_upwards [hn] with x hx
    exact (mul_div_cancel₀ _ (by positivity : (x.1:ℝ) ≠ 0)).symm
  have h := B.tempering hiid hb hs
  have hy := (Tight.bounded (U := fun _ => 2) (K := 2)
    (Eventually.of_forall fun _ => by norm_num)).mul (A.score_tight hiid)
  have hv := log_delta (a := fun x => √(β x)) B.amplitude_pos h.relative_limit
    (B.amplitude_limit.comp hs) (h.pos.mono fun _ hh => sqrt_pos.mpr hh)
    hy (A.relative_response hiid hb hs)
  have hl := hv.div_const 2
  rw [zero_div] at hl
  refine hl.congr' ?_
  filter_upwards [h.valid, h.positive, hs.eventually_gt_atTop 1, hn] with x hx hp hh hn'
  have hs' := (laplaceScale_pos (lam := B.lam) (theta := B.m) hh).ne'
  unfold β at hs' ⊢
  simp only [Function.comp_apply, log_div hp.ne' hs', log_div (B.population_pos _).ne' hs']
  rw [mul_div_cancel₀ _ (by positivity : (x.1:ℝ) ≠ 0), ← neg_sub (B.sampleEnergy Xs x (u x)),
    hx.sample_error hn']
  ring

end Atlas

/-- A curve with the population normalization and measured reference. -/
theorem fitted_profile (B : Basin q) (hiid : IsIIDSample q Xs P) (hi : Integrable B.reference q) :
    ProfileLimit (inProbability P) B.profileEnergy (B.fitted Xs) B.loss := by
  have hc := curve_regular (B := B) B.standing.conditionI.continuousOn_K B.loss
  have hp := B.population_profile.stationary (inProbability P)
  have hh := (B.fit_tendsto hiid hi).sub_const B.loss
  rw [sub_self] at hh
  refine ProfileLimit.of_concave hc.1 hc.2 B.profile_rate ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x => by
      have he : B.fitted Xs x = B.curve (excessLoss q B.p B.w₀) (B.fit Xs x) := by
        ext t
        rw [fitted_eq, population_eq]
        rfl
      rw [he]
      have hv := curve_regular (B := B) B.standing.conditionI.continuousOn_K (B.fit Xs x)
      exact ⟨hv.2, fun t => (hv.1 t trivial).differentiableAt⟩
  · exact Eventually.of_forall fun x => by simp [fitted]
  · intro t
    have he := (hp.value t).add (tendsto_snd.mul (hh.comp tendsto_fst))
    rw [mul_zero, add_zero] at he
    exact he
  have he := hp.terminal.add (hh.comp tendsto_fst)
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [tendsto_snd.eventually (eventually_gt_atTop (0:ℝ))] with z hz
  rw [fitted, add_div, mul_div_cancel_left₀ _ (ne_of_gt hz)]
  rfl

def fittedDiagram (B C : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  B.fitted Xs x - C.fitted Xs x

def fittedRoot (B C : Basin q) (Xs : ℕ → Ω → X) (s : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  highRoot (B.fittedDiagram C Xs x) (s x) (B.loss-C.loss)

/-- Displacement after absorbing the reference fluctuation. -/
def singularMove (B C : Basin q) (Xs : ℕ → Ω → X) (s : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  (B.loss-C.loss) * ((B.empiricalRoot C Xs s x - B.fittedRoot C Xs s x) /
    (2*√(B.empiricalRoot C Xs s x / x.1)))

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_fittedRoot (B C : Basin q) (hiid : IsIIDSample q Xs P)
    {n : ℕ} (hs : AEMeasurable (fun ω => s (n, ω)) P) :
    AEMeasurable (fun ω => B.fittedRoot C Xs s (n, ω)) P := by
  have hm (D : Basin q) (t : ℝ) : AEMeasurable (fun ω => D.fitted Xs (n, ω) t) P :=
    (((D.measurable_fit hiid n).aemeasurable.sub_const _).const_mul t).const_add _
  exact Crossing.measurable_cut (E := fun ω t => B.fittedDiagram C Xs (n, ω) t - s (n, ω))
    (hs.div_const _) (fun t => ((hm B t).sub (hm C t)).sub hs)

namespace Contest

variable (h : B.Contest C Xs P)
include h

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_singularMove {n : ℕ} (hs : AEMeasurable (fun ω => s (n, ω)) P) :
    AEMeasurable (fun ω => B.singularMove C Xs s (n, ω)) P := by
  have hm := B.measurable_empiricalRoot C h.iid s n hs
  exact ((hm.sub (B.measurable_fittedRoot C h.iid hs)).div
    ((hm.div_const (n:ℝ)).sqrt.const_mul 2)).const_mul _

theorem fitted_limit :
    ProfileLimit (inProbability P) (B.diagram C) (B.fittedDiagram C Xs) (B.loss-C.loss) :=
  (B.fitted_profile h.iid h.left).sub (C.fitted_profile h.iid h.right)

/-- Fine, geometry-dependent displacement across the full vanishing
power regime, even when the shift grows slower than any power of n. -/
theorem singular_limit (A : B.Atlas) (F : C.Atlas) (hs : Tendsto s (inProbability P) atTop)
    (hb : Tendsto (fun x => s x / x.1) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => B.singularMove C Xs s x - (A.score Xs x - F.score Xs x))
      (inProbability P) (𝓝 0) := by
  let t := B.fittedRoot C Xs s
  let v := B.empiricalRoot C Xs s
  have hp := sub_pos.mpr h.gap
  have hl := diagram_limit h.iid h.left h.right
  obtain ⟨ht, _⟩ := h.fitted_limit.high_limit hp hs
  obtain ⟨hv, hr⟩ := hl.high_limit hp hs
  have hch := h.fitted_limit.chord_tail ht hv
  have hβ : Tendsto (fun x => v x / x.1) (inProbability P) (𝓝 0) := by
    have hh := hr.mul hb
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with x hx
    exact div_mul_div_cancel₀ hx.ne'
  refine pullback_noise (v := fun x => (v x-t x)/(2*√(v x / x.1))) hp.ne' hch
    ((A.score_tight h.iid).sub (F.score_tight h.iid)) ?_
  have he := (A.fitted_response h.iid hv hβ).sub (F.fitted_response h.iid hv hβ)
  rw [sub_zero] at he
  obtain ⟨R, hR⟩ := h.fitted_limit.high hp
  obtain ⟨S, hS⟩ := hl.high hp
  refine he.congr' ?_
  filter_upwards [hR, hS, hs.eventually_ge_atTop R, hs.eventually_ge_atTop S] with x hx hy h₁ h₂
  have hc := chord_mul (B.fittedDiagram C Xs x) (t x) (v x)
  have ha : B.fittedDiagram C Xs x (t x) = s x := (hx _ h₁).1.value
  have hf : B.sampleDiagram C Xs x (v x) = s x := (hy _ h₂).1.value
  rw [ha, ← hf] at hc
  change _ = chord (B.fittedDiagram C Xs x) (t x) (v x) * ((v x-t x)/(2*√(v x/x.1))) -
    (A.score Xs x - F.score Xs x)
  rw [← mul_div_assoc, hc]
  simp only [v, empiricalRoot, fittedDiagram, sampleDiagram, Pi.sub_apply]
  ring

/-- The reference-only location captures even the second scale
precisely in the case of influence cancellation. -/
theorem singular_iff (A : B.Atlas) (F : C.Atlas)
    (hs : Tendsto s (inProbability P) atTop)
    (hb : Tendsto (fun x => s x / x.1) (inProbability P) (𝓝 0)) :
    Tendsto (B.singularMove C Xs s) (inProbability P) (𝓝 0) ↔
      A.influence =ᵐ[q] F.influence := by
  rw [← A.score_difference_iff F h.iid]
  have h₁ := h.singular_limit A F hs hb
  constructor
  · intro h₂
    simpa only [sub_zero, sub_sub_cancel] using h₂.sub h₁
  intro h₂
  simpa only [zero_add, sub_add_cancel] using h₁.add h₂

/-- Joint Gaussian law of the two measured displacements. The same
empirical reference enters the true and fitted crossings. No splitting
of the data or independence between the fluctuations is assumed. -/
theorem global_clt (A : B.Atlas) (F : C.Atlas) (hs : Tendsto s (inProbability P) atTop)
    (hb : Tendsto (fun x => s x / x.1) (inProbability P) (𝓝 0))
    (hm : ∀ n, AEMeasurable (fun ω => s (n, ω)) P) (a c : ℝ) :
    TendstoInDistribution
      (fun n ω => a * B.referenceMove C Xs s (n, ω) + c * B.singularMove C Xs s (n, ω))
      atTop id (fun _ => P) (gaussianReal 0
        Var[fun x => a * B.contrast C x + c * (A.influence x - F.influence x); q].toNNReal) := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (h.linear_clt A F a c) ?_ ?_
  · have ht := ((h.reference_limit hs).const_mul a).add ((h.singular_limit A F hs hb).const_mul c)
    rw [mul_zero, mul_zero, add_zero] at ht
    let Z := fun x => a * B.referenceMove C Xs s x + c * B.singularMove C Xs s x -
      (a * B.fitNoise C Xs x + c * (A.score Xs x - F.score Xs x))
    have hz : Tendsto Z (inProbability P) (𝓝 0) := ht.congr fun x => by dsimp only [Z]; ring
    exact tendsto_inProbability_iff.mp hz
  exact fun n => ((h.measurable_referenceMove (hm n)).const_mul _).add
    ((h.measurable_singularMove (hm n)).const_mul _)

end Contest
end Rati.SLT.Phase.Basin
