/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Contact
import RatiSLT.Analytic.LocalSwitch

/-!
# Empirical splitting at singular contacts

At a positive effective time t with population contact of finite order
k and leading coefficient a, the radius in direction s = ±1 to the
power k, in units of t/√n, converges in law to the positive part of
Z/(a s^k). Here Z is the centered Gaussian for the equilibrium
contrast, the same for the two directions. The limit includes radius
zero on inactive sides. At positive variance there is with high
probability exactly one switch on each active side and none elsewhere
in the window. All switches are transverse.

The proof obtains uniform derivative control from the resolved
second-moment envelope. Only the difference of the reference log
likelihoods needs to have a second moment.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory Filter Topology ProbabilityTheory Real Set SingularLearningTheory
open Contact

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {q : Measure X}
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X}
  {B C : Basin q} {x : ℕ × Ω} {D T H t s a δ : ℝ} {k : ℕ}

local notation "K" => excessLoss q B.p B.w₀
local notation "μ" => priorMeasure B.φ B.W
local notation "Kn" => empiricalExcessLoss B.p B.w₀ Xs (Prod.fst x) (Prod.snd x)

section Slope

variable {u v : (Fin B.d → ℝ) → ℝ} {L : ℝ}

/-- Gibbs mean for a continuous potential, including empirical
potentials on the original parameter space. -/
def tiltedMean (B : Basin q) (u : (Fin B.d → ℝ) → ℝ) (t : ℝ) :=
  (∫ w, u w * exp (-(t * u w)) ∂priorMeasure B.φ B.W) /
    ∫ w, exp (-(t * u w)) ∂priorMeasure B.φ B.W

theorem deriv_curve (hu : ContinuousOn u B.W) (L t : ℝ) :
    HasDerivAt (B.curve u L) (L + B.tiltedMean u t) t := by
  let Z w := -u w
  have hi : t ∈ interior (integrableExpSet Z μ) := by
    refine mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun s => ?_)
    change Integrable (fun w => exp (s * -u w)) μ
    simp only [mul_neg]
    exact integral_prior_exp (B := B) hu _
  have he : B.curve u L = (fun t => t*L) - cgf Z μ := by
    ext r
    simp only [curve, Pi.sub_apply, cgf, mgf, Z, mul_neg]
  have hd := ((hasDerivAt_id t).mul_const L).sub (analyticAt_cgf hi).differentiableAt.hasDerivAt
  rw [he]
  simp only [id_eq, one_mul, deriv_cgf hi, Z, neg_mul, mul_neg, integral_neg, mgf,
    neg_div, sub_neg_eq_add] at hd
  exact hd

private theorem variation {x y m : ℝ} (ht : |t| ≤ T) (hm : |m| ≤ H)
    (hx : |x| ≤ H) (hd : |y - x| ≤ D) (hs : T * D ≤ 1) :
    |(y-m)*exp (-(t*y)) - (x-m)*exp (-(t*x))| ≤
      (1 + 4*H*T)*D * exp (-(t*y)) := by
  have hh : 0 ≤ H := (abs_nonneg _).trans hx
  have hp : |t * (y-x)| ≤ T*D := by
    rw [abs_mul]
    exact mul_le_mul ht hd (abs_nonneg _) ((abs_nonneg _).trans ht)
  have he := (abs_exp_sub_one_le (hp.trans hs)).trans
    (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hb : |x-m| ≤ 2*H := (abs_sub _ _).trans (by linarith)
  rw [show (y-m)*exp (-(t*y)) - (x-m)*exp (-(t*x)) =
    (y-x - (x-m)*(exp (t*(y-x))-1)) * exp (-(t*y)) by
      rw [sub_mul (y-x), mul_assoc (x-m), sub_mul (exp _), ← exp_add,
        show t*(y-x) + -(t*y) = -(t*x) by ring]
      ring, abs_mul, abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hd (mul_le_mul hb he (abs_nonneg _) (by positivity))).trans_eq (by ring)

private theorem tiltedMean_bound (hu : ContinuousOn u B.W)
    (hH : ∀ w ∈ B.W, |u w| ≤ H) (t : ℝ) : |B.tiltedMean u t| ≤ H := by
  have hp := integral_prior_pos (B := B) hu t
  rw [tiltedMean, abs_div, abs_of_pos hp, div_le_iff₀ hp,
    ← integral_const_mul, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integral_prior_exp (B := B) hu t).const_mul _) ?_
  filter_upwards [B.prior_mem] with w hw
  rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hH w hw) (exp_pos _).le

private theorem centered_mean (hu : ContinuousOn u B.W) (m t : ℝ) :
    Integrable (fun w => (u w - m) * exp (-(t*u w))) μ ∧
    (∫ w, (u w - m) * exp (-(t*u w)) ∂μ) =
      (B.tiltedMean u t - m) * ∫ w, exp (-(t*u w)) ∂μ := by
  have hi := integral_prior_exp (B := B) hu t
  have hm : Integrable (fun w => u w * exp (-(t * u w))) μ := B.integrable_prior
    (hu.mul (continuous_exp.comp_continuousOn (continuousOn_const.mul hu).neg))
  simp only [sub_mul]
  refine ⟨hm.sub (hi.const_mul _), ?_⟩
  rw [integral_sub hm (hi.const_mul _), integral_const_mul, tiltedMean,
    div_mul_cancel₀ _ (integral_prior_pos (B := B) hu t).ne']

/-- Uniform Lipschitz bound for the derivative of the log partition.
The prior mass and the dimension do not enter the estimate. -/
theorem tiltedMean_error (hu : ContinuousOn u B.W) (hv : ContinuousOn v B.W)
    (hH : ∀ w ∈ B.W, |u w| ≤ H) (ht : |t| ≤ T)
    (hd : ∀ᵐ w ∂μ, |v w - u w| ≤ D) (hs : T * D ≤ 1) :
    |B.tiltedMean v t - B.tiltedMean u t| ≤ (1 + 4*H*T)*D := by
  let m := B.tiltedMean u t
  have hl := centered_mean (B := B) hu m t
  have hr := centered_mean (B := B) hv m t
  have hp := integral_prior_pos (B := B) hv t
  have hz : (∫ w, (u w - m) * exp (-(t*u w)) ∂μ) = 0 := by
    rw [hl.2, sub_self, zero_mul]
  rw [← mul_le_mul_iff_left₀ hp, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp, ← hr.2,
    ← sub_zero (∫ w, (v w - m) * exp (-(t*v w)) ∂μ), ← hz, ← integral_sub hr.1 hl.1,
    ← norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integral_prior_exp (B := B) hv t).const_mul _) ?_
  filter_upwards [hd, B.prior_mem] with w hw hw'
  rw [norm_eq_abs]
  exact variation ht (tiltedMean_bound (B := B) hu hH t) (hH w hw') hw hs

end Slope

variable [IsProbabilityMeasure q]

private theorem tight_const (c : ℝ) : Tight P (fun _ => c) :=
  Tight.bounded («K» := |c|) (.of_forall fun _ => le_rfl)

variable (B) in
/-- Uniform sampling error of the derivative on every fixed compact
interval, after subtracting the reference fluctuation. -/
theorem slope_noise (hiid : IsIIDSample q Xs P) (T : ℝ) :
    ∃ M : ℕ × Ω → ℝ, Tight P M ∧ ∀ᶠ x in inProbability P,
      Differentiable ℝ (B.sampleEnergy Xs x) ∧ ∀ u : ℝ, |u| ≤ T →
        |deriv (B.sampleEnergy Xs x) u - deriv B.profileEnergy u -
          (B.fit Xs x - B.loss)| ≤ M x / √x.1 := by
  obtain ⟨D, hD, hp, hd⟩ := B.deviation_tight hiid
  have hc := B.standing.conditionI.continuousOn_K
  obtain ⟨H, hH⟩ := B.standing.compact.exists_bound_of_continuousOn hc
  have hH' (w) (hw : w ∈ B.W) : |K w| ≤ |H| :=
    (norm_eq_abs _).symm.le.trans ((hH w hw).trans (le_abs_self H))
  let M x := √(D x * |H|)
  have hm : Tight P M := by
    refine (hD.add (tight_const |H|)).dominate (.of_forall fun x => ?_)
    have hx := hp x
    rw [show M x = _ from rfl, abs_of_nonneg (sqrt_nonneg _)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (D x - |H|)]⟩
  have hsmall := hm.div_tendsto_zero
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht := hsmall.const_mul T
  rw [mul_zero] at ht
  refine ⟨_, (tight_const (1 + 4 * |H| * T)).mul hm, ?_⟩
  have he : ∀ᶠ x in inProbability P, B.Valid Xs x ∧ B.Deviation Xs x (D x) := by
    refine eventually_of_ae ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [hd, B.ae_valid hiid] with ω hw hv
    exact ⟨hv n, hw n hn⟩
  filter_upwards [he, ht.eventually (gt_mem_nhds one_pos), horizon.eventually_gt_atTop 0]
    with x hx hs hn
  rw [hx.1.sampleEnergy_eq hn]
  have hK := hx.2.uniform hn (hp x) (fun w hw => (le_abs_self _).trans (hH' w hw))
  rw [div_mul_eq_mul_div, sqrt_div (mul_nonneg (hp x) (abs_nonneg H))] at hK
  refine ⟨fun t => (deriv_curve (B := B) hx.1.cont _ t).differentiableAt, fun t ht => ?_⟩
  rw [(deriv_curve (B := B) hx.1.cont _ t).deriv, profileEnergy,
    (deriv_curve (B := B) hc _ t).deriv, mul_div_assoc]
  convert tiltedMean_error (B := B) hc hx.1.cont hH' ht hK hs.le using 1
  congr 1
  ring

/-- No assumption on the sign of the loss gap. -/
theorem diagram_slope_noise (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q) (T : ℝ) :
    ∃ M : ℕ × Ω → ℝ, Tight P M ∧ ∀ᶠ x in inProbability P,
      Differentiable ℝ (B.sampleDiagram C Xs x) ∧ ∀ u : ℝ, |u| ≤ T →
        |deriv (B.sampleDiagram C Xs x) u - deriv (B.diagram C) u| ≤ M x / √x.1 := by
  have hY : Tight P (B.fitNoise C Xs) := by
    have hv : TendstoInDistribution (fun n ω => B.fitNoise C Xs (n, ω)) atTop id (fun _ => P)
        (gaussianReal 0 Var[B.contrast C; q].toNNReal) := by
      simp only [fitNoise_sum, ← B.contrast_mean C hl hr]
      exact centered_clt (B.measurable_reference.sub C.measurable_reference) h₂ hiid
    exact tight_real hv
  obtain ⟨U, hu, ha⟩ := B.slope_noise hiid T
  obtain ⟨V, hv, hb⟩ := C.slope_noise hiid T
  refine ⟨_, (hu.add hv).add hY.abs, ?_⟩
  filter_upwards [ha, hb, horizon.eventually_gt_atTop 0] with x hB hC hn
  have hp : 0 < √x.1 := by positivity
  have hy : |(B.fit Xs x - B.loss) - (C.fit Xs x - C.loss)| =
      |B.fitNoise C Xs x| / √x.1 := by
    rw [fitNoise, abs_mul, abs_of_pos hp, mul_div_cancel_left₀ _ hp.ne', ← abs_neg]
    congr 1
    ring
  refine ⟨hB.1.sub hC.1, fun u hu' => ?_⟩
  have hB' := (B.sample_profile hiid hl).analytic u trivial |>.differentiableAt
  have hC' := (C.sample_profile hiid hr).analytic u trivial |>.differentiableAt
  rw [sampleDiagram, diagram, deriv_sub (hB.1 _) (hC.1 _), deriv_sub hB' hC',
    add_div, add_div, ← hy]
  refine (le_of_eq (congrArg abs ?_)).trans ((abs_add_le _ _).trans
    (add_le_add_left ((abs_sub _ _).trans (add_le_add (hB.2 _ hu') (hC.2 _ hu'))) _))
  ring

/-! ## The contact window -/

variable {z : ℕ × Ω → ℝ}

def contactScale (t : ℝ) (x : ℕ × Ω) := t / √x.1

/-- Empirical gap minus the prior charge, in one direction. The
additional local charge may be sample-dependent. -/
def trial (B C : Basin q) (Xs : ℕ → Ω → X) (t s A : ℝ) (z : ℕ × Ω → ℝ)
    (x : ℕ × Ω) :=
  side (B.sampleDiagram C Xs x) t (B.diagram C t + contactScale t x * z x) s A

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem measurable_trial (B C : Basin q) (hiid : IsIIDSample q Xs P) (t s A : ℝ)
    (hz : ∀ n, AEMeasurable (fun ω => z (n, ω)) P) (n : ℕ) (u : ℝ) :
    AEMeasurable (fun ω => B.trial C Xs t s A z (n, ω) u) P :=
  ((B.measurable_sampleDiagram C hiid n (t + s*u)).sub
    (((hz n).const_mul (t / √n)).const_add (B.diagram C t))).div_const A

/-- The normalized deficit is asymptotically the equilibrium noise
plus the prior charge, divided by the signed coefficient. -/
theorem deficit_limit (B C : Basin q) (hiid : IsIIDSample q Xs P) (ht : 0 < t)
    (s A : ℝ) (z : ℕ × Ω → ℝ) :
    Tendsto (fun x => deficit (B.trial C Xs t s A z) (contactScale t) x -
      (B.equilibriumNoise C Xs t x + z x)/A) (inProbability P) (𝓝 0) := by
  have h := (fixed_noise hiid B C ht).div_const A
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [horizon.eventually_gt_atTop 0] with x hx
  rw [deficit, trial, side, mul_zero, add_zero, contactScale]
  have hp : 0 < t / √x.1 := by positivity
  rw [← neg_div, div_right_comm _ A, ← sub_div]
  congr 1
  rw [neg_sub, add_sub_right_comm, add_div, mul_div_cancel_left₀ _ hp.ne']
  ring

omit [IsProbabilityMeasure q] in
private theorem side_deriv {G : ℝ → ℝ} (hf : Differentiable ℝ G) (t r s A u : ℝ) :
    HasDerivAt (side G t r s A) (deriv G (t + s * u)*s/A) u := by
  have hd := (hf (t + s * u)).hasDerivAt.comp u (((hasDerivAt_id u).const_mul s).const_add t)
  simp only [mul_one] at hd
  exact (hd.sub_const r).div_const A

variable {A : ℝ}

theorem trial_control (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q) (ht : 0 < t)
    (hs : |s| = 1) (ha : A ≠ 0) (hz : Tight P z) (hδ : δ ≤ 1) :
    Contact.Perturbation P (side (B.diagram C) t (B.diagram C t) s A)
      (B.trial C Xs t s A z) (contactScale t) δ := by
  have hσ : ∀ᶠ x in inProbability P, 0 < contactScale t x := by
    filter_upwards [horizon.eventually_gt_atTop 0] with x hx
    unfold contactScale
    positivity
  have htight := tight_real (Y := B.equilibriumNoise C Xs t) (equilibrium_clt hiid hl hr h₂ t)
  have hd := Tight.of_tendsto_zero (B.deficit_limit C hiid ht s A z)
  have hu : Tight P (fun x => (B.equilibriumNoise C Xs t x + z x)/A) := by
    simpa only [div_eq_mul_inv] using (htight.add hz).mul (tight_const A⁻¹)
  refine ⟨tendsto_const_nhds.div_atTop Contest.root_scale, hσ,
    (hd.add hu).congr (.of_forall fun x => sub_add_cancel _ _), ?_⟩
  obtain ⟨M, hm, he⟩ := diagram_slope_noise hiid hl hr h₂ (|t|+1)
  have hf : Differentiable ℝ (B.diagram C) :=
    fun u => ((diagram_limit hiid hl hr).analytic u trivial).differentiableAt
  refine ⟨_, (hm.abs.div_const (abs_pos.mpr ha)).div_const ht, ?_⟩
  filter_upwards [he, hσ] with x hx hp
  refine ⟨by positivity, fun u => (side_deriv hf _ _ _ _ u).differentiableAt,
    fun u => (side_deriv hx.1 _ _ _ _ u).differentiableAt, fun u hu => ?_⟩
  have hi : |t+s*u| ≤ |t|+1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hs, one_mul, abs_of_nonneg hu.1]
    exact add_le_add_right (hu.2.trans hδ) _
  have hj := (hx.2 _ hi).trans (div_le_div_of_nonneg_right (le_abs_self _) (sqrt_nonneg _))
  rw [trial, (side_deriv hx.1 _ _ _ _ _).deriv, (side_deriv hf _ _ _ _ _).deriv, ← sub_div,
    ← sub_mul, abs_div, abs_mul, hs, mul_one, contactScale]
  refine (div_le_div_of_nonneg_right hj (abs_nonneg _)).trans_eq ?_
  rw [div_right_comm, ← mul_div_assoc, div_mul_cancel₀ _ ht.ne']

/-- The one-sided distance law in probability. It remains valid for
a degenerate Gaussian limit or adaptive cancellation of the noise. -/
theorem contact_distance (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q)
    (ht : 0 < t) (hs : |s| = 1) (ho : Contact.Order (B.diagram C) t k a) (hz : Tight P z) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Tendsto (fun x =>
      radius (B.trial C Xs t s (a*s^k) z x) δ ^ k / contactScale t x -
        max ((B.equilibriumNoise C Xs t x + z x)/(a*s^k)) 0) (inProbability P) (𝓝 0) := by
  have h₀ : s ≠ 0 := abs_pos.mp (hs.symm ▸ one_pos)
  have h := ho.normal h₀
  filter_upwards [h.bounds, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with δ hδ hu
  have hc := trial_control hiid hl hr h₂ ht hs (mul_ne_zero ho.lead
    (pow_ne_zero k h₀)) hz hu.2.le
  have hd := h.distance hδ hc
  have he := B.deficit_limit C hiid ht s (a*s^k) z
  have hm := he.abs
  rw [abs_zero] at hm
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa only [abs_zero, add_zero] using hd.abs.add hm))
  filter_upwards with x
  rw [sub_zero, norm_eq_abs]
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  exact abs_max_sub_max_le_abs _ _ _

private theorem tight_limit {d : ℝ} (hz : Tendsto z (inProbability P) (𝓝 d)) :
    Tight P z := by
  have hh := hz.sub_const d
  rw [sub_self] at hh
  exact ((Tight.of_tendsto_zero hh).add (tight_const d)).congr
    (.of_forall fun _ => sub_add_cancel _ _)

/-- Joint distance law for arbitrary finite collections of directions,
locations, orders and basin pairs. Use both signs for the same contact
to see the correlations between its two radii. The charge in noise
units may vary adaptively and converge in probability. -/
theorem contact_joint {I : Type*} [Finite I] (hiid : IsIIDSample q Xs P)
    {D E : I → Basin q} {t a s d : I → ℝ} {k : I → ℕ} {z : I → ℕ × Ω → ℝ}
    (hl : ∀ i, Integrable (D i).reference q) (hr : ∀ i, Integrable (E i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (E i)) 2 q) (ht : ∀ i, 0 < t i)
    (hs : ∀ i, |s i| = 1)
    (ho : ∀ i, Contact.Order ((D i).diagram (E i)) (t i) (k i) (a i))
    (hm : ∀ i n, AEMeasurable (fun ω => z i (n, ω)) P)
    (hz : ∀ i, Tendsto (z i) (inProbability P) (𝓝 (d i))) :
    ∃ (Q : Measure (I → ℝ)) (_ : IsProbabilityMeasure Q), IsGaussian Q ∧
      (∀ i, ∫ y, y i ∂Q = 0) ∧
      (∀ i j, cov[fun y => y i, fun y => y j; Q] =
        cov[(D i).equilibriumContrast (E i) (t i), (D j).equilibriumContrast (E j) (t j); q]) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), TendstoInDistribution
        (fun n ω i => radius ((D i).trial (E i) Xs (t i) (s i)
          (a i*s i^(k i)) (z i) (n, ω)) δ ^ (k i) / contactScale (t i) (n, ω))
        atTop (fun y i => max ((y i + d i)/(a i*s i^(k i))) 0) (fun _ => P) Q := by
  let := Fintype.ofFinite I
  let g i := (D i).equilibriumContrast (E i) (t i)
  let A i := a i * s i ^ (k i)
  obtain ⟨Q, hp, hg, h₀, hc, hy⟩ := Response.vector (g := g) hiid
    (fun i => (D i).measurable_equilibriumContrast (E i) (t i))
    (fun i => equilibriumContrast_memLp (h₂ i) (t i))
  refine ⟨Q, hp, hg, h₀, hc, ?_⟩
  let f (y : (I → ℝ) × (I → ℝ)) i := max ((y.1 i + y.2 i)/A i) 0
  have hf : Continuous f := by unfold f; fun_prop
  have hz' := (tendsto_inProbability_iff
    (f := fun x => fun i => z i x) (a := d)).mp (tendsto_pi_nhds.mpr hz)
  have hy' := TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const
    hf hy hz' (fun n => AEMeasurable.of_eval fun i => hm i n)
  filter_upwards [eventually_all.mpr fun i => contact_distance hiid (hl i) (hr i)
    (h₂ i) (ht i) (hs i) (ho i) (tight_limit (hz i))] with δ he
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hy' ?_ ?_
  · let R (x : ℕ × Ω) (i : I) := radius
      ((D i).trial (E i) Xs (t i) (s i) (A i) (z i) x) δ ^ (k i) / contactScale (t i) x -
      f ((fun j => Response.statistic q Xs (g j) x.1 x.2), fun j => z j x) i
    refine (tendsto_inProbability_iff (f := R) (a := 0)).mp (tendsto_pi_nhds.mpr fun i => ?_)
    refine (he i).congr fun x => ?_
    simp only [R, f, g, A, equilibrium_statistic (hl i) (hr i)]
  intro n
  refine AEMeasurable.of_eval fun i => ?_
  exact ((measurable_radius ((D i).measurable_trial (E i) hiid (t i) (s i)
    (A i) (hm i) n) δ).pow_const (k i)).div_const (t i / √n)

variable {d : ℝ}

theorem deficit_clt (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q)
    (ht : 0 < t) (s A : ℝ) (hm : ∀ n, AEMeasurable (fun ω => z (n, ω)) P)
    (hz : Tendsto z (inProbability P) (𝓝 d)) :
    TendstoInDistribution
      (fun n ω => deficit (B.trial C Xs t s A z) (contactScale t) (n, ω))
      atTop (fun y => (y+d)/A) (fun _ => P)
        (gaussianReal 0 Var[B.equilibriumContrast C t; q].toNNReal) := by
  have hf := (equilibrium_clt hiid hl hr h₂ t).continuous_comp
    (g := fun y => (y+d)/A) (by fun_prop)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hf ?_ (fun n =>
    ((B.measurable_trial C hiid t s A hm n 0).neg).div_const (t / √n))
  have hv := (B.deficit_limit C hiid ht s A z).add ((hz.sub_const d).div_const A)
  rw [sub_self, zero_div, add_zero] at hv
  refine (tendsto_inProbability_iff (f := fun x =>
    deficit (B.trial C Xs t s A z) (contactScale t) x - (B.equilibriumNoise C Xs t x+d)/A)
    (a := 0)).mp (hv.congr fun x => ?_)
  ring

omit [IsProbabilityMeasure q] in
private theorem nonatom (hv : 0 < Var[B.equilibriumContrast C t; q]) (ha : A ≠ 0) (d : ℝ) :
    (gaussianReal 0 Var[B.equilibriumContrast C t; q].toNNReal).map
      (fun y => (y+d)/A) {0} = 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  refine measure_mono_null (fun x hx => ?_) (gaussianReal_absolutelyContinuous _
    (toNNReal_pos.mpr hv).ne' (measure_singleton (-d)))
  change (x+d)/A = 0 at hx
  change x = -d
  rw [div_eq_iff ha, zero_mul] at hx
  linarith

/-- An exact high-probability test on an entire half-window. The
two signs of s never need independent copies of the Gaussian. -/
theorem contact_split (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q) (ht : 0 < t)
    (hs : |s| = 1) (ho : Contact.Order (B.diagram C) t k a)
    (hv : 0 < Var[B.equilibriumContrast C t; q])
    (hm : ∀ n, AEMeasurable (fun ω => z (n, ω)) P)
    (hz : Tendsto z (inProbability P) (𝓝 d)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ x in inProbability P,
      Split (B.trial C Xs t s (a*s^k) z x) δ := by
  have h₀ : s ≠ 0 := abs_pos.mp (hs.symm ▸ one_pos)
  have ha := mul_ne_zero ho.lead (pow_ne_zero k h₀)
  have hc := deficit_clt hiid hl hr h₂ ht s (a*s^k) hm hz
  have he := Separated.of_weak hc (nonatom hv ha d)
  filter_upwards [(ho.normal h₀).bounds, Ioo_mem_nhdsGT
    (zero_lt_one : (0:ℝ) < 1)] with δ hδ hu
  exact (trial_control hiid hl hr h₂ ht hs ha (tight_limit hz) hu.2.le).split hδ he

/-- Ties of the actual empirical free energies at the charged level
in a fixed neighborhood of t. -/
def switches (B C : Basin q) (Xs : ℕ → Ω → X) (t δ : ℝ) (z : ℕ × Ω → ℝ)
    (x : ℕ × Ω) : Set ℝ :=
  Contact.window (B.sampleDiagram C Xs x) t (B.diagram C t + contactScale t x * z x) δ

private theorem simple_side {F : ℝ → ℝ} {u r : ℝ} (hf : Differentiable ℝ F)
    (h : Split (side F t r s A) δ) (hu : u ∈ Icc 0 δ) (he : F (t + s * u) = r) :
    deriv F (t + s * u) ≠ 0 := by
  have hp := h.simple hu (by simp [side, he])
  rw [(side_deriv hf _ _ _ _ _).deriv] at hp
  intro hz
  rw [hz, zero_mul, zero_div] at hp
  exact lt_irrefl _ hp

/-- Complete local classification, counting *all* the roots of the
empirical equation, including the endpoints of the window. -/
theorem contact_count (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q) (ht : 0 < t)
    (ho : Contact.Order (B.diagram C) t k a)
    (hv : 0 < Var[B.equilibriumContrast C t; q])
    (hm : ∀ n, AEMeasurable (fun ω => z (n, ω)) P)
    (hz : Tendsto z (inProbability P) (𝓝 d)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ x in inProbability P,
      (B.switches C Xs t δ z x).Finite ∧
      (∀ u ∈ B.switches C Xs t δ z x, deriv (B.sampleDiagram C Xs x) u ≠ 0) ∧
      (B.switches C Xs t δ z x).ncard =
        if Even k then
          if 0 < deficit (B.trial C Xs t 1 a z) (contactScale t) x then 2 else 0
        else 1 := by
  have hp := contact_split hiid hl hr h₂ ht (abs_one (α := ℝ)) ho hv hm hz
  have hn := contact_split hiid hl hr h₂ ht (show |(-1:ℝ)| = 1 by norm_num) ho hv hm hz
  simp only [one_pow, mul_one] at hp
  filter_upwards [hp, hn, Ioo_mem_nhdsGT ht] with δ hδ hδ' hδt
  filter_upwards [hδ, hδ', (diagram_limit hiid hl hr).regular, horizon.eventually_gt_atTop 0]
    with x hx hy hf hN
  have hc := Contact.count ho.lead hδt.1 hx hy
  refine ⟨hc.1, ?_, hc.2.trans ?_⟩
  · rintro u ⟨⟨h₁, h₃⟩, he⟩
    rcases le_total t u with h|h
    · have hu : t+1*(u-t) = u := by ring
      rw [← hu]
      exact simple_side hf hx (show u-t ∈ Icc 0 δ from ⟨by linarith, by linarith⟩)
        (by rw [hu]; exact he)
    have hu : t+(-1)*(t-u) = u := by ring
    rw [← hu]
    exact simple_side hf hy (show t-u ∈ Icc 0 δ from ⟨by linarith, by linarith⟩)
      (by rw [hu]; exact he)
  have hs : 0 < contactScale t x := by unfold contactScale; positivity
  simp only [deficit, trial, side, mul_zero, add_zero, div_pos_iff_of_pos_right hs, neg_pos]

/-- Probability of a pair of switches at an even contact, including
a local prior change converging to d in units of sampling noise. -/
theorem even_law (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q) (ht : 0 < t)
    (ho : Contact.Order (B.diagram C) t k a) (he : Even k)
    (hv : 0 < Var[B.equilibriumContrast C t; q])
    (hm : ∀ n, AEMeasurable (fun ω => z (n, ω)) P)
    (hz : Tendsto z (inProbability P) (𝓝 d)) :
    let p := (gaussianReal 0 Var[B.equilibriumContrast C t; q].toNNReal).real
      {y | 0 < (y+d)/a}
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Tendsto (fun n => P.real {ω | (B.switches C Xs t δ z (n, ω)).ncard = 2})
        atTop (𝓝 p) ∧
      Tendsto (fun n => P.real {ω | (B.switches C Xs t δ z (n, ω)).ncard = 0})
        atTop (𝓝 (1-p)) := by
  intro p
  let Y := deficit (B.trial C Xs t 1 a z) (contactScale t)
  let Q := gaussianReal 0 Var[B.equilibriumContrast C t; q].toNNReal
  let Z (y : ℝ) := (y+d)/a
  have h := deficit_clt hiid hl hr h₂ ht 1 a hm hz
  have h₀ : Q.map Z (frontier (Ioi 0)) = 0 := by
    rw [frontier_Ioi]
    exact nonatom hv ho.lead d
  have hu := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto h₀
  change Tendsto (fun n => P.map (fun ω => Y (n, ω)) (Ioi 0)) atTop (𝓝 (Q.map Z (Ioi 0))) at hu
  have hy : Tendsto (fun n => P.real {ω | 0 < Y (n, ω)}) atTop (𝓝 p) := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit measurableSet_Ioi] at hu
    refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hu).congr fun n => ?_
    rw [Function.comp_apply, Measure.map_apply_of_aemeasurable
      (h.forall_aemeasurable n) measurableSet_Ioi]
    rfl
  have hy' : Tendsto (fun n => P.real {ω | ¬0 < Y (n, ω)}) atTop (𝓝 (1-p)) := by
    refine (hy.const_sub 1).congr fun n => ?_
    have hY : NullMeasurableSet {ω | 0 < Y (n, ω)} P :=
      (h.forall_aemeasurable n).nullMeasurable (s := Ioi (0:ℝ)) measurableSet_Ioi
    rw [← probReal_univ («μ» := P), ← measureReal_compl₀ hY]
    rfl
  filter_upwards [contact_count hiid hl hr h₂ ht ho hv hm hz] with δ hδ
  constructor
  · refine probability_transfer ?_ hy
    filter_upwards [hδ] with x hx
    simp [hx.2.2, he, Y]
  refine probability_transfer ?_ hy'
  filter_upwards [hδ] with x hx
  simp [hx.2.2, he, Y]

/-- With fixed priors a nondegenerate even contact creates two
simple switches with probability tending to one half, and disappears
with probability tending to one half. -/
theorem even_half (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q) (ht : 0 < t)
    (ho : Contact.Order (B.diagram C) t k a) (he : Even k)
    (hv : 0 < Var[B.equilibriumContrast C t; q]) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      Tendsto (fun n => P.real {ω | (B.switches C Xs t δ 0 (n, ω)).ncard = 2})
        atTop (𝓝 (1/2)) ∧
      Tendsto (fun n => P.real {ω | (B.switches C Xs t δ 0 (n, ω)).ncard = 0})
        atTop (𝓝 (1/2)) := by
  have ht' := even_law hiid hl hr h₂ ht ho he hv
    (z := 0) (d := 0) (fun _ => aemeasurable_const) tendsto_const_nhds
  have hp : (gaussianReal 0 Var[B.equilibriumContrast C t; q].toNNReal).real
      {y | 0 < (y+0)/a} = 1/2 := by
    let v := Var[B.equilibriumContrast C t; q].toNNReal
    have hv' : v ≠ 0 := (toNNReal_pos.mpr hv).ne'
    simp only [add_zero]
    rcases lt_or_gt_of_ne ho.lead with ha|ha
    · have heq : {y : ℝ | 0 < y/a} = (fun y => -y) ⁻¹' Ioi (0:ℝ) := by
        ext
        simp [div_pos_iff, ha, ha.not_gt]
      rw [heq, measureReal_def, ← Measure.map_apply measurable_neg measurableSet_Ioi,
        gaussianReal_map_neg, neg_zero]
      exact gaussian_half hv'
    rw [show {y : ℝ | 0 < y/a} = Ioi 0 by ext; simp [div_pos_iff_of_pos_right ha]]
    exact gaussian_half hv'
  simp only [hp, show (1:ℝ)-1/2 = 1/2 by norm_num] at ht'
  exact ht'

end Rati.SLT.Phase.Basin
