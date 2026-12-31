/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MarkedMoments

/-!
# Empirical observable ideals for general observation laws

Fix a Watanabe basin. One event of probability one suffices for
every nonnegative measurable integrable cost, every sublinear
power calendar and every nonnegative sequence of review weights
with known block exposure. No sublevel law for the cost tilt is
required. For analytic observables the criterion becomes finite
linear inequalities with the exact simultaneous tie test.

The quantifier over basins in the finite-alphabet result uses
frequencies. Here the pathwise deviation bound depends on the
basin but has no observation alphabet restriction.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Reviews

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal
open Disclosure

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  {B : Basin q} {Xs : ℕ → Ω → X} {ω : Ω} {n : ℕ}
  {β z c C t r : ℝ} {g : (Fin B.d → ℝ) → ℝ}

/-- A version of the relative likelihood bounded everywhere on W
and agreeing on the set that carries the prior. -/
structure Window (B : Basin q) (Xs : ℕ → Ω → X) (ω : Ω) (n : ℕ) (β c C z t : ℝ) : Prop where
  valid : B.Valid Xs (n, ω)
  witness : ∃ F, Measurable F ∧ LikelihoodBounds B.W B.excess F c C z t ∧
    ∀ᵐ w ∂volume.restrict B.W, B.φ w ≠ 0 →
      F w = exp (-(n * β * empiricalExcessLoss B.p B.w₀ Xs n ω w))

variable [IsProbabilityMeasure q]

/-- Clip only on the exceptional set. The same version works for
every absolutely continuous change of prior at this date. -/
theorem window_of_deviation {D a b : ℝ}
    (hv : B.Valid Xs (n, ω)) (hd : B.Deviation Xs (n, ω) D) (hp : 0 ≤ D)
    (hβ : 0 < β) (hz : D * β / 2 ≤ z)
    (ht : t * a ≤ n * β) (hu : n * β ≤ t * b) :
    Window B Xs ω n β (a / 2) (2 * b) z t := by
  classical
  let f := empiricalExcessLoss B.p B.w₀ Xs n ω
  let L w := exp (-z - t * (2 * b * B.excess w))
  let U w := exp (z - t * (a / 2 * B.excess w))
  let G w := exp (-(n * β * B.W.piecewise f 0 w))
  have hK := B.excess_measurable
  have hl : Measurable L := by unfold L excess; fun_prop
  have hh : Measurable U := by unfold U excess; fun_prop
  have hf : Measurable (B.W.piecewise f 0) :=
    hv.cont.measurable_piecewise continuousOn_const B.standing.compact.measurableSet
  have hg : Measurable G := by unfold G; fun_prop
  have hb (w) (hw : w ∈ B.W) : L w ≤ U w := by
    have hk : 0 ≤ B.excess w := B.standing.rfv.excessLoss_nonneg w hw
    have hn : 0 ≤ n * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
    apply exp_le_exp.mpr
    linarith [mul_nonneg hp hβ.le,mul_nonneg hn hk,
      mul_le_mul_of_nonneg_right ht hk,mul_le_mul_of_nonneg_right hu hk]
  refine ⟨hv,fun w => max (L w) (min (G w) (U w)),hl.max (hg.min hh),
    fun w hw => ⟨le_max_left _ _,max_le (hb w hw) (min_le_right _ _)⟩,?_⟩
  have he := hd.with_slack B hp hβ (by norm_num : (0 : ℝ) < 1 / 2) (z := z)
    (by linarith)
  filter_upwards [he,ae_restrict_mem B.standing.compact.measurableSet] with w h hw hn
  have hk : 0 ≤ B.excess w := B.standing.rfv.excessLoss_nonneg w hw
  have h₁ := mul_le_mul_of_nonneg_right ht hk
  have h₂ := mul_le_mul_of_nonneg_right hu hk
  have h₃ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hβ.le) hk
  have hf : |n * β * (f w - B.excess w)| ≤ 1 / 2 * (n * β) * B.excess w + z := h hn
  have hlo : L w ≤ exp (-(n * β * f w)) := exp_le_exp.mpr (by linarith [(abs_le.mp hf).2])
  have hhi : exp (-(n * β * f w)) ≤ U w := exp_le_exp.mpr (by linarith [(abs_le.mp hf).1])
  change max _ (min (exp (-(n * β * B.W.piecewise f 0 w))) _) = _
  rw [piecewise_eq_of_mem B.W _ _ hw,min_eq_left hhi,max_eq_right hlo]

omit [IsProbabilityMeasure q] in
private theorem identity (hg : Cost B.base B.W g)
    (hv : B.Valid Xs (n, ω)) {F : (Fin B.d → ℝ) → ℝ}
    (he : ∀ᵐ w ∂volume.restrict B.W, B.φ w ≠ 0 →
      F w = exp (-(n * β * empiricalExcessLoss B.p B.w₀ Xs n ω w))) :
    temperedCost B.p B.W B.φ g β Xs n ω =
      (∫ w in B.W, F w ∂weightedPrior B.base g) / (∫ w in B.W, F w ∂B.base) := by
  have hm := B.standing.compact.measurableSet
  have hi := (B.prior.continuousOn.aemeasurable (μ := volume) hm).ennreal_ofReal
  rw [temperedCost,evidence_eq_exp_mul_normalizedEvidence hm hv.pos B.standing.mem,
    evidence_eq_exp_mul_normalizedEvidence hm hv.pos B.standing.mem,
    mul_div_mul_left _ _ (exp_pos _).ne',weightedPrior,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hg.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hm,
    base,priorMeasure,Measure.restrict_univ,restrict_withDensity hm,
    integral_withDensity_eq_integral_toReal_smul₀ hi
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hi
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1 <;> refine integral_congr_ae ?_ <;>
    filter_upwards [he,ae_restrict_mem hm] with w hw h
  · rw [smul_eq_mul,smul_eq_mul,ENNReal.toReal_ofReal (B.prior.nonneg h),
      ENNReal.toReal_ofReal (hg.nonneg _ h),Pi.mul_apply]
    by_cases h₀ : B.φ w = 0
    · simp [h₀]
    rw [hw h₀]
    ring
  rw [smul_eq_mul,ENNReal.toReal_ofReal (B.prior.nonneg h)]
  by_cases h₀ : B.φ w = 0
  · simp [h₀]
  rw [hw h₀,mul_comm]

/-- For an arbitrary observation space, one comparison controls
all costs. Rates need not be known on the numerator. -/
theorem Window.compare (hw : Window B Xs ω n β c C z ((n : ℝ) ^ r))
    (hc : 0 < c) (hC : 0 < C) (hg : Cost B.base B.W g) :
    exp (-(2 * z)) * Sublevel.ratio (weightedPrior B.base g) B.W B.excess
      B.base B.W B.excess r C c n ≤ temperedCost B.p B.W B.φ g β Xs n ω ∧
    temperedCost B.p B.W B.φ g β Xs n ω ≤
      exp (2 * z) * Sublevel.ratio (weightedPrior B.base g) B.W B.excess
        B.base B.W B.excess r c C n := by
  obtain ⟨F,hm,he,hf⟩ := hw.witness
  have h : Sublevel.Data B.base B.W B.excess :=
    ⟨B.law.region,B.law.finite,B.law.measurable,B.law.nonneg⟩
  have ht := rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) r
  have hd := h.integral_bounds hm hc.le hC.le ht he
  have hu := (B.weighted_data hg).integral_bounds hm hc.le hC.le ht he
  have hp := mul_pos (exp_pos (-z)) (B.law.positive (mul_nonneg hC.le ht))
  rw [identity hg hw.valid hf,Sublevel.ratio,Sublevel.ratio,
    show -(2 * z) = -z - z by ring,show 2 * z = z - -z by ring,
    exp_sub,exp_sub,div_mul_div_comm,div_mul_div_comm]
  exact ⟨div_le_div₀ ((mul_nonneg (exp_pos _).le (laplace_ge ..)).trans hu.1)
    hu.1 (hp.trans_le hd.1) hd.2,
    div_le_div₀ (mul_nonneg (exp_pos _).le (laplace_ge ..)) hu.2 hp hd.1⟩

/-- The event on one data stream, before any decision about a
cost, a polynomial effective sample scale or a review weight. -/
def Controlled (B : Basin q) (Xs : ℕ → Ω → X) (ω : Ω) :=
  ∀ (u : ℕ → ℝ) (r : ℝ), PowerCalendar u r →
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ z : ℝ, ∀ᶠ n in atTop,
      Window B Xs ω n (u n) c C z ((n : ℝ) ^ r)

variable {u : ℕ → ℝ} {w : Pay} {x y : ℝ}

/-- General measurable data. Pathwise choice of all remaining
quantities is legitimate since they are inside the event. -/
theorem controlled [MeasurableSpace Ω] {P : Measure Ω} (B : Basin q)
    (hiid : IsIIDSample q Xs P) : ∀ᵐ ω ∂P, Controlled B Xs ω := by
  obtain ⟨K,hK,h⟩ := B.deviation_lil hiid
  filter_upwards [h,B.ae_valid hiid] with ω hw hv u r hu
  obtain ⟨a,ha,b,hb,hh⟩ := hu.scale
  refine ⟨a / 2,half_pos ha,2 * b,by positivity,K,?_⟩
  filter_upwards [hw,hu.positive,hu.log_bound,hh,
    (tendsto_log_atTop.comp Profile.log_top).eventually_gt_atTop 0] with n hn hp hl hs hg
  refine window_of_deviation (hv n) hn (mul_nonneg hK.le hg.le) hp ?_
    ((mul_comm _ _).trans_le hs.1) (hs.2.trans_eq (mul_comm _ _))
  have he := (mul_le_mul_of_nonneg_left (Real.log_le_self (log_natCast_nonneg n)) hp.le).trans hl
  linarith [mul_le_mul_of_nonneg_left he hK.le]

/-- Weighted reviews create a two-parameter family of tests.
The numerator measure may be singular along different sets at
different resolutions. Only the unweighted volume law enters. -/
theorem Controlled.summable_iff (H : Controlled B Xs ω)
    (hg : Cost B.base B.W g) (hu : PowerCalendar u r)
    (hw : Sublevel.Exposure r w x y) (hp : ∀ n, 0 ≤ w n) :
    Summable (fun n => w n * B.discounts g Xs ω u n) ↔
      Sublevel.Bounded (weightedPrior B.base g) B.W B.excess (B.lam + x) (B.m - 1 + y) := by
  obtain ⟨c,hc,C,hC,z,h⟩ := H u r hu
  have hs := B.weighted_data hg
  let R := Sublevel.ratio (weightedPrior B.base g) B.W B.excess B.base B.W B.excess r
  constructor
  · intro hd
    apply (Sublevel.weighted_ratio_iff hs B.law hu.pos hC hc hw hp).mp
    apply (summable_mul_left_iff (exp_pos (-(2 * z))).ne').mp
    refine compare_series (fun n => mul_nonneg (exp_pos _).le
      (mul_nonneg (hp n) (Sublevel.ratio_nonneg ..))) hd ?_
    filter_upwards [h] with n hn
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hn.compare hc hC hg).1 (hp n)
  intro ha
  have hb : Summable (fun n => w n * R c C n) :=
    (Sublevel.weighted_ratio_iff hs B.law hu.pos hc hC hw hp).mpr ha
  refine compare_series (fun n => mul_nonneg (hp n) (B.tempered_nonneg hg ..))
    (hb.mul_left (exp (2 * z))) ?_
  filter_upwards [h] with n hn
  rw [mul_left_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (hn.compare hc hC hg).2 (hp n)

/-- The logical-induction criterion for the one-claim desks with a
uniform short limit. A single efficient buy order witnesses failure. -/
theorem Controlled.inductor (H : Controlled B Xs ω)
    (hg : Cost B.base B.W g) (hu : PowerCalendar u r)
    (hw : Sublevel.Exposure r w x y) (hp : ∀ n, 0 ≤ w n) :
    LogicalInduction.IsLogicalInductorStream worlds reward desks
      (quotes (fun n => w n * B.discounts g Xs ω u n)) ↔
      Sublevel.Bounded (weightedPrior B.base g) B.W B.excess (B.lam + x) (B.m - 1 + y) :=
  (criterion_iff (fun n => mul_nonneg (hp n) (B.tempered_nonneg hg ..))).trans
    (H.summable_iff hg hu hw hp)

theorem Controlled.exploit (H : Controlled B Xs ω)
    (hg : Cost B.base B.W g) (hu : PowerCalendar u r)
    (hw : Sublevel.Exposure r w x y) (hp : ∀ n, 0 ≤ w n)
    (h : ¬Sublevel.Bounded (weightedPrior B.base g) B.W B.excess (B.lam + x) (B.m - 1 + y)) :
    LogicalInduction.ExploitsStream worlds reward
      (quotes (fun n => w n * B.discounts g Xs ω u n)) (orders fun _ => 1) :=
  (exploits_quotes _ _).mpr (buy_settled (fun n => mul_nonneg (hp n) (B.tempered_nonneg hg ..))
    (mt (H.summable_iff hg hu hw hp).mp h)).exploit

/-- A full family of observable ideals on the realized stream.
Both block exponents can be chosen after the data. -/
theorem Controlled.ideal (H : Controlled B Xs ω)
    (f : C(Fin B.d → ℝ, ℝ)) (hu : PowerCalendar u r)
    (hw : Sublevel.Exposure r w x y) (hp : ∀ n, 0 ≤ w n) :
    LogicalInduction.IsLogicalInductorStream worlds reward desks
      (quotes (fun n => w n * B.discounts (Sublevel.Region.square f) Xs ω u n)) ↔
      f ∈ B.sublevelRegion.ideal (B.lam + x) (B.m - 1 + y) :=
  H.inductor (B.sublevelRegion.cost f) hu hw hp

/-- Daily reviews in particular. -/
theorem Controlled.daily (H : Controlled B Xs ω)
    (f : C(Fin B.d → ℝ, ℝ)) (hu : PowerCalendar u r) :
    LogicalInduction.IsLogicalInductorStream worlds reward desks
      (quotes (B.discounts (Sublevel.Region.square f) Xs ω u)) ↔
      f ∈ B.sublevelRegion.ideal (B.lam + r⁻¹) (B.m - 1) := by
  simpa only [one_mul,add_zero] using H.ideal f hu (Sublevel.daily hu.pos) (fun _ => zero_le_one)

open MarkedAtlas

/-- A single finite table of rational affine rows decides all review
markets built from products of this family. At the exact exposure
threshold the chartwise logarithmic test is necessary. -/
theorem Controlled.analytic (H : Controlled B Xs ω)
    {J : Type*} [Fintype J] {f : J → C(Fin B.d → ℝ, ℝ)}
    (A : Family B (fun i => Sublevel.Region.square (f i))) (p : J → ℕ)
    (hu : PowerCalendar u r) (hw : Sublevel.Exposure r w x y) (hp : ∀ n, 0 ≤ w n) :
    LogicalInduction.IsLogicalInductorStream worlds reward desks
      (quotes fun n => w n * B.discounts
        (Sublevel.Region.square (∏ i, f i ^ p i)) Xs ω u n) ↔
      A.Passes (fun i => p i) (B.lam + x) (B.m - 1 + y) :=
  (H.ideal _ hu hw hp).trans (A.ideal_iff _ _ _)

/-- The same condition for real powers of analytic costs, including
irrational powers. No measurability outside the parameter region or
differentiability of the reweighted density is required. -/
theorem Controlled.real_powers (H : Controlled B Xs ω)
    {J : Type*} [Fintype J] {v : J → (Fin B.d → ℝ) → ℝ} (A : Family B v)
    (p : J → ℝ) (hp : 0 ≤ p)
    (hu : PowerCalendar u r) (hw : Sublevel.Exposure r w x y) (hw' : ∀ n, 0 ≤ w n) :
    LogicalInduction.IsLogicalInductorStream worlds reward desks
      (quotes fun n => w n * B.discounts (Family.charge v p) Xs ω u n) ↔
      A.Passes p (B.lam + x) (B.m - 1 + y) := by
  classical
  let g := B.W.piecewise (Family.charge v p) 0
  have hs := B.standing.compact.measurableSet
  have hm : Measurable g :=
    (A.charge_continuous p hp).measurable_piecewise continuousOn_const hs
  have hgw (w) (h : w ∈ B.W) : g w = Family.charge v p w := piecewise_eq_of_mem _ _ _ h
  have he : (weightedPrior B.base g).restrict B.W =
      (priorMeasure (Family.charge v p * B.φ) univ).restrict B.W := by
    rw [← A.weighted_restrict p hp,weightedPrior,weightedPrior,
      restrict_withDensity hs,restrict_withDensity hs]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hs] with w h using congrArg _ (hgw w h)
  have hc : Cost B.base B.W g := by
    refine ⟨hm,fun w h => (A.charge_nonneg p h).trans_eq (hgw w h).symm,?_⟩
    rw [← Measure.restrict_apply_univ,he,Measure.restrict_apply_univ]
    exact priorMeasure_ne_top hs (A.reweight p hp).integrable
  have hd : B.discounts (Family.charge v p) Xs ω u = B.discounts g Xs ω u := by
    funext n
    unfold discounts temperedCost
    refine congrArg (· / _) (setIntegral_congr_fun hs fun w h => ?_)
    rw [Pi.mul_apply,Pi.mul_apply,hgw w h]
  have hl : HasLLCExponentsOn (weightedPrior B.base g) B.W B.excess (A.lam p) (A.mult p) := by
    have heq : sublevelVol (weightedPrior B.base g) B.W B.excess =
        sublevelVol (priorMeasure (Family.charge v p * B.φ) univ) B.W B.excess := by
      funext ε
      rw [sublevelVol,sublevelVol,inter_comm,← Measure.restrict_apply' hs,he,
        Measure.restrict_apply' hs,inter_comm]
    rw [HasLLCExponentsOn,heq]
    exact A.volume_law p hp
  rw [hd,H.inductor hc hu hw hw',Sublevel.threshold hl,A.passes_iff]

/-- A countable catalogue may also be chosen from after observing
the trajectory. Neither the catalogue nor the data alphabet need
be finite. -/
theorem catalogue [MeasurableSpace Ω] {P : Measure Ω}
    {I : Type*} [Countable I] (D : I → Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ i, Controlled (D i) Xs ω :=
  ae_all_iff.mpr fun i => controlled (D i) hiid

end Rati.SLT.Phase.Basin.Reviews
