/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Interpolation
import RatiSLT.Phase.Contact
import SLT.Resolution.AtlasDataExists
import RatiSLT.Analytic.LevelTrace
import RatiSLT.Analytic.LocalSwitch

/-!
# Engineering finite-temperature crossings with fixed singularities

We perturb the smooth prior factor by a function of population loss,
identically one near the optimum. Every sufficiently small sublevel
measure is unchanged, as are the amplitude and the intrinsic WBIC
influence. Away from the optimum the prior is free. On common support
with a finite accumulation point, this suffices to interpolate a finite
array of Laplace derivatives exactly. In particular we can prescribe
repeated ties and the order of the outgoing branches at positive
effective temperatures, even with equal total prior masses.

Each resulting basin is a [Wat09] model in its own right. A single
fixed choice of priors works for all sample sizes.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory Real Set ProbabilityTheory SingularLearningTheory
open Interpolation

variable {X I J : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  (B : Basin q) {f : ℝ → ℝ}

local notation "K" => excessLoss q B.p B.w₀
local notation "μ" => priorMeasure B.φ B.W

/-- Population loss, with the reference contribution included. -/
def totalLoss (w : Fin B.d → ℝ) := B.loss + K w

theorem totalLoss_continuous : ContinuousOn B.totalLoss B.W :=
  continuousOn_const.add B.standing.conditionI.continuousOn_K

theorem totalLoss_measurable : Measurable B.totalLoss :=
  measurable_const.add B.excess_measurable

/-- Finite, generally unnormalized distribution of population loss. -/
def lossLaw := (μ).map B.totalLoss

instance : IsFiniteMeasure B.lossLaw := by
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity_ofReal B.prior_integrable.hasFiniteIntegral
  unfold lossLaw
  infer_instance

/-- Only the smooth part of the prior changes. -/
def shiftDensity (f : ℝ → ℝ) (w : Fin B.d → ℝ) := (1 + f (B.totalLoss w)) * B.φ w

variable (hf : Bump B.loss f)
include hf

theorem shift_prior : FundamentalConditionII (B.shiftDensity f) B.W := by
  obtain ⟨U, ho, hu, hk⟩ := B.standing.analyticOnNhd_excessLoss
  obtain ⟨V, hv, hw, a, b, ha, hc, hb, hba, he⟩ := B.prior.factor
  refine ⟨B.prior.semianalytic, V ∩ U, hv.inter ho, subset_inter hw hu,
    fun w => (1 + f (B.totalLoss w)) * a w, b, ?_, ?_, hb, hba.mono inter_subset_left, ?_⟩
  · exact fun w h => mul_pos (add_pos_of_pos_of_nonneg one_pos (hf.nonneg _)) (ha w h.1)
  · have ht : ContDiffOn ℝ (↑(⊤ : ℕ∞)) B.totalLoss U :=
      contDiffOn_const.add (hk.contDiffOn ho.uniqueDiffOn)
    exact (contDiffOn_const.add (hf.smooth.comp_contDiffOn
      (ht.mono inter_subset_right))).mul (hc.mono inter_subset_left)
  · intro w h
    rw [shiftDensity, he w h.1, mul_assoc]

theorem shift_zero : ZeroSetConditions K (B.shiftDensity f) B.W where
  loss_germ := B.zeroSet.loss_germ
  prior_germ := by
    intro w hw hz h
    apply B.zeroSet.prior_germ w hw hz
    filter_upwards [h] with v hv
    exact (mul_eq_zero.mp hv).resolve_left
      (add_pos_of_pos_of_nonneg one_pos (hf.nonneg _)).ne'
  sublevel_mass := by
    intro ε hε
    apply (B.zeroSet.sublevel_mass ε hε).trans_le
    refine setLIntegral_mono' (B.standing.compact.measurableSet.inter
      (measurableSet_lt B.excess_measurable measurable_const)) fun w hw =>
        ENNReal.ofReal_le_ofReal ?_
    exact le_mul_of_one_le_left (B.prior.nonneg hw.1) (le_add_of_nonneg_right (hf.nonneg _))

omit [IsProbabilityMeasure q] in
theorem shift_fixed : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ w ∈ B.W, K w ≤ ε →
    B.shiftDensity f w = B.φ w := by
  obtain ⟨δ, hd, he⟩ := Metric.eventually_nhds_iff.mp hf.fixed
  filter_upwards [Ioo_mem_nhdsGT hd] with ε hε w hw hk
  have hz : f (B.totalLoss w) = 0 := he (by
    rw [Real.dist_eq, totalLoss, add_sub_cancel_left,
      abs_of_nonneg (B.standing.rfv.excessLoss_nonneg _ hw)]
    exact hk.trans_lt hε.2)
  simp [shiftDensity, hz]

theorem shift_exponents :
    HasLLCExponentsOn (priorMeasure (B.shiftDensity f) univ) B.W K B.lam B.m := by
  have he : sublevelVol (priorMeasure (B.shiftDensity f) univ) B.W K =ᶠ[𝓝[>] 0]
      sublevelVol (priorMeasure B.φ univ) B.W K := by
    filter_upwards [B.shift_fixed hf] with ε hε
    have hm := B.standing.compact.measurableSet.inter
      (measurableSet_le B.excess_measurable (measurable_const (a := ε)))
    unfold sublevelVol priorMeasure
    rw [withDensity_apply _ hm, withDensity_apply _ hm]
    exact congrArg ENNReal.toReal (setLIntegral_congr_fun hm fun w hw =>
      congrArg ENNReal.ofReal (hε w hw.1 hw.2))
  exact he.isTheta_congr_left.mpr B.exponents

/-- A change far from the optimum preserving all the local SLT hypotheses. -/
def shift : Basin q where
  d := B.d
  p := B.p
  W := B.W
  φ := B.shiftDensity f
  w₀ := B.w₀
  lam := B.lam
  m := B.m
  standing := B.standing
  prior := B.shift_prior hf
  zeroSet := B.shift_zero hf
  exponents := B.shift_exponents hf

/-- Equality of low-loss measures, simultaneously for all test functions. -/
theorem shift_truncated : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ g : (Fin B.d → ℝ) → ℝ,
    (B.shift hf).truncated g ε = B.truncated g ε := by
  filter_upwards [B.shift_fixed hf] with ε hε g
  have hm := measurableSet_le B.excess_measurable (measurable_const (a := ε))
  suffices he : (priorMeasure (B.shiftDensity f) B.W).restrict {w | K w ≤ ε} =
      (μ).restrict {w | K w ≤ ε} from congrArg (fun ν => ∫ w, g w ∂ν) he
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, priorMeasure, priorMeasure,
    withDensity_apply _ (hs.inter hm), withDensity_apply _ (hs.inter hm)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem B.standing.compact.measurableSet),
    ae_restrict_mem (hs.inter hm)] with w hw hv
  exact congrArg ENNReal.ofReal (hε w hw hv.2)

theorem shift_amplitude : (B.shift hf).amplitude = B.amplitude := by
  obtain ⟨A⟩ := B.has_atlas
  obtain ⟨D⟩ := (B.shift hf).has_atlas
  have he := (Atlas.Mark.volume D).congr' (f₂ := fun ε =>
    B.truncated 1 ε / llcScale B.lam B.m ε)
    ((B.shift_truncated hf).mono fun _ he => congrArg (· / _) (he 1))
  have hz := tendsto_nhds_unique he (Atlas.Mark.volume A)
  rw [A.amplitude_eq, D.amplitude_eq]
  exact congrArg (Gamma B.lam * ·) ((div_left_inj₀ B.positive_type.1.ne').mp hz)

theorem shift_influence (A : B.Atlas) (D : (B.shift hf).Atlas) :
    D.influence =ᵐ[q] A.influence := by
  apply (D.level_iff A).mp
  refine .of_forall fun x => tendsto_const_nhds.congr' ?_
  filter_upwards [B.shift_truncated hf] with ε hε
  refine (sub_eq_zero.mpr ?_).symm
  unfold levelScore sublevelMean
  exact congrArg (fun v => Atlas.gain (B.lam + 1) * (v / √ε))
    (congrArg₂ (· / ·) (hε (B.centeredLog x)) (hε 1))

omit hf

/-- Signed derivatives of the *unlogged* population evidence.
The sign is chosen so that order one integrates the total loss. -/
def jet (p : ℕ) (t : ℝ) :=
  ∫ w, B.totalLoss w ^ p * exp (-(t * B.totalLoss w)) ∂μ

theorem shift_jet (hf : Bump B.loss f) (p : ℕ) (t : ℝ) :
    (B.shift hf).jet p t = B.jet p t +
      ∫ y, f y * (y ^ p * exp (-(t * y))) ∂B.lossLaw := by
  let g : ℝ → ℝ := fun y => y ^ p * exp (-(t * y))
  have hc : Continuous g := by unfold g; fun_prop
  have hm : Continuous (fun y => f y * (y ^ p * exp (-(t * y)))) := hf.smooth.continuous.mul hc
  rw [lossLaw, integral_map B.totalLoss_measurable.aemeasurable hm.aestronglyMeasurable]
  change (∫ w, g (B.totalLoss w) ∂priorMeasure (B.shift hf).φ (B.shift hf).W) =
    (∫ w, g (B.totalLoss w) ∂μ) + ∫ w, f (B.totalLoss w) * g (B.totalLoss w) ∂μ
  have h₁ : Integrable (fun w => g (B.totalLoss w)) μ :=
    B.integrable_prior (hc.comp_continuousOn B.totalLoss_continuous)
  have h₂ : Integrable (fun w => f (B.totalLoss w) * g (B.totalLoss w)) μ :=
    B.integrable_prior (hm.comp_continuousOn B.totalLoss_continuous)
  rw [← integral_add h₁ h₂, (B.shift hf).prior_integral, B.prior_integral]
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  change g (B.totalLoss w) * ((1 + f (B.totalLoss w)) * B.φ w) = _
  ring

theorem jet_zero (t : ℝ) : B.jet 0 t = exp (-B.profileEnergy t) := by
  rw [B.profileEnergy_eq, neg_sub, exp_sub, exp_log (B.population_pos t),
    B.population_eq, ← integral_div]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [pow_zero, one_mul, ← exp_sub, totalLoss]
  congr 1
  ring

theorem jet_pos (t : ℝ) : 0 < B.jet 0 t := by rw [B.jet_zero]; exact exp_pos _

theorem jet_deriv (p : ℕ) (t : ℝ) :
    HasDerivAt (B.jet p) (-B.jet (p+1) t) t := by
  have hi : -t ∈ interior (integrableExpSet B.totalLoss μ) := by
    refine mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun s => ?_)
    change Integrable (fun w => exp (s * B.totalLoss w)) μ
    exact B.integrable_prior (continuous_exp.comp_continuousOn
      (continuousOn_const.mul B.totalLoss_continuous))
  have hd := (hasDerivAt_integral_pow_mul_exp_real hi p).comp t (hasDerivAt_neg t)
  simp only [Function.comp_def, neg_mul, mul_neg_one] at hd
  exact hd

theorem iteratedDeriv_evidence (p : ℕ) (t : ℝ) :
    iteratedDeriv p (fun s => exp (-B.profileEnergy s)) t = (-1:ℝ)^p * B.jet p t := by
  induction p generalizing t with
  | zero => simp [B.jet_zero]
  | succ p ih =>
    rw [iteratedDeriv_succ, funext ih, ((B.jet_deriv p t).const_mul _).deriv, pow_succ]
    ring

theorem profile_deriv (t : ℝ) :
    HasDerivAt B.profileEnergy (B.jet 1 t / B.jet 0 t) t := by
  have he : B.profileEnergy = fun s => -log (B.jet 0 s) := by
    ext s
    rw [B.jet_zero, log_exp, neg_neg]
  rw [he]
  simpa only [neg_div, neg_neg, Nat.zero_add, Pi.neg_def] using
    ((B.jet_deriv 0 t).log (B.jet_pos t).ne').neg

theorem profile_second (t : ℝ) :
    HasDerivAt (deriv B.profileEnergy)
      (((B.jet 1 t)^2 - B.jet 2 t * B.jet 0 t) / (B.jet 0 t)^2) t := by
  rw [show deriv B.profileEnergy = fun s => B.jet 1 s / B.jet 0 s from
    funext fun s => (B.profile_deriv s).deriv]
  convert (B.jet_deriv 1 t).div (B.jet_deriv 0 t) (B.jet_pos t).ne' using 1
  norm_num
  ring

variable {t : J → ℝ} {p : J → ℕ} {S : Set ℝ} {x : ℝ} (D : I → Basin q)

/-- The open target set depends on the family and the probes, but
not on the offsets. The entire jet array is realized by a single
collection of fixed priors, with all local singular data intact. -/
theorem interpolate [Finite I] [Finite J] (hs : ∃ᶠ y in 𝓝[≠] x, y ∈ S)
    (hS : ∀ i, S ⊆ (D i).lossLaw.support) (hl : ∀ i, (D i).loss ∉ S)
    (hp : Function.Injective fun j => (t j, p j)) :
    ∃ U : Set (J → ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ v : I → J → ℝ, (∀ i, v i ∈ U) → ∀ z : I → J → ℝ, ∀ᶠ c : ℝ in atTop,
        ∃ f : I → ℝ → ℝ, ∃ hf : ∀ i, Bump (D i).loss (f i),
          ∀ i j, ((D i).shift (hf i)).jet (p j) (t j) = c * v i j + z i j := by
  obtain ⟨U, hu, hn, he⟩ := laplace hs hp (fun i => (D i).lossLaw) (fun i => (D i).loss)
    hS hl
  refine ⟨U, hu, hn, fun v hv z => ?_⟩
  filter_upwards [he v hv (fun i j => z i j - (D i).jet (p j) (t j))] with c hc
  obtain ⟨f, hf, hy⟩ := hc
  refine ⟨f, hf, fun i j => ?_⟩
  rw [shift_jet, show (∫ y, f i y * (y ^ p j * exp (-(t j * y))) ∂(D i).lossLaw) =
    c * v i j + (z i j - (D i).jet (p j) (t j)) from hy i j]
  ring

/-- Differences of the derivatives of *negative* evidence up to order k.
This convention gives the order of the energy, its slope at a tie, and
its curvature when both the value and slope agree. -/
structure Prescribed (t : J → ℝ) (z : I → J → ℕ → ℝ) (k : ℕ) : Prop where
  mass : ∀ i h, (D i).jet 0 0 = (D h).jet 0 0
  moments : ∀ i h j p, p ≤ k →
    (D i).jet p (t j) - (D h).jet p (t j) = (-1:ℝ)^(p+1) * (z i j p - z h j p)

/-- Arbitrarily many reentries, with equal total prior masses. The
order bound k, all distinct positive times, and all the differences
can be chosen before the priors. No uniform lower bound on the
resulting *normalized* probability gaps is asserted. -/
theorem prescribe [Finite I] [Finite J] (hs : ∃ᶠ y in 𝓝[≠] x, y ∈ S)
    (hS : ∀ i, S ⊆ (D i).lossLaw.support) (hl : ∀ i, (D i).loss ∉ S)
    (ht : ∀ j, 0 < t j) (hi : Function.Injective t) (z : I → J → ℕ → ℝ) (k : ℕ) :
    ∃ f : I → ℝ → ℝ, ∃ hf : ∀ i, Bump (D i).loss (f i),
      Prescribed (fun i => (D i).shift (hf i)) t z k := by
  let T : Option (J × Fin (k+1)) → ℝ := fun a => a.elim 0 fun e => t e.1
  let P : Option (J × Fin (k+1)) → ℕ := fun a => a.elim 0 fun e => e.2
  have hinj : Function.Injective fun a => (T a, P a) := by
    rintro (_|⟨j, p⟩) (_|⟨j', p'⟩) h
    · rfl
    · exact ((ht j').ne (congrArg Prod.fst h)).elim
    · exact ((ht j).ne' (congrArg Prod.fst h)).elim
    · exact congrArg some (Prod.ext (hi (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  let Z (i : I) (a : Option (J × Fin (k+1))) :=
    a.elim (0:ℝ) fun e => (-1:ℝ)^(e.2.val+1) * z i e.1 e.2
  obtain ⟨U, _, ⟨v, hv⟩, he⟩ := interpolate D hs hS hl hinj
  obtain ⟨c, f, hf, hg⟩ := (he (fun _ => v) (fun _ => hv) Z).exists
  refine ⟨f, hf, fun i h => (hg i none).trans (hg h none).symm, fun i h j p hp => ?_⟩
  let a : Option (J × Fin (k+1)) := some (j, ⟨p, Nat.lt_succ_of_le hp⟩)
  refine (congrArg₂ (· - ·) (hg i a) (hg h a)).trans ?_
  change c * v a + (-1:ℝ)^(p+1) * z i j p - (c * v a + (-1:ℝ)^(p+1) * z h j p) = _
  ring

variable (C : Basin q)

theorem diagram_deriv (u : ℝ) : deriv (B.diagram C) u =
    B.jet 1 u / B.jet 0 u - C.jet 1 u / C.jet 0 u :=
  ((B.profile_deriv u).sub (C.profile_deriv u)).deriv

theorem diagram_second (u : ℝ) : deriv (deriv (B.diagram C)) u =
    ((B.jet 1 u)^2 - B.jet 2 u * B.jet 0 u) / (B.jet 0 u)^2 -
    ((C.jet 1 u)^2 - C.jet 2 u * C.jet 0 u) / (C.jet 0 u)^2 := by
  rw [show deriv (B.diagram C) = deriv B.profileEnergy - deriv C.profileEnergy by
    ext s
    rw [B.diagram_deriv, Pi.sub_apply, (B.profile_deriv s).deriv, (C.profile_deriv s).deriv]]
  exact ((B.profile_second u).sub (C.profile_second u)).deriv

namespace Prescribed

variable {D} {k : ℕ} {z : I → J → ℕ → ℝ} (h : Prescribed D t z k) {i a : I} {j : J}

include h

theorem rank (i a : I) (j : J) :
    (D i).profileEnergy (t j) < (D a).profileEnergy (t j) ↔ z i j 0 < z a j 0 := by
  have he := h.moments i a j 0 (Nat.zero_le _)
  rw [jet_zero, jet_zero] at he
  rw [← neg_lt_neg_iff, ← exp_lt_exp]
  norm_num at he
  constructor <;> intro h' <;> linarith

theorem tie (hz : z i j 0 = z a j 0) : (D i).diagram (D a) (t j) = 0 := by
  apply sub_eq_zero.mpr
  exact le_antisymm (not_lt.mp fun h' => ((h.rank a i j).mp h').ne' hz)
    (not_lt.mp fun h' => ((h.rank i a j).mp h').ne hz)

theorem slope (hk : 1 ≤ k) (hz : z i j 0 = z a j 0) :
    deriv ((D i).diagram (D a)) (t j) = (z i j 1 - z a j 1) / (D a).jet 0 (t j) := by
  have he := h.moments i a j 0 (Nat.zero_le _)
  rw [hz, sub_self, mul_zero] at he
  rw [diagram_deriv, sub_eq_zero.mp he, ← sub_div, h.moments i a j 1 hk]
  norm_num

theorem curvature (hk : 2 ≤ k) (hz : z i j 0 = z a j 0) (hd : z i j 1 = z a j 1) :
    deriv (deriv ((D i).diagram (D a))) (t j) =
      (z i j 2 - z a j 2) / (D a).jet 0 (t j) := by
  have h₀ := h.moments i a j 0 (Nat.zero_le _)
  have h₁ := h.moments i a j 1 (by omega)
  have h₂ := h.moments i a j 2 hk
  rw [hz, sub_self, mul_zero] at h₀
  rw [hd, sub_self, mul_zero] at h₁
  rw [diagram_second, sub_eq_zero.mp h₀, sub_eq_zero.mp h₁,
    (sub_eq_iff_eq_add.mp h₂)]
  have hp := (D a).jet_pos (t j)
  field_simp
  ring

/-- The first unequal prescribed derivative determines the exact
contact order, even at a flat tie. -/
theorem contact {p : ℕ} (hp : 0 < p) (hk : p ≤ k)
    (hz : ∀ u, u < p → z i j u = z a j u) (hne : z i j p ≠ z a j p) :
    Contact.Order ((D i).diagram (D a)) (t j) p
      ((z i j p - z a j p) / p.factorial / (D a).jet 0 (t j)) := by
  let F s := exp (-(D a).profileEnergy s) - exp (-(D i).profileEnergy s)
  have ht (b : I) : AnalyticAt ℝ (D b).profileEnergy (t j) :=
    (curve_regular (B := D b) (D b).standing.conditionI.continuousOn_K (D b).loss).1 _ trivial
  have he (b : I) := analyticAt_rexp.fun_comp (ht b).fun_neg
  have hd (u : ℕ) (hu : u ≤ k) : iteratedDeriv u F (t j) = z i j u - z a j u := by
    unfold F
    rw [iteratedDeriv_fun_sub (he a).contDiffAt (he i).contDiffAt,
      iteratedDeriv_evidence, iteratedDeriv_evidence, ← mul_sub,
      ← neg_sub, h.moments i a j u hu, pow_succ]
    rw [show ∀ (x y : ℝ), x * -(x * -1 * y) = (x*x)*y by intros; ring, ← mul_pow]
    norm_num
  rw [jet_zero]
  apply Contact.Order.energy (ht i) (ht a) (sub_eq_zero.mp (h.tie (hz 0 hp)))
  have ho := Contact.Order.of_jet ((he a).fun_sub (he i)) hp (by
    intro u _ hu
    rw [hd u (by omega), hz u hu, sub_self]) (by rw [hd p hk]; exact sub_ne_zero.mpr hne)
  rwa [hd p hk] at ho

theorem transverse (hk : 1 ≤ k) (hz : z i j 0 = z a j 0) (hd : z i j 1 ≠ z a j 1) :
    deriv ((D i).diagram (D a)) (t j) ≠ 0 := by
  rw [h.slope hk hz]
  exact div_ne_zero (sub_ne_zero.mpr hd) ((D a).jet_pos _).ne'

end Prescribed

open Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X}

namespace Prescribed

variable {D} {k : ℕ} {z : I → J → ℕ → ℝ} (h : Prescribed D t z k)

include h

omit [IsProbabilityMeasure q] in
theorem mass_eq (i a : I) : (priorMeasure (D i).φ (D i).W).real univ =
    (priorMeasure (D a).φ (D a).W).real univ := by
  simpa [jet] using h.mass i a

/-- The actual empirical curves simultaneously exhibit the prescribed
strict rankings and all the simple switches. The windows can be as
small as desired. Other switches outside them are possible. -/
theorem simultaneous [Finite I] [Finite J] (hk : 1 ≤ k)
    (hiid : IsIIDSample q Xs P) (hl : ∀ i, Integrable (D i).reference q) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ x in inProbability P, ∀ i a j,
      (z i j 0 < z a j 0 → (D i).sampleEnergy Xs x (t j) < (D a).sampleEnergy Xs x (t j)) ∧
      (z i j 0 = z a j 0 → z i j 1 ≠ z a j 1 →
        Branch ((D i).diagram (D a)) ((D i).sampleDiagram (D a) Xs x) 0 δ (t j)) := by
  simp only [eventually_all]
  intro i a j
  have H := diagram_limit hiid (hl i) (hl a)
  have he : ∀ᶠ x in inProbability P, z i j 0 < z a j 0 →
      (D i).sampleEnergy Xs x (t j) < (D a).sampleEnergy Xs x (t j) := by
    by_cases hz : z i j 0 < z a j 0
    · have hneg : (D i).diagram (D a) (t j) < 0 := sub_neg.mpr ((h.rank i a j).mpr hz)
      have ht := (H.value (t j)).comp
        (tendsto_id.prodMk (tendsto_const_nhds (x := t j)))
      exact (ht.eventually (gt_mem_nhds hneg)).mono fun _ h' _ => sub_neg.mp h'
    exact .of_forall fun _ h' => (hz h').elim
  by_cases hh : z i j 0 = z a j 0 ∧ z i j 1 ≠ z a j 1
  · have hb := H.branches (h.transverse hk hh.1 hh.2)
    rw [h.tie hh.1] at hb
    filter_upwards [hb] with δ hδ
    filter_upwards [he, hδ] with x hx hu
    exact ⟨hx, fun _ _ => hu⟩
  exact .of_forall fun _ => he.mono fun _ hx => ⟨hx, fun ha hb => (hh ⟨ha, hb⟩).elim⟩

end Prescribed

/-- Make the neighborhoods disjoint before sampling, also keeping
every switch strictly inside the positive-temperature half-line. -/
theorem separated_windows [Finite J] (ht : ∀ j, 0 < t j) (hi : Function.Injective t) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), (∀ j, δ < t j) ∧
      ∀ j a, j ≠ a → Disjoint (Icc (t j - δ) (t j + δ)) (Icc (t a - δ) (t a + δ)) := by
  refine (eventually_all.mpr fun j =>
    mem_of_superset (Ioo_mem_nhdsGT (ht j)) fun _ hu => hu.2).and ?_
  refine eventually_all.mpr fun j => eventually_all.mpr fun a => ?_
  by_cases he : j = a
  · exact .of_forall fun _ h => (h he).elim
  filter_upwards [Ioo_mem_nhdsGT (half_pos (abs_pos.mpr (sub_ne_zero.mpr (hi.ne he))))]
    with δ hδ _
  apply Set.disjoint_left.mpr
  intro s hs hu
  rcases le_total (t j) (t a) with hj|hj
  · have hh := hδ.2
    rw [abs_of_nonpos (sub_nonpos.mpr hj)] at hh
    linarith [hs.2, hu.1]
  have hh := hδ.2
  rw [abs_of_nonneg (sub_nonneg.mpr hj)] at hh
  linarith [hs.1, hu.2]

/-- A positive continuous density at an interior point puts its
image under a locally continuous observable in the support. -/
theorem density_support {d : ℕ} {W : Set (Fin d → ℝ)} {a g : (Fin d → ℝ) → ℝ}
    {w : Fin d → ℝ} (hw : W ∈ 𝓝 w) (ha : ContinuousAt a w) (hp : 0 < a w)
    (hm : Measurable g) (hg : ContinuousAt g w) :
    g w ∈ ((priorMeasure a W).map g).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hu
  obtain ⟨V, hv, ho, hy⟩ := mem_nhds_iff.mp hu
  apply lt_of_lt_of_le _ (measure_mono hv)
  rw [Measure.map_apply hm ho.measurableSet]
  have he : ∀ᶠ x in 𝓝 w, x ∈ g ⁻¹' V ∧ x ∈ W ∧ a w / 2 < a x :=
    Eventually.and (hg (ho.mem_nhds hy))
      ((show ∀ᶠ x in 𝓝 w, x ∈ W from hw).and (ha.eventually (lt_mem_nhds (half_lt_self hp))))
  obtain ⟨O, hO, hOp, hwO⟩ := mem_nhds_iff.mp he
  apply lt_of_lt_of_le _ (measure_mono (show O ⊆ g ⁻¹' V from fun _ h => (hO h).1))
  rw [priorMeasure, withDensity_apply _ hOp.measurableSet]
  refine lt_of_lt_of_le ?_ (setLIntegral_mono' (f := fun _ => ENNReal.ofReal (a w/2))
    hOp.measurableSet (fun x hx => ENNReal.ofReal_le_ofReal (hO hx).2.2.le))
  rw [setLIntegral_const, Measure.restrict_apply hOp.measurableSet,
    inter_eq_left.mpr (show O ⊆ W from fun _ h => (hO h).2.1)]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hp)).ne'
    (hOp.measure_pos volume ⟨w, hwO⟩).ne'

private theorem chart_support (R : ResolutionAtlas K B.φ B.W) (α : R.ι)
    {w : Fin B.d → ℝ} (hw : ∀ j, w j ∈ Ioo 0 (R.b α)) (hp : 0 < R.weight α w) :
    B.totalLoss (R.g α w) ∈ B.lossLaw.support := by
  let a (v : Fin B.d → ℝ) := (∏ j, v j ^ (R.h α j : ℝ)) * R.weight α v
  have hm : priorMeasure (R.χ * B.φ) B.W ≤ μ := by
    apply withDensity_mono
    filter_upwards [ae_restrict_mem B.standing.compact.measurableSet] with v hv
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (B.prior.nonneg hv) (R.χ_le_one v))
  have hn : (priorMeasure a (cube B.d (R.b α))).map (R.g α) ≤ μ := by
    refine le_trans ?_ hm
    change _ ≤ (volume.restrict B.W).withDensity
      (fun v => ENNReal.ofReal (R.χ v * B.φ v))
    rw [R.transport]
    exact Finset.single_le_sum (f := fun β =>
      Measure.map (R.g β) ((volume.restrict (cube B.d (R.b β))).withDensity
        fun u => ENNReal.ofReal ((∏ j, u j ^ (R.h β j : ℝ)) * R.weight β u)))
      (fun _ _ => bot_le) (Finset.mem_univ α)
  apply Measure.support_mono (Measure.map_mono hn B.totalLoss_measurable)
  rw [Measure.map_map B.totalLoss_measurable (R.g_measurable α)]
  have hi : cube B.d (R.b α) ∈ 𝓝 w := by
    have ho : IsOpen (univ.pi (fun _ : Fin B.d => Ioo (0:ℝ) (R.b α))) :=
      isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
    exact mem_of_superset (ho.mem_nhds (fun j _ => hw j)) fun x hx =>
      mem_cube.mpr fun j => Ioo_subset_Icc_self (hx j trivial)
  refine density_support hi ?_ ?_
    (B.totalLoss_measurable.comp (R.g_measurable α)) ?_
  · have hc : Continuous (fun v : Fin B.d → ℝ => ∏ j, v j ^ (R.h α j : ℝ)) := by
      simp only [rpow_natCast]
      fun_prop
    exact hc.continuousAt.mul ((R.weight_continuousOn α).continuousAt hi)
  · exact mul_pos (Finset.prod_pos fun j _ => rpow_pos_of_pos (hw j).1 _) hp
  · exact (B.totalLoss_continuous.comp (R.g_analytic α).continuousOn
      (R.g_mapsTo α)).continuousAt hi

/-- Every admissible singular model has a full one-sided interval
of losses in the support of its prior. The diagonal of one resolved
cube suffices, since the construction gives positive weight at zero. -/
theorem support_above : ∀ᶠ y in 𝓝[>] B.loss, y ∈ B.lossLaw.support := by
  obtain ⟨U, hu, hw, hk⟩ := B.standing.analyticOnNhd_excessLoss
  obtain ⟨A⟩ := exists_atlasData B.standing.compact B.prior hu hw hk
    B.standing.rfv.excessLoss_nonneg B.standing.mem (excessLoss_self q B.p B.w₀)
    B.zeroSet.loss_germ B.zeroSet.prior_germ
  let := A.nonempty_ι B.zeroSet.sublevel_mass
  let R := A.toResolutionAtlas
  let α : R.ι := Classical.arbitrary _
  have hp : 0 < R.weight α 0 := A.weight_pos α
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ), s < R.b α ∧ 0 < R.weight α (fun _ => s) := by
    have hd : Tendsto (fun s : ℝ => fun _ : Fin B.d => s) (𝓝[>] 0)
        (𝓝[ cube B.d (R.b α)] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_pi_nhds.mpr fun _ => nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (R.b_pos α)] with s hs
      exact mem_cube.mpr fun _ => Ioo_subset_Icc_self hs
    have hc := R.weight_continuousOn α 0
      (mem_cube.mpr fun _ => ⟨le_rfl, (R.b_pos α).le⟩)
    exact (Eventually.mono (Ioo_mem_nhdsGT (R.b_pos α)) fun _ h => h.2).and
      ((hc.tendsto.comp hd).eventually (lt_mem_nhds hp))
  obtain ⟨b, hb, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  let g (s : ℝ) := B.loss + ∏ j, s ^ (2 * R.k α j)
  have hc : Continuous g := by unfold g; fun_prop
  have hg : g 0 = B.loss := by
    obtain ⟨j, hj⟩ := R.active α
    unfold g
    rw [Finset.prod_eq_zero (Finset.mem_univ j)
      (zero_pow (show 2 * R.k α j ≠ 0 by omega)), add_zero]
  have hb' : B.loss < g b := lt_add_of_pos_right _ (Finset.prod_pos fun _ _ => pow_pos hb _)
  filter_upwards [Ioo_mem_nhdsGT hb'] with y hy
  rw [← hg] at hy
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo hb.le hc.continuousOn hy
  have hv : ∀ _ : Fin B.d, s ∈ Ioo 0 (R.b α) := fun _ => ⟨hs.1, (he hs).1⟩
  have hs' := B.chart_support R α (w := fun _ => s) hv (he hs).2
  rw [totalLoss, R.monomial α _ (mem_cube.mpr fun j => Ioo_subset_Icc_self (hv j))] at hs'
  exact hs'

/-- With equal optimal losses, *any* finite family of Wat09 basins
admits the prescribed rankings and crossings. There is no common
dimension, common minimizer, or overlap hypothesis. -/
theorem prescribe_equal [Finite I] [Finite J] {L : ℝ}
    (hl : ∀ i, (D i).loss = L) (ht : ∀ j, 0 < t j) (hi : Function.Injective t)
    (z : I → J → ℕ → ℝ) (k : ℕ) :
    ∃ f : I → ℝ → ℝ, ∃ hf : ∀ i, Bump (D i).loss (f i),
      Prescribed (fun i => (D i).shift (hf i)) t z k := by
  let S := {y | L < y ∧ ∀ i, y ∈ (D i).lossLaw.support}
  have he : ∀ᶠ y in 𝓝[>] L, y ∈ S := by
    refine Eventually.and self_mem_nhdsWithin (eventually_all.mpr fun i => ?_)
    rw [← hl i]
    exact (D i).support_above
  refine prescribe D (he.frequently.filter_mono (nhdsGT_le_nhdsNE _))
    (fun i _ h => h.2 i) ?_ ht hi z k
  exact fun i h => (hl i).not_gt h.1

end Rati.SLT.Phase.Basin
