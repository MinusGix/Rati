/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Probability
import SLT.FreeEnergy.Defs
import SLT.Setting.Basic
import SLT.SingularIntegrals.SingularityType
import Mathlib.Probability.StrongLaw

/-!
# Restricted empirical evidence and local SLT models

The index can tag disjoint measurable regions of one model or different
models with different dimensions. Any fixed model weights go into the
prior densities. For disjoint regions the posterior is exactly a ratio
of restricted evidence to evidence on the union.

A law of large numbers settles unequal losses. At equal losses a further
condition on the empirical reference fluctuations is essential. We give
the reduction for tight differences and prove cancellation for identical
reference likelihoods almost everywhere. The only heavy step, supplying
tight local remainders from [Wat09], lives in `RatiSLT.Analytic`.
-/

noncomputable section

namespace Rati.SLT

open SingularLearningTheory

/-- Posterior mean cost at inverse temperature β using SLT's actual sample
likelihood. The two evidence integrals differ only by the factor g. -/
def temperedCost {d : ℕ} {X Ω : Type*} (p : (Fin d → ℝ) → X → ℝ) (W : Set (Fin d → ℝ))
    (φ g : (Fin d → ℝ) → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) : ℝ :=
  evidence p W (g * φ) β Xs n ω / evidence p W φ β Xs n ω

namespace Phase

open Filter MeasureTheory Topology Real ProbabilityTheory SingularLearningTheory
open scoped ENNReal

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} {P : Measure Ω} {Xs : ℕ → Ω → X} {β : ℝ}

section Evidence

variable {d : ℕ} {p : (Fin d → ℝ) → X → ℝ} {W : Set (Fin d → ℝ)}
  {φ : (Fin d → ℝ) → ℝ} {w₀ : Fin d → ℝ}

/-- The actual likelihood integrand, including the local prior density. -/
def integrand (p : (Fin d → ℝ) → X → ℝ) (φ : (Fin d → ℝ) → ℝ)
    (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (w : Fin d → ℝ) :=
  exp (-(n * β * empiricalNegativeLogLikelihood p Xs n ω w)) * φ w

section Symmetry

variable {g u : (Fin d → ℝ) → ℝ} {n : ℕ} {ω : Ω}

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem temperedCost_integral :
    temperedCost p W φ g β Xs n ω =
      (∫ w in W, g w * integrand p φ β Xs n ω w) / evidence p W φ β Xs n ω := by
  unfold temperedCost
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ => by
    simp only [Pi.mul_apply, integrand]
    ring)

omit [MeasurableSpace X] [MeasurableSpace Ω] in
/-- A measure-preserving symmetry of a posterior allows a cost to be
replaced by its average over each pair. Only the sum of the two costs
is needed almost everywhere. This includes discontinuous decisions. -/
theorem temperedCost_symmetry {f : (Fin d → ℝ) → Fin d → ℝ}
    (hW : MeasurableSet W) (hp : MeasurePreserving f) (he : MeasurableEmbedding f)
    (hw : f ⁻¹' W = W)
    (hf : ∀ w, integrand p φ β Xs n ω (f w) = integrand p φ β Xs n ω w)
    (hg : IntegrableOn (fun w => g w * integrand p φ β Xs n ω w) W)
    (hu : ∀ᵐ w ∂volume.restrict W, g w + g (f w) = 2 * u w) :
    temperedCost p W φ g β Xs n ω = temperedCost p W φ u β Xs n ω := by
  let L := integrand p φ β Xs n ω
  let G := fun w => g w * L w
  have hπ := hp.restrict_preimage hW
  rw [hw] at hπ
  change Integrable G (volume.restrict W) at hg
  have hi : Integrable (fun w => G (f w)) (volume.restrict W) :=
    (hπ.integrable_comp_emb he (g := G)).mpr hg
  have ha : 2 * (∫ w in W, G w) = 2 * (∫ w in W, u w * L w) := by
    rw [two_mul]
    conv_lhs => rhs; rw [← hπ.integral_comp he G]
    rw [← integral_add hg hi, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hu] with w h
    change g w * L w + g (f w) * L (f w) = 2 * (u w * L w)
    rw [show L (f w) = L w from hf _, ← add_mul, h, mul_assoc]
  rw [temperedCost_integral, temperedCost_integral, mul_left_cancel₀ two_ne_zero ha]

omit [MeasurableSpace X] [MeasurableSpace Ω] in
theorem temperedCost_add_const (a : ℝ)
    (hz : 0 < evidence p W φ β Xs n ω)
    (hi : IntegrableOn (integrand p φ β Xs n ω) W)
    (hg : IntegrableOn (fun w => g w * integrand p φ β Xs n ω w) W) :
    temperedCost p W φ (fun w => g w + a) β Xs n ω =
      temperedCost p W φ g β Xs n ω + a := by
  rw [temperedCost_integral, temperedCost_integral]
  simp only [add_mul]
  rw [integral_add hg (hi.const_mul a), integral_const_mul, add_div]
  exact congrArg (_ + ·) (mul_div_cancel_right₀ a hz.ne')

end Symmetry

private theorem ae_continuous_integrand (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hiid : IsIIDSample q Xs P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ β, ContinuousOn (integrand p φ β Xs n ω) W := by
  have hc : ∀ᵐ ω ∂P, ∀ i, ContinuousOn (fun w => log (p w (Xs i ω))) W := by
    refine ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae
      (show ∀ᵐ x ∂q, ContinuousOn (fun w => log (p w x)) W from ?_)
    filter_upwards [hA.continuousOn, hA.pos] with x h hp
    refine ((continuousOn_const (c := log (p w₀ x))).sub h).congr fun w hw => ?_
    simp [logDensityRatio, log_div (hp w₀ hA.mem).ne' (hp w hw).ne']
  filter_upwards [hc] with ω hω β
  have hl : ContinuousOn (empiricalNegativeLogLikelihood p Xs n ω) W :=
    (continuousOn_finsetSum (Finset.range n) (fun i _ => hω i)).neg.div_const _
  exact (continuous_exp.comp_continuousOn
    ((continuousOn_const (c := (n : ℝ) * β)).mul hl).neg).mul hφ.continuousOn

/-- Positivity holds even when the prior vanishes along the singular locus. -/
theorem ae_regular (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (hiid : IsIIDSample q Xs P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ β, IntegrableOn (integrand p φ β Xs n ω) W ∧
      0 < evidence p W φ β Xs n ω := by
  filter_upwards [ae_continuous_integrand hA hφ hiid n] with ω hF β
  have hi := (hF β).integrableOn_compact (μ := volume) hA.compact
  refine ⟨hi, ?_⟩
  have hn : 0 ≤ᵐ[volume.restrict W] integrand p φ β Xs n ω :=
    (ae_restrict_mem hA.compact.measurableSet).mono fun w hw =>
      mul_nonneg (exp_pos _).le (hφ.nonneg hw)
  change 0 < ∫ w in W, integrand p φ β Xs n ω w
  rw [integral_pos_iff_support_of_nonneg_ae hn hi]
  by_contra! hzero
  have hf : ∀ᵐ w ∂volume.restrict W, integrand p φ β Xs n ω w = 0 :=
    ae_iff.mpr (nonpos_iff_eq_zero.mp hzero)
  have hsub : volume.restrict (W ∩ {w | excessLoss q p w₀ w < 1}) ≤ volume.restrict W :=
    Measure.restrict_mono Set.inter_subset_left le_rfl
  apply (hZ.sublevel_mass 1 one_pos).ne'
  have he : ∀ᵐ w ∂volume.restrict W, ENNReal.ofReal (φ w) = 0 := by
    filter_upwards [hf] with w hw
    unfold integrand at hw
    rw [(mul_eq_zero.mp hw).resolve_left (exp_ne_zero _), ENNReal.ofReal_zero]
  calc
    _ = ∫⁻ _ in W ∩ {w | excessLoss q p w₀ w < 1}, (0 : ℝ≥0∞) :=
      lintegral_congr_ae (ae_mono hsub he)
    _ = 0 := by simp

theorem ae_positive_evidence (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (hiid : IsIIDSample q Xs P) (n : ℕ) :
    ∀ᵐ ω ∂P, 0 < evidence p W φ β Xs n ω :=
  (ae_regular hA hφ hZ hiid n).mono fun _ h => (h β).2

/-- Measurability even for a temperature estimated from the same
data. The prior need only be integrable on this region. -/
theorem adaptive_energy_measurable (hp : Measurable (Function.uncurry p))
    (hφ : IntegrableOn φ W) (hiid : IsIIDSample q Xs P) {b : Ω → ℝ}
    (hb : AEMeasurable b P) (n : ℕ) :
    AEMeasurable (fun ω => freeEnergy p W φ (b ω) Xs n ω) P := by
  have hN : Measurable (Function.uncurry (empiricalNegativeLogLikelihood p Xs n)) := by
    change Measurable (fun v : Ω × (Fin d → ℝ) =>
      -(∑ i ∈ Finset.range n, log (p v.2 (Xs i v.1))) / (n : ℝ))
    refine (Finset.measurable_fun_sum (Finset.range n) (f := fun i (v : Ω × (Fin d → ℝ)) =>
      log (p v.2 (Xs i v.1))) (fun i _ => ?_)).neg.div_const (n : ℝ)
    exact measurable_log.comp
      (hp.comp (measurable_snd.prodMk ((hiid.measurePreserving i).measurable.comp measurable_fst)))
  have hprod : AEStronglyMeasurable
      (fun v : Ω × (Fin d → ℝ) => integrand p φ (b v.1) Xs n v.1 v.2)
      (P.prod (volume.restrict W)) :=
    ((aemeasurable_const.mul hb.comp_fst).mul hN.aemeasurable).neg.exp.aestronglyMeasurable.mul
      hφ.aestronglyMeasurable.comp_snd
  exact hprod.integral_prod_right'.aemeasurable.log.neg

theorem energy_measurable (hp : Measurable (Function.uncurry p))
    (hφ : IntegrableOn φ W) (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    AEMeasurable (freeEnergy p W φ β Xs n) P :=
  adaptive_energy_measurable hp hφ hiid aemeasurable_const n

/-- Free energy is concave as a function of inverse temperature. Apply
convexity of exp to the two *normalized* log likelihoods and integrate.
The event works simultaneously at all temperatures. -/
theorem ae_concave_energy (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (hiid : IsIIDSample q Xs P) (n : ℕ) :
    ∀ᵐ ω ∂P, ConcaveOn ℝ Set.univ (fun β => freeEnergy p W φ β Xs n ω) := by
  filter_upwards [ae_regular hA hφ hZ hiid n] with ω hω
  let F (β : ℝ) := freeEnergy p W φ β Xs n ω
  let g (β : ℝ) := integrand p φ β Xs n ω
  let μ := volume.restrict W
  have hi (x : ℝ) : Integrable (g x) μ := (hω x).1
  have hz (x : ℝ) : ∫ w, g x w ∂μ = exp (-F x) := by
    rw [show F x = -log (evidence p W φ x Xs n ω) from rfl, neg_neg, exp_log (hω x).2]
    rfl
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  let u := a * x + b * y
  let c := a * F x + b * F y
  have h := integral_mono_ae ((hi u).const_mul (exp c))
    (((hi x).const_mul (a * exp (F x))).add ((hi y).const_mul (b * exp (F y))))
    (by
      filter_upwards [ae_restrict_mem hA.compact.measurableSet] with w hw
      let L := empiricalNegativeLogLikelihood p Xs n ω w
      have he := convexOn_exp.2 (Set.mem_univ (F x + -(n * x * L)))
        (Set.mem_univ (F y + -(n * y * L))) ha hb hab
      simp only [smul_eq_mul] at he
      rw [show a * (F x + -(n * x * L)) + b * (F y + -(n * y * L)) =
        c + -(n * u * L) by unfold c u; ring, exp_add c, exp_add (F x), exp_add (F y),
        ← mul_assoc a, ← mul_assoc b] at he
      simp only [Pi.add_apply, g, integrand, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right he (hφ.nonneg hw))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add ((hi x).const_mul _) ((hi y).const_mul _),
    integral_const_mul, integral_const_mul, hz, hz, hz, mul_assoc a, mul_assoc b,
    ← exp_add c, ← exp_add (F x), ← exp_add (F y), add_neg_cancel, add_neg_cancel,
    exp_zero, mul_one, mul_one,
    hab, exp_le_one_iff, ← sub_eq_add_neg, sub_nonpos] at h
  exact h

omit [MeasurableSpace X] [MeasurableSpace Ω] in
/-- Factoring out a constant log loss works also for a cost-weighted
integral, without a positivity or integrability hypothesis on the cost. -/
theorem evidence_shift {p' : (Fin d → ℝ) → X → ℝ} {n : ℕ} {ω : Ω} {c : ℝ}
    (hW : MeasurableSet W) (hn : 0 < n)
    (he : ∀ w ∈ W, ∀ i ∈ Finset.range n, log (p' w (Xs i ω)) = log (p w (Xs i ω)) - c) :
    evidence p' W φ β Xs n ω = exp (-(n * β * c)) * evidence p W φ β Xs n ω := by
  unfold evidence
  rw [← integral_const_mul]
  refine setIntegral_congr_fun hW fun w hw => ?_
  have hfit : empiricalNegativeLogLikelihood p' Xs n ω w =
      empiricalNegativeLogLikelihood p Xs n ω w + c := by
    have : (n : ℝ) ≠ 0 := by positivity
    rw [empiricalNegativeLogLikelihood, empiricalNegativeLogLikelihood,
      Finset.sum_congr rfl (he w hw), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [hfit, ← mul_assoc, ← exp_add]
  congr 2
  ring

omit [MeasurableSpace X] [MeasurableSpace Ω] in
/-- An exact change of free energy when the likelihood has a constant
log penalty on the observed support. No asymptotic expansion is used. -/
theorem energy_shift {p' : (Fin d → ℝ) → X → ℝ} {n : ℕ} {ω : Ω} {c : ℝ}
    (hW : MeasurableSet W) (hn : 0 < n) (hz : 0 < evidence p W φ β Xs n ω)
    (he : ∀ w ∈ W, ∀ i ∈ Finset.range n, log (p' w (Xs i ω)) = log (p w (Xs i ω)) - c) :
    freeEnergy p' W φ β Xs n ω = freeEnergy p W φ β Xs n ω + n * β * c := by
  have h := evidence_shift (β := β) (φ := φ) hW hn he
  rw [freeEnergy, freeEnergy, h, log_mul (exp_ne_zero _) hz.ne', log_exp]
  ring

variable [Fintype I] [Nonempty I]

theorem posterior_of_evidence (Z : I → ℝ) (hZ : ∀ i, 0 < Z i) (i : I) :
    posterior (fun j => -log (Z j)) i = Z i / ∑ j, Z j := by
  simp only [posterior_apply, neg_neg, exp_log (hZ _)]

/-- A simultaneous posterior on a union, with no approximation or
regularity assumptions on the boundaries besides measurability. -/
theorem restricted_posterior {U : I → Set (Fin d → ℝ)} {v : I → Fin d → ℝ}
    (hd : Pairwise (Function.onFun Disjoint U)) (hiid : IsIIDSample q Xs P)
    (hA : ∀ i, StandingAssumptions 2 q p (U i) (v i))
    (hφ : ∀ i, FundamentalConditionII φ (U i))
    (hZ : ∀ i, ZeroSetConditions (excessLoss q p (v i)) φ (U i)) (β : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ i, posterior (fun j => freeEnergy p (U j) φ β Xs n ω) i =
      evidence p (U i) φ β Xs n ω / evidence p (⋃ j, U j) φ β Xs n ω := by
  have hc := ae_all_iff.mpr fun i =>
    ae_regular (hA i) (hφ i) (hZ i) hiid n
  filter_upwards [hc] with ω hω i
  have he : evidence p (⋃ j, U j) φ β Xs n ω = ∑ j, evidence p (U j) φ β Xs n ω := by
    simpa only [Finset.mem_univ, Set.iUnion_true, evidence, integrand] using
      integral_biUnion_finset (f := integrand p φ β Xs n ω) (μ := volume) Finset.univ
        (s := U) (fun j _ => (hA j).compact.measurableSet) (fun _ _ _ _ h => hd h)
        (fun j _ => (hω j β).1)
  rw [he]
  exact posterior_of_evidence _ (fun j => (hω j β).2) i

end Evidence

/-- A local learning problem of known singularity type. The dimension,
minimizer, prior and local exponents can all depend on the basin index.
The data distribution is shared. -/
structure Basin (q : Measure X) where
  d : ℕ
  p : (Fin d → ℝ) → X → ℝ
  W : Set (Fin d → ℝ)
  φ : (Fin d → ℝ) → ℝ
  w₀ : Fin d → ℝ
  lam : ℝ
  m : ℕ
  standing : StandingAssumptions 2 q p W w₀
  prior : FundamentalConditionII φ W
  zeroSet : ZeroSetConditions (excessLoss q p w₀) φ W
  exponents : HasLLCExponentsOn (priorMeasure φ Set.univ) W (excessLoss q p w₀) lam m

namespace Basin

variable (B C : Basin q)

def reference (x : X) : ℝ := log (B.p B.w₀ x)

def loss := expectedNegativeLogLikelihood q B.p B.w₀

def fit (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  empiricalNegativeLogLikelihood B.p Xs x.1 x.2 B.w₀

def profile (β : ℝ) := Profile.basin β B.loss B.lam B.m

def energy (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  freeEnergy B.p B.W B.φ β Xs x.1 x.2

/-- Extensive fluctuation at the minimizer. It can be of order `√n`. -/
def noise (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  x.1 * β * (B.fit Xs x - B.loss)

/-- This is the term controlled in law by the analytic theorem. -/
def residual (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  B.energy β Xs x - B.noise β Xs x - (B.profile β).score x.1

/-- The temperature-independent part of the local profile. -/
def penalty (n : ℕ) := B.lam * log n - ((B.m : ℝ) - 1) * log (log n)

omit [MeasurableSpace Ω] in
theorem energy_eq (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    B.energy β Xs x = β * (x.1 * B.fit Xs x) + B.penalty x.1 + B.residual β Xs x := by
  unfold residual noise profile Profile.basin Profile.score penalty
  ring

/-- Subtracting the extensive term and both log penalties leaves a
concave remainder as a function of β. -/
theorem ae_concave_residual (hiid : IsIIDSample q Xs P) (n : ℕ) :
    ∀ᵐ ω ∂P, ConcaveOn ℝ Set.univ (fun β => B.residual β Xs (n, ω)) := by
  filter_upwards [ae_concave_energy B.standing B.prior B.zeroSet hiid n] with ω hω
  refine ⟨convex_univ, fun x hx y hy a b ha hb hab => ?_⟩
  have he := hω.2 hx hy ha hb hab
  simp only [smul_eq_mul] at he
  simp only [residual, noise, profile, Profile.basin, Profile.score, energy, smul_eq_mul]
  linear_combination he - (B.lam * log n - ((B.m : ℝ) - 1) * log (log n)) * hab

theorem measurable_reference : Measurable B.reference :=
  measurable_log.comp (B.standing.measurable.comp (measurable_const.prodMk measurable_id))

theorem measurable_fit (hiid : IsIIDSample q Xs P) (n : ℕ) :
    Measurable (fun ω => B.fit Xs (n, ω)) :=
  (Finset.measurable_fun_sum (Finset.range n) (f := fun i ω => B.reference (Xs i ω))
    (fun i _ => B.measurable_reference.comp (hiid.measurePreserving i).measurable)).neg.div_const
      (n : ℝ)

theorem measurable_energy (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    AEMeasurable (fun ω => B.energy β Xs (n, ω)) P :=
  energy_measurable B.standing.measurable
    (B.prior.continuousOn.integrableOn_compact B.standing.compact) hiid β n

theorem singularityType :
    IsSingularityType (excessLoss q B.p B.w₀) B.φ B.W B.lam B.m :=
  (isSingularityType_iff B.standing.compact.measurableSet (fun _ hw => B.prior.nonneg hw)
    (B.prior.continuousOn.aemeasurable B.standing.compact.measurableSet)).mpr B.exponents

/-- A common reference log likelihood cancels on the *same* sample.
Equality of expectations alone would not suffice. -/
theorem noise_eq (hiid : IsIIDSample q Xs P) (he : B.reference =ᵐ[q] C.reference) (β : ℝ) :
    ∀ᵐ ω ∂P, ∀ n, B.noise β Xs (n, ω) = C.noise β Xs (n, ω) := by
  have hs : ∀ᵐ ω ∂P, ∀ i, B.reference (Xs i ω) = C.reference (Xs i ω) :=
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae he
  have hl : B.loss = C.loss := congrArg Neg.neg (integral_congr_ae he)
  filter_upwards [hs] with ω h n
  have hf : B.fit Xs (n, ω) = C.fit Xs (n, ω) :=
    congrArg (fun z : ℝ => -z / n) (Finset.sum_congr (s₁ := Finset.range n) rfl fun i _ => h i)
  simp only [noise, hf, hl]

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem fit_ae_tendsto (hiid : IsIIDSample q Xs P) (hint : Integrable B.reference q) :
    ∀ᵐ ω ∂P, Tendsto (fun n => B.fit Xs (n, ω)) atTop (𝓝 B.loss) := by
  have h₀ := hiid.measurePreserving 0
  have hm := B.measurable_reference
  have hd : ∀ i, IdentDistrib (B.reference ∘ Xs i) (B.reference ∘ Xs 0) P P :=
    fun i => (show IdentDistrib (Xs i) (Xs 0) P P from
      ⟨(hiid.measurePreserving i).measurable.aemeasurable, h₀.measurable.aemeasurable,
        (hiid.measurePreserving i).map_eq.trans h₀.map_eq.symm⟩).comp hm
  have hs := strong_law_ae_real (fun i => B.reference ∘ Xs i)
    (h₀.integrable_comp_of_integrable hint)
    (fun _ _ h => (hiid.indep.indepFun h).comp hm hm) hd
  have he : (∫ ω, B.reference (Xs 0 ω) ∂P) = ∫ x, B.reference x ∂q := by
    exact (integral_map h₀.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ x, B.reference x ∂μ) h₀.map_eq)
  filter_upwards [hs] with ω hω
  dsimp only [Function.comp_def] at hω
  rw [he] at hω
  exact hω.neg.congr fun _ => (neg_div _ _).symm

theorem fit_tendsto (hiid : IsIIDSample q Xs P) (hint : Integrable B.reference q) :
    Tendsto (B.fit Xs) (inProbability P) (𝓝 B.loss) :=
  tendsto_inProbability_iff.mpr (tendstoInMeasure_of_tendsto_ae
    (fun n => (B.measurable_fit hiid n).aestronglyMeasurable) (B.fit_ae_tendsto hiid hint))

theorem energy_div (hiid : IsIIDSample q Xs P) (hint : Integrable B.reference q)
    (hr : Tight P (B.residual β Xs)) :
    Tendsto (fun x => B.energy β Xs x / (x.1 : ℝ)) (inProbability P)
      (𝓝 (B.profile β).linear) := by
  have hn := ((B.fit_tendsto hiid hint).sub_const B.loss).const_mul β
  have h := ((hr.div_tendsto_zero tendsto_natCast_atTop_atTop).add hn).add
    ((B.profile β).score_div.comp horizon)
  simp only [sub_self, mul_zero, add_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [horizon.eventually (eventually_gt_atTop 0)] with x hx
  have ht : (0 : ℝ) < x.1 := by exact_mod_cast hx
  simp only [Function.comp_apply, residual, noise]
  field_simp
  ring

/-- An exact comparison on a common data stream. The two extensive
fluctuations may be large, provided their *difference* stays tight. -/
theorem gap_tight (hr : Tight P (B.residual β Xs)) (hr' : Tight P (C.residual β Xs))
    (he : Tight P (fun x => B.noise β Xs x - C.noise β Xs x)) :
    Tight P (fun x => B.energy β Xs x - C.energy β Xs x -
      ((B.profile β).score x.1 - (C.profile β).score x.1)) := by
  refine (he.sub (hr'.sub hr)).congr (Eventually.of_forall fun x => ?_)
  unfold residual
  ring

theorem noise_sub_tight (hiid : IsIIDSample q Xs P) (he : B.reference =ᵐ[q] C.reference)
    (β : ℝ) : Tight P (fun x => B.noise β Xs x - C.noise β Xs x) := by
  have ht : Tight P (fun _ => 0) := fun ε hε =>
    ⟨0, Eventually.of_forall fun n => by simpa using hε.le⟩
  refine ht.congr (eventually_of_ae (Eventually.of_forall fun n => ?_))
  filter_upwards [B.noise_eq C hiid he β] with ω hω
  exact (sub_eq_zero.mpr (hω n)).symm

variable (D : I → Basin q)

def energies (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (i : I) := (D i).energy β Xs x

def profiles (β : ℝ) (i : I) := (D i).profile β

omit [IsProbabilityMeasure P] in
/-- The normalizing constant is the sum of all local evidences, even
for components of different dimensions. -/
theorem posterior_eq [Fintype I] [Nonempty I] (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ i, posterior (energies D β Xs (n, ω)) i =
      evidence (D i).p (D i).W (D i).φ β Xs n ω /
        ∑ j, evidence (D j).p (D j).W (D j).φ β Xs n ω := by
  have hp := ae_all_iff.mpr fun i => ae_positive_evidence (β := β)
    (D i).standing (D i).prior (D i).zeroSet hiid n
  filter_upwards [hp] with ω hω
  exact posterior_of_evidence _ hω

/-- No cancellation hypothesis at *unequal* losses. For equal losses,
boundedness in probability of the difference suffices. -/
theorem phaseLaw_of_tight (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q)
    (hr : ∀ i, Tight P ((D i).residual β Xs))
    (ht : ∀ i j, (D i).loss = (D j).loss →
      Tight P (fun x => (D i).noise β Xs x - (D j).noise β Xs x)) :
    PhaseLaw P (energies D β Xs) (profiles D β) where
  separate i j hij := by
    rcases hij with h | ⟨he, h⟩
    · apply Profile.gap_of_linear (tendsto_natCast_atTop_atTop.comp horizon) _ (sub_pos.mpr h)
      simp only [sub_div, Function.comp_apply]
      exact ((D j).energy_div hiid (hint j) (hr j)).sub ((D i).energy_div hiid (hint i) (hr i))
    · have he' : (D i).loss = (D j).loss := mul_left_cancel₀ hβ.ne' he
      have hg := (D j).gap_tight (D i) (hr j) (hr i) (ht j i he'.symm)
      refine (hg.add_atTop ((Profile.Ahead.gap (a := profiles D β i)
        (b := profiles D β j) (.inr ⟨he, h⟩)).comp horizon)).congr fun x => ?_
      exact add_sub_cancel _ _
  coexist i j he := by
    have hl : (D i).loss = (D j).loss := mul_left_cancel₀ hβ.ne' (congrArg Profile.linear he)
    have hg := (D i).gap_tight (D j) (hr i) (hr j) (ht i j hl)
    change (D i).profile β = (D j).profile β at he
    simpa only [he, sub_self, sub_zero, energies] using hg

end Basin

end Phase

end Rati.SLT
