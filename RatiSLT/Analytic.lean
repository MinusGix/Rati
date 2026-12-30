/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Empirical
import RatiSLT.Phase.Condensation
import RatiSLT.Phase.Visibility
import RatiSLT.Phase.Signal
import RatiSLT.Phase.Temperature
import SLT.EmpiricalProcess
import SLT.FreeEnergy
import SLT.BayesGibbs

/-!
# Posterior decision rates from the analytic free-energy formula

This optional module loads the full resolution theorem. It allows arbitrary
observation spaces under SLT's standing assumptions. Apply the free-energy
formula twice, to the prior density and to the cost-weighted prior density.
The extensive random term cancels on the same data. Tightness of the two
remainders separately suffices for a two-sided rate in probability.

For competing basins, the same theorem supplies tightness of the actual
empirical residuals. We also derive the expected free-energy difference
and the relation to the Bayes generalization error at unit temperature.
-/

namespace Rati.SLT

open SingularLearningTheory MeasureTheory Filter Topology Phase
open scoped ENNReal

variable {d : ℕ} {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : (Fin d → ℝ) → X → ℝ} {W : Set (Fin d → ℝ)} {w₀ : Fin d → ℝ}
  {φ g : (Fin d → ℝ) → ℝ} {Xs : ℕ → Ω → X} {β : ℝ}

/-- Watanabe's [Wat09, Corollary 6.1(1)] with *specified* exponents.
The volume computation determines both coefficients by uniqueness. -/
theorem free_energy_formula_of_exponents {l : ℝ} {m : ℕ}
    (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (ht : HasLLCExponentsOn (priorMeasure φ Set.univ) W (excessLoss q p w₀) l m)
    (hβ : 0 < β) (hiid : IsIIDSample q Xs P) :
    ∃ R : ℕ → Ω → ℝ, (∀ n ≥ 2, ∀ᵐ ω ∂P, freeEnergy p W φ β Xs n ω =
        n * β * empiricalNegativeLogLikelihood p Xs n ω w₀ + l * Real.log n -
        ((m : ℝ) - 1) * Real.log (Real.log n) + R n ω) ∧
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
        (_ : IsProbabilityMeasure P') (Y : Ω' → ℝ),
        TendstoInDistribution R atTop Y (fun _ => P) P' := by
  obtain ⟨l₀, m₀, _, _, ht₀, h⟩ := free_energy_formula q p W w₀ hA φ hφ hZ
  have hW := hA.compact.measurableSet
  have hs : IsSingularityType (excessLoss q p w₀) φ W l m :=
    (isSingularityType_iff hW (fun _ hw => hφ.nonneg hw)
      (hφ.continuousOn.aemeasurable hW)).mpr ht
  obtain ⟨rfl, rfl⟩ := ht₀.unique hs
  exact h β hβ Ω Xs P hiid

private theorem log_expansion {l : ℝ} {m : ℕ} (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (ht : HasLLCExponentsOn (priorMeasure φ Set.univ) W (excessLoss q p w₀) l m)
    (hβ : 0 < β) (hiid : IsIIDSample q Xs P) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ → Ω → ℝ, ∃ B : ℝ, ∀ᶠ n in atTop,
      P {ω | B < ‖R n ω‖} ≤ ENNReal.ofReal ε ∧
      ∀ᵐ ω ∂P, freeEnergy p W φ β Xs n ω =
        n * β * empiricalNegativeLogLikelihood p Xs n ω w₀ + l * Real.log n -
        ((m : ℝ) - 1) * Real.log (Real.log n) + R n ω := by
  obtain ⟨R, he, Ω', mΩ', P', hP', Y, hY⟩ :=
    free_energy_formula_of_exponents hA hφ hZ ht hβ hiid
  obtain ⟨B, N, hb⟩ := hY.eventually_measure_norm_gt_le hε
  refine ⟨R, B, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n hn hn'
  exact ⟨hb n hn, he n hn'⟩

/-- Posterior mean cost at inverse temperature β using SLT's actual sample
likelihood. The two evidence integrals differ only by the factor g. -/
noncomputable def temperedCost (p : (Fin d → ℝ) → X → ℝ) (W : Set (Fin d → ℝ))
    (φ g : (Fin d → ℝ) → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) : ℝ :=
  evidence p W (g * φ) β Xs n ω / evidence p W φ β Xs n ω

private theorem ratio_identity {x y s A l m l' m' R R' : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hs : 1 < s)
    (h : -Real.log x = A + l * Real.log s - (m - 1) * Real.log (Real.log s) + R)
    (h' : -Real.log y = A + l' * Real.log s - (m' - 1) * Real.log (Real.log s) + R') :
    y / x = Real.exp (R - R') * (s ^ (l - l') * Real.log s ^ (m' - m)) := by
  have hs₀ : 0 < s := by linarith
  have hlog := Real.log_pos hs
  apply Real.log_injOn_pos (div_pos hy hx) (by rw [Set.mem_Ioi]; positivity)
  change Real.log (y / x) = _
  rw [Real.log_div hy.ne' hx.ne', Real.log_mul (Real.exp_pos _).ne' (by positivity),
    Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_rpow hs₀,
    Real.log_rpow hlog]
  linarith

/-- Two-sided empirical decision rate under the full SLT hypotheses. The
prior conditions must hold separately for φ and gφ, possibly with different
singularity types. At β = 1 this is the ordinary posterior mean.
The exceptional probability tends below any prescribed tolerance. The
constants can depend on the tolerance and on β. -/
theorem temperedCost_rate {l l' : ℝ} {m m' : ℕ}
    (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hφ' : FundamentalConditionII (g * φ) W)
    (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (hZ' : ZeroSetConditions (excessLoss q p w₀) (g * φ) W)
    (ht : HasLLCExponentsOn (priorMeasure φ Set.univ) W (excessLoss q p w₀) l m)
    (ht' : HasLLCExponentsOn (priorMeasure (g * φ) Set.univ) W (excessLoss q p w₀) l' m')
    (hβ : 0 < β) (hiid : IsIIDSample q Xs P) :
    HasRateInProbability P (temperedCost p W φ g β Xs)
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ ((m' : ℝ) - m)) := by
  intro ε hε
  have hδ := half_pos hε
  obtain ⟨R, B, h⟩ := log_expansion hA hφ hZ ht hβ hiid hδ
  obtain ⟨R', B', h'⟩ := log_expansion hA hφ' hZ' ht' hβ hiid hδ
  refine ⟨Real.exp (-B - B'), Real.exp_pos _, Real.exp (B + B'), Real.exp_pos _, ?_⟩
  filter_upwards [h, h', eventually_gt_atTop (1 : ℕ)] with n hn hn' hn1
  have hbad := (measure_union_le _ _).trans (add_le_add hn.1 hn'.1)
  rw [← ENNReal.ofReal_add hδ.le hδ.le, add_halves] at hbad
  refine le_trans (measure_mono_ae ?_) hbad
  filter_upwards [hn.2, hn'.2, ae_positive_evidence hA hφ hZ hiid (β := β) n,
    ae_positive_evidence hA hφ' hZ' hiid (β := β) n] with ω hF hF' hx hy
  intro he
  by_contra hok
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, Real.norm_eq_abs] at hok
  obtain ⟨h₁, h₂⟩ := abs_le.mp hok.1
  obtain ⟨h₃, h₄⟩ := abs_le.mp hok.2
  have hs : (1 : ℝ) < n := by exact_mod_cast hn1
  have hlog := Real.log_pos hs
  have hr : 0 ≤ (n : ℝ) ^ (l - l') * Real.log n ^ ((m' : ℝ) - m) := by positivity
  apply he
  unfold temperedCost
  unfold freeEnergy at hF hF'
  rw [ratio_identity hx hy hs hF hF']
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hr,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hr⟩

/-- Existence version. The same two singularity types work for every
fixed positive inverse temperature and every IID sample of the data law. -/
theorem exists_temperedCost_rate (hA : StandingAssumptions 2 q p W w₀)
    (hφ : FundamentalConditionII φ W) (hφ' : FundamentalConditionII (g * φ) W)
    (hZ : ZeroSetConditions (excessLoss q p w₀) φ W)
    (hZ' : ZeroSetConditions (excessLoss q p w₀) (g * φ) W) :
    ∃ (l l' : ℝ) (m m' : ℕ), 0 < l ∧ 0 < l' ∧ 1 ≤ m ∧ 1 ≤ m' ∧
      HasLLCExponentsOn (priorMeasure φ Set.univ) W (excessLoss q p w₀) l m ∧
      HasLLCExponentsOn (priorMeasure (g * φ) Set.univ) W (excessLoss q p w₀) l' m' ∧
      ∀ (β : ℝ), 0 < β → ∀ (Ω : Type*) [MeasurableSpace Ω]
        (Xs : ℕ → Ω → X) (P : Measure Ω) [IsProbabilityMeasure P], IsIIDSample q Xs P →
        HasRateInProbability P (temperedCost p W φ g β Xs)
          (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ ((m' : ℝ) - m)) := by
  obtain ⟨l, m, hl, hm, ht, _⟩ := free_energy_formula.{_, 0} q p W w₀ hA φ hφ hZ
  obtain ⟨l', m', hl', hm', ht', _⟩ := free_energy_formula.{_, 0} q p W w₀ hA (g * φ) hφ' hZ'
  have hW := hA.compact.measurableSet
  have h := (isSingularityType_iff hW (fun _ hw => hφ.nonneg hw)
    (hφ.continuousOn.aemeasurable hW)).mp ht
  have h' := (isSingularityType_iff hW (fun _ hw => hφ'.nonneg hw)
    (hφ'.continuousOn.aemeasurable hW)).mp ht'
  refine ⟨l, l', m, m', hl, hl', hm, hm', h, h', ?_⟩
  intro β hβ Ω _ Xs P _ hiid
  exact temperedCost_rate hA hφ hφ' hZ hZ' h h' hβ hiid

/-! ## Competing local free energies -/

noncomputable section

namespace Phase.Basin

variable {I : Type*} (B : Basin q)

private theorem residual_congr {R S : ℕ → Ω → ℝ}
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (h : TendstoInDistribution R atTop Y (fun _ => P) P')
    (hm : ∀ n, AEMeasurable (S n) P) (he : ∀ᶠ n in atTop, R n =ᵐ[P] S n) :
    TendstoInDistribution S atTop Y (fun _ => P) P' := by
  refine ⟨hm, h.aemeasurable_limit, h.tendsto.congr' ?_⟩
  filter_upwards [he] with n hn
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_congr hn)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_residual (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    AEMeasurable (fun ω => B.residual β Xs (n, ω)) P := by
  have hn := (aemeasurable_const (μ := P) (b := (n : ℝ) * β)).mul
    ((B.measurable_fit hiid n).aemeasurable.sub (aemeasurable_const (b := B.loss)))
  exact ((B.measurable_energy hiid β n).sub hn).sub
    (aemeasurable_const (b := (B.profile β).score n))

/-- The *defined* local residual converges in law, with no unspecified
modification of the energy. The limit space can differ between basins. -/
theorem formula (hβ : 0 < β) (hiid : IsIIDSample q Xs P) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P') (Y : Ω' → ℝ),
      TendstoInDistribution (fun n ω => B.residual β Xs (n, ω)) atTop Y (fun _ => P) P' := by
  obtain ⟨R, he, Ω', mΩ', P', hP', Y, hY⟩ :=
    free_energy_formula_of_exponents B.standing B.prior B.zeroSet B.exponents hβ hiid
  refine ⟨Ω', mΩ', P', hP', Y, residual_congr hY (B.measurable_residual hiid β) ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  filter_upwards [he n hn] with ω hω
  simp only [residual, energy, noise, fit, profile, Profile.basin, Profile.score, hω]
  ring

theorem residual_tight (hβ : 0 < β) (hiid : IsIIDSample q Xs P) :
    Tight P (B.residual β Xs) := by
  obtain ⟨_, _, _, _, _, hY⟩ := B.formula hβ hiid
  intro ε hε
  obtain ⟨K, N, hk⟩ := hY.eventually_measure_norm_gt_le hε
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ENNReal.toReal_le_of_le_ofReal hε.le (by simpa only [Real.norm_eq_abs] using hk n hn)

/-- Equal population loss implies equality of the log likelihoods at the
minimizers, up to null sets. This is an *extra* assumption across basins. -/
def Coherent (D : I → Basin q) : Prop :=
  ∀ i j, (D i).loss = (D j).loss → (D i).reference =ᵐ[q] (D j).reference

variable (D : I → Basin q)

/-- The Gaussian limit for the complete vector of centered log odds
against `a`. A single application of [Wat09, Theorem 5.9] retains all
the correlations. Global resolution enters through the individual
local remainders. -/
theorem joint [Fintype I] (a : I) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
        (Z : Ω' → I → ℝ), Joint D a β Xs P Z Q := by
  let f := fun i => (D i).contrast (D a)
  have hm (i) : Measurable (f i) := (D i).measurable_reference.sub (D a).measurable_reference
  obtain ⟨Ω', mΩ', Q, hQ, ⟨E⟩⟩ := convergence_of_empirical_process q
    (Set.range (Coordinates.point (I := I))) (Set.finite_range _).isCompact
    2 ⟨0, by norm_num⟩ (Coordinates.linear f) (Coordinates.measurable hm)
    (ae_of_all _ fun x => (Coordinates.continuous f x).continuousOn) (Coordinates.analytic h₂)
    Xs P hiid
  exact ⟨Ω', mΩ', Q, hQ, _, joint_of_process D a hiid hβ hint
    (fun i => (D i).residual_tight hβ hiid) h₂ E⟩

/-- Exact survival support from the local models themselves. Equal
losses can conceal distinct references, even with singular contrast
covariance. No unknown limiting law occurs in the criterion. -/
theorem visible_support [Fintype I] [Nonempty I] (a : I) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    SupportLaw P (energies D β Xs) (Visible D) := by
  obtain ⟨_, _, _, _, _, h⟩ := joint D a hβ hiid hint h₂
  exact h.visible_support hβ hiid hint h₂ (fun i => (D i).residual_tight hβ hiid)

/-- The posterior mass vanishes in probability exactly off the visible
set. See `visible_iff` for its three model-level conditions. -/
theorem vanishes_iff [Fintype I] [Nonempty I] (a : I) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (i : I) :
    TendstoInMeasure P (fun n ω => posterior (energies D β Xs (n, ω)) i)
      atTop (fun _ => 0) ↔ ¬ Visible D i :=
  (visible_support D a hβ hiid hint h₂).vanishes_iff i

/-- An empirical experiment allowing distinct equal-loss references. -/
def vertexExperiment [Fintype I] [Nonempty I] (a : I) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) : Experiment Ω I where
  P := P
  energy := energies D β Xs
  measurable n i := (D i).measurable_energy hiid β n
  active := Visible D
  law := visible_support D a hβ hiid hint h₂

open Rati.Condensation Rati.Condensation.CommonRecovery Rati.Learning in
/-- **From singular learning to the common observable.** A pair of
states contributes an edge if one reader can get a common report
from two visible basins. Connected components are exact even for
infinite state spaces and noisy, heterogeneous finite sensors. -/
theorem learnablePart_vertices {R Θ : Type} {Y : R → Type} [∀ r, Fintype (Y r)]
    [Fintype I] [Nonempty I] (S : Finset R) (H : R → Θ → I → Basin q)
    (K : ∀ r, Channel I (Y r) ℝ) (a : I) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ r x i, Integrable (H r x i).reference q)
    (h₂ : ∀ r x i, MemLp ((H r x i).contrast (H r x a)) 2 q) :
    learnablePart S (reader
      (fun r x => vertexExperiment (H r x) a hβ hiid (hint r x) (h₂ r x)) K) =
    components S (fun r x y =>
      ∃ z, (∃ i, Visible (H r x) i ∧ 0 < K r i z) ∧
        (∃ j, Visible (H r y) j ∧ 0 < K r j z)) :=
  Phase.learnablePart_eq_components S
    (fun r x => vertexExperiment (H r x) a hβ hiid (hint r x) (h₂ r x)) K

/-- Arbitrary local dimensions and different, possibly misspecified
reference distributions. Only minimizers with equal losses need agree. -/
theorem phaseLaw (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (he : Coherent D) :
    PhaseLaw P (energies D β Xs) (profiles D β) :=
  phaseLaw_of_tight D hβ hiid hint (fun i => (D i).residual_tight hβ hiid)
    fun i j h => (D i).noise_sub_tight (D j) hiid (he i j h) β

/-- Exact criterion for concentration on a particular basin. -/
theorem concentration_iff [Fintype I] [Nonempty I] (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (he : Coherent D) (i : I) :
    TendstoInMeasure P (fun n ω => posterior (energies D β Xs (n, ω)) i)
      atTop (fun _ => 1) ↔
      ∀ j, j ≠ i → (D i).loss < (D j).loss ∨ (D i).loss = (D j).loss ∧
        ((D i).lam < (D j).lam ∨ (D i).lam = (D j).lam ∧ (D j).m < (D i).m) := by
  rw [(phaseLaw D hβ hiid hint he).concentration_iff]
  simp only [profiles, profile, Profile.basin_ahead_iff hβ]

/-- **Selection without a coherence hypothesis.** The CLT supplies
necessity of equality of the reference log likelihoods, assuming
finite variance of their contrast only for ties with this candidate. -/
theorem selection_iff [Fintype I] [Nonempty I] (i : I) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ j, Integrable (D j).reference q)
    (h₂ : ∀ j, (D i).loss = (D j).loss → MemLp ((D i).contrast (D j)) 2 q) :
    TendstoInMeasure P (fun n ω => posterior (energies D β Xs (n, ω)) i)
      atTop (fun _ => 1) ↔ ∀ j, j ≠ i → (D i).Wins (D j) :=
  concentration_iff_of_tight D i hβ hiid hint h₂ fun j => (D j).residual_tight hβ hiid

/-- **Scope of the deterministic ordering.** It describes every pair
(including tied profiles) exactly when equal-loss references agree. -/
theorem phaseLaw_iff (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i j, (D i).loss = (D j).loss → MemLp ((D i).contrast (D j)) 2 q) :
    PhaseLaw P (energies D β Xs) (profiles D β) ↔ Coherent D := by
  refine ⟨fun h i j he => ?_, phaseLaw D hβ hiid hint⟩
  by_contra hne
  have hn := (D i).conflict_of_tight (D j) (hint i) (hint j) (h₂ i j he)
    hβ hiid ((D i).residual_tight hβ hiid) ((D j).residual_tight hβ hiid) he hne
  rcases Profile.trichotomy (profiles D β i) (profiles D β j) with hs | hs | hs
  · exact hn.1 (h.separate i j hs)
  · exact hn.2 (h.coexist j i hs.symm)
  · have hn' := (D j).conflict_of_tight (D i) (hint j) (hint i) (h₂ j i he.symm)
      hβ hiid ((D j).residual_tight hβ hiid) ((D i).residual_tight hβ hiid) he.symm
      (fun h => hne h.symm)
    exact hn'.1 (h.separate j i hs)

/-- Even with different singularities, a tied expected loss and a
nonconstant reference contrast yield a fair limiting odds comparison.
All sub-square-root log margins are allowed. -/
theorem odds_half [Fintype I] [Nonempty I] (i j : I) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hi : Integrable (D i).reference q)
    (hj : Integrable (D j).reference q) (h₂ : MemLp ((D i).contrast (D j)) 2 q)
    (he : (D i).loss = (D j).loss) (hne : ¬ (D i).reference =ᵐ[q] (D j).reference)
    {r : ℕ → ℝ} (hr : Tendsto (fun n => r n / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n => P.real {ω | Real.exp (r n) <
      posterior (energies D β Xs (n, ω)) i / posterior (energies D β Xs (n, ω)) j})
        atTop (𝓝 (1 / 2)) := by
  simp only [odds, Real.exp_lt_exp]
  exact (D i).half_of_tight (D j) hi hj h₂ hβ hiid
    ((D i).residual_tight hβ hiid) ((D j).residual_tight hβ hiid) he hne hr

/-- An actual experiment for the condensation theorems, with the law
of the training data integrated into the report channel. -/
def experiment [Fintype I] [Nonempty I] (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (he : Coherent D) : Experiment Ω I where
  P := P
  energy := energies D β Xs
  measurable n i := (D i).measurable_energy hiid β n
  active := Optimal (profiles D β)
  law := (phaseLaw D hβ hiid hint he).supportLaw

/-- Posterior reports for arbitrary equal-loss references. The active
set uses the joint Gaussian law from `Basin.joint`. -/
def Joint.experiment [Fintype I] [Nonempty I] {a : I} {Ω' : Type*} [MeasurableSpace Ω']
    {Z : Ω' → I → ℝ} {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (h : Joint D a β Xs P Z Q) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) : Experiment Ω I where
  P := P
  energy := energies D β Xs
  measurable n i := (D i).measurable_energy hiid β n
  active := Active D Z Q
  law := h.supportLaw hβ hiid hint (fun i => (D i).residual_tight hβ hiid)

/-- [Wat09] supplies the fixed-temperature bounds needed for all
temperatures simultaneously on compact subintervals of `(0,∞)`. -/
theorem concaveRemainder (hiid : IsIIDSample q Xs P) :
    ConcaveRemainder P (fun β => B.residual β Xs) :=
  B.concaveRemainder_of_tight hiid fun _ hβ => B.residual_tight hβ hiid

/-- Uniform comparison to the empirical singular scores. This includes
every reweighting of the finite list of basins by positive prior masses
and every nonnegative observable of the basin, simultaneously. -/
theorem uniform_posterior [Fintype I] [Nonempty I] (hiid : IsIIDSample q Xs P)
    {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, P.real {ω | ¬ ∀ β ∈ Set.Icc a b,
      PosteriorBounds C (energies D β Xs (n, ω)) (empiricalScores D β Xs (n, ω))} ≤ ε :=
  uniform_posterior_of_tight D (fun i => (D i).concaveRemainder hiid) ha hab hε

/-- Empirical selection under arbitrary charges and data-dependent
inverse temperature. Only compact containment with high probability
is needed. The empirical comparison retains all reference noise. -/
theorem empirical_selection_iff [Fintype I] [Nonempty I] (hiid : IsIIDSample q Xs P)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {u : ℕ × Ω → ℝ}
    (hu : ∀ᶠ x in inProbability P, u x ∈ Set.Icc a b) (w : ℕ × Ω → I → ℝ) (i : I) :
    TendstoInMeasure P (fun n ω => posterior
      (energies D (u (n, ω)) Xs (n, ω) + w (n, ω)) i) atTop (fun _ => 1) ↔
      ∀ j, j ≠ i → Tendsto (fun x => (empiricalScores D (u x) Xs x + w x) j -
        (empiricalScores D (u x) Xs x + w x) i) (inProbability P) atTop :=
  empirical_selection_iff_of_tight D (fun k => (D k).concaveRemainder hiid) ha hab hu w i

/-- The temperature comparison for arbitrary empirical basins uses
the *observed* reference fit difference as the slope. -/
theorem temperatureGap [Fintype I] [Nonempty I] (hiid : IsIIDSample q Xs P)
    (i j : I) (r : ℝ) :
    TemperatureGap P (oddsGap (fun β => energies D β Xs) i j r)
      (fun x => x.1 * ((D i).fit Xs x - (D j).fit Xs x))
      (fun x => (D j).penalty x.1 - (D i).penalty x.1 + r)
      (fun β => (D i).residual β Xs) (fun β => (D j).residual β Xs) where
  left := (D i).concaveRemainder hiid
  right := (D j).concaveRemainder hiid
  decompose := by
    refine Eventually.of_forall fun x β _ => ?_
    rw [oddsGap, log_odds, energies, energies, energy_eq, energy_eq]
    ring

/-! ## Expected free energies and predictive risk -/

theorem positive_type : 0 < B.lam ∧ 1 ≤ B.m := by
  obtain ⟨l, m, hl, hm, ht, _⟩ := free_energy_formula.{_, 0} q B.p B.W B.w₀
    B.standing B.φ B.prior B.zeroSet
  obtain ⟨rfl, rfl⟩ := ht.unique B.singularityType
  exact ⟨hl, hm⟩

/-- [Wat09, Corollary 6.1(2)]. The constant in the *mean* expansion
has a limit. This uses the fourth-moment theorem, not an exchange of
expectation and weak limit. -/
theorem mean_expansion (h₄ : StandingAssumptions 4 q B.p B.W B.w₀)
    (hint : Integrable B.reference q) (hβ : 0 < β) (hiid : IsIIDSample q Xs P) :
    ∃ c : ℝ, Tendsto (fun n => (∫ ω, B.energy β Xs (n, ω) ∂P) - (B.profile β).score n)
      atTop (𝓝 c) := by
  obtain ⟨l, m, _, _, ht, h⟩ :=
    free_energy_formula_expectation q B.p B.W B.w₀ h₄ hint B.φ B.prior B.zeroSet
  obtain ⟨rfl, rfl⟩ := ht.unique B.singularityType
  obtain ⟨R, _, _, he, c, hc⟩ := h β hβ Ω Xs P hiid
  refine ⟨c, hc.congr' ?_⟩
  filter_upwards [he] with n hn
  simp only [energy, profile, Profile.basin, Profile.score, loss, hn]
  ring

/-- The expectation expansion forces eventual integrability: the
leading score has nonzero log coefficient, hence its magnitude diverges. -/
theorem eventually_integrable (h₄ : StandingAssumptions 4 q B.p B.W B.w₀)
    (hint : Integrable B.reference q) (hβ : 0 < β) (hiid : IsIIDSample q Xs P) :
    ∀ᶠ n in atTop, Integrable (fun ω => B.energy β Xs (n, ω)) P := by
  obtain ⟨c, hc⟩ := B.mean_expansion h₄ hint hβ hiid
  let z : Profile := ⟨0, 0, 0⟩
  have hz (n : ℕ) : z.score n = 0 := by simp [Profile.score, z]
  have hn : ∀ᶠ n in atTop, (∫ ω, B.energy β Xs (n, ω) ∂P) ≠ 0 := by
    rcases z.trichotomy (B.profile β) with h | h | h
    · filter_upwards [(h.gap.atTop_add hc).eventually_gt_atTop 0] with n ht
      rw [hz] at ht
      linarith
    · exact (B.positive_type.1.ne (congrArg Profile.logCoeff h)).elim
    · filter_upwards [(h.gap.atTop_add hc.neg).eventually_gt_atTop 0] with n ht
      rw [hz] at ht
      linarith
  exact hn.mono fun _ h => Integrable.of_integral_ne_zero h

variable [Fintype I] [Nonempty I]

/-- The expected log posterior odds match the deterministic score
difference through the constant term. Reference distributions may differ
even when the expected losses tie. -/
theorem mean_log_odds (h₄ : ∀ i, StandingAssumptions 4 q (D i).p (D i).W (D i).w₀)
    (hint : ∀ i, Integrable (D i).reference q) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (i j : I) :
    ∃ c : ℝ, Tendsto (fun n =>
      (∫ ω, Real.log (posterior (energies D β Xs (n, ω)) i /
        posterior (energies D β Xs (n, ω)) j) ∂P) -
      (((D j).profile β).score n - ((D i).profile β).score n)) atTop (𝓝 c) := by
  obtain ⟨a, ha⟩ := (D i).mean_expansion (h₄ i) (hint i) hβ hiid
  obtain ⟨b, hb⟩ := (D j).mean_expansion (h₄ j) (hint j) hβ hiid
  refine ⟨b - a, (hb.sub ha).congr' ?_⟩
  filter_upwards [(D i).eventually_integrable (h₄ i) (hint i) hβ hiid,
    (D j).eventually_integrable (h₄ j) (hint j) hβ hiid] with n hi hj
  simp only [log_odds, energies, integral_sub hj hi]
  ring

theorem mean_log_odds_iff (h₄ : ∀ i, StandingAssumptions 4 q (D i).p (D i).W (D i).w₀)
    (hint : ∀ i, Integrable (D i).reference q) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (i j : I) :
    Tendsto (fun n => ∫ ω, Real.log (posterior (energies D β Xs (n, ω)) i /
        posterior (energies D β Xs (n, ω)) j) ∂P) atTop atTop ↔
      ((D i).profile β).Ahead ((D j).profile β) := by
  obtain ⟨_, hc⟩ := mean_log_odds D h₄ hint hβ hiid i j
  rw [← Profile.gap_iff]
  exact ⟨fun h => (h.atTop_add hc.neg).congr fun _ => by ring,
    fun h => (h.atTop_add hc).congr fun _ => by ring⟩

/-- The two terms of the expected, reference-centered WAIC, on the
total sample scale. -/
def correctedTraining (P : Measure Ω) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) :=
  (∫ ω, (n : ℝ) * bayesTrainingError B.p B.w₀ B.W B.φ β Xs n ω ∂P) +
    β * ∫ ω, functionalVariance B.p B.w₀ B.W B.φ β Xs n ω ∂P

/-- Watanabe's equations of state identify the expected corrected
training error with the expected Bayes generalization error to first
order, for every fixed positive temperature. -/
theorem waic_calibration (h₆ : StandingAssumptions 6 q B.p B.W B.w₀)
    (hβ : 0 < β) (hiid : IsIIDSample q Xs P) :
    Tendsto (fun n : ℕ => (∫ ω, (n : ℝ) *
      bayesGeneralizationError q B.p B.w₀ B.W B.φ β Xs n ω ∂P) -
        B.correctedTraining P β Xs n) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, _, _, h, _⟩ := singular_fluctuation_of_bayes_quartet
    q B.p B.W B.w₀ h₆ B.φ B.prior B.zeroSet β hβ Xs P hiid B.lam B.m
    B.positive_type.1 B.positive_type.2 B.singularityType
  simpa only [correctedTraining, ← sub_add_eq_sub_sub] using h

/-- At ordinary Bayes temperature the coefficient is precisely the
one controlling competition on the `log n` scale. -/
theorem waic_limit (h₆ : StandingAssumptions 6 q B.p B.W B.w₀)
    (hiid : IsIIDSample q Xs P) :
    Tendsto (B.correctedTraining P 1 Xs) atTop (𝓝 B.lam) := by
  have hg := (bayes_errors_learning_coefficient q B.p B.W B.w₀ h₆ B.φ B.prior B.zeroSet
    1 one_pos Xs P hiid B.lam B.m B.positive_type.1 B.positive_type.2
    B.singularityType).2.2 rfl
  simpa only [sub_sub_cancel, sub_zero] using hg.sub (B.waic_calibration h₆ one_pos hiid)

end Phase.Basin

/-! ## Realizing the phase laws with analytic signals -/

namespace Signal

variable {I : Type*} (D : I → Model)

/-- Every signal model has moment index six, sufficient for the
equations of state even at a misspecified minimum. -/
theorem Model.waic (M : Model) (c : ℝ) :
    Tendsto ((M.basin c).correctedTraining Signal.P 1 sample) atTop (𝓝 M.lam) :=
  (M.basin c).waic_limit (M.geometry.standing c 6 (by norm_num)) iid

/-- With signal `u^(k+1)` the posterior moment of `u^(2t)` has order
`n^(-t/(k+1))`. The prior may itself vanish on the optimal locus. -/
theorem Geometry.tempered_moment_rate {u : (Fin d → ℝ) → ℝ}
    (G : Geometry u W w₀) {l : ℝ} {m : ℕ}
    (h : HasLLCExponentsOn volume W (fun v => u v ^ 2) l m) (hl : 0 < l)
    (k r t : ℕ) (c : ℝ) (hβ : 0 < β) :
    HasRateInProbability Signal.P (temperedCost (Signal.p (fun v => u v ^ (k + 1)) c)
      W (weight u r) (weight u t) β sample)
      (fun n => (n : ℝ) ^ (-(t : ℝ) / (k + 1 : ℝ))) := by
  let B := (G.model h hl k r).basin c
  let C := (G.model h hl k (t + r)).basin c
  have hf : FundamentalConditionII (weight u t * weight u r) W := by
    rw [weight_mul]
    exact C.prior
  have hz : ZeroSetConditions (excessLoss Signal.q B.p w₀) (weight u t * weight u r) W := by
    rw [weight_mul]
    exact C.zeroSet
  have ht : HasLLCExponentsOn (priorMeasure (weight u t * weight u r) Set.univ)
      W (excessLoss Signal.q B.p w₀) C.lam m := by
    rw [weight_mul]
    exact C.exponents
  have he := temperedCost_rate (g := weight u t) (φ := weight u r) (m := m)
    B.standing B.prior hf B.zeroSet hz B.exponents ht hβ iid
  have hr : B.lam - C.lam = -(t : ℝ) / (k + 1 : ℝ) := by
    change (l + r) / (k + 1 : ℝ) - (l + ((t + r : ℕ) : ℝ)) / (k + 1 : ℝ) = _
    rw [Nat.cast_add]
    ring
  simp only [hr, sub_self, Real.rpow_zero, mul_one] at he
  exact he

namespace Model

theorem expansion (hβ : 0 < β) :
    Expansion Signal.P (energies D β 0) (profiles D β) 0 := by
  intro i
  have h := ((D i).basin 0).residual_tight hβ iid
  have he : ((D i).basin 0).profile β = profiles D β i := by
    rw [Basin.profile, loss, add_zero]
    rfl
  unfold Basin.residual at h
  rw [noise, he] at h
  exact h

/-- The expansion also holds with a consistent sample-dependent
temperature, after subtracting the common extensive term. -/
theorem expansion_at {u : ℕ × (ℕ → Bool) → ℝ} (hβ : 0 < β)
    (hu : Tendsto u (inProbability Signal.P) (𝓝 β)) :
    Expansion Signal.P (fun x => energies D (u x) 0 x) (profiles D 0)
      (fun x => x.1 * u x * Real.log 2) := by
  intro i
  have ht := (((D i).basin 0).concaveRemainder iid).eval_tight hβ hu
  refine ht.congr (Eventually.of_forall fun x => ?_)
  simp only [Basin.residual, noise, Basin.profile, Profile.basin, Profile.score,
    profiles, energies, loss, Pi.zero_apply, add_zero, sub_zero]
  change _ - (u x * Real.log 2 * x.1 + (D i).lam * Real.log x.1 -
    (((D i).m : ℝ) - 1) * Real.log (Real.log x.1)) =
      ((D i).basin 0).energy (u x) sample x - _ - _
  ring

/-- An experiment with a sample-size dependent loss penalty. Only
the *offset* changes, so the local expansion needed here is for the
single fixed zero-offset model. -/
def experiment [Fintype I] [Nonempty I] (hβ : 0 < β) (v : I → Profile)
    (hv : ∀ᶠ n in atTop, ∀ i, 0 ≤ schedule v n i) : Experiment (ℕ → Bool) I where
  P := Signal.P
  energy x := energies D β (schedule v x.1) x
  measurable := measurable D β (schedule v)
  active := Optimal (fun i => (profiles D β i).shift β (v i))
  law := ((offsetLaw D β).expansion (expansion D hβ) v hv).phaseLaw.supportLaw

theorem profiles_ahead {i : I} (hβ : 0 < β)
    (hi : ∀ k, k ≠ i → (D i).lam < (D k).lam ∨ (D i).lam = (D k).lam ∧ (D k).m < (D i).m)
    (k : I) (hk : k ≠ i) : (profiles D β i).Ahead (profiles D β k) := by
  rw [profiles, profiles, Profile.basin_ahead_iff hβ]
  exact .inr ⟨rfl, hi k hk⟩

/-- The fixed-gap reader for `LossFamily.sample_size_jump` and
`LossFamily.partition_window`. All local hypotheses follow from the
signal geometries. Profiles are evaluated at zero offset. -/
def lossFamily [Countable I] (hβ : 0 < β) (i : I)
    (hi : ∀ k, k ≠ i → (D i).lam < (D k).lam ∨ (D i).lam = (D k).lam ∧ (D k).m < (D i).m) :
    LossFamily (ℕ → Bool) I where
  P := Signal.P
  β := β
  positive := hβ
  energy := energies D β
  measurable δ := measurable D β (fun _ => δ)
  offsets := offsetLaw D β
  profile := profiles D β
  common := 0
  expansion := expansion D hβ
  base := i
  level _ := rfl
  first := profiles_ahead D hβ hi

/-- The two opposite decisions in the same fixed model, with all
misspecification paid by the competitors of `j`. -/
theorem sample_size_switch [Fintype I] [Nonempty I] [DecidableEq I]
    {i j : I} {ρ η ε : ℝ} (hβ : 0 < β)
    (hi : ∀ k, k ≠ i → (D i).lam < (D k).lam ∨ (D i).lam = (D k).lam ∧ (D k).m < (D i).m)
    (hij : i ≠ j) (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 < window (profiles D β) β ρ i j n ∧
      ∀ c ∈ Set.Ioc 0 (window (profiles D β) β ρ i j n), ∀ᶠ m in atTop, n < m ∧
        Signal.P.real {ω | ¬ (1 - η < posterior (energies D β (charge j c) (n, ω)) i ∧
          1 - η < posterior (energies D β (charge j c) (m, ω)) j)} ≤ ε := by
  exact OffsetLaw.sample_size_switch (i := i) (j := j) (ρ := ρ) (η := η)
    (s := profiles D β) (F := energies D β) (offsetLaw D β) (expansion D hβ)
    hβ rfl (profiles_ahead D hβ hi) hij hρ hρ' hη hε

/-- Joint high-confidence decisions at explicit horizons. A common
offset `t > 0` makes every model misspecified. It can be chosen after
seeing the data, without any uniform-in-model invocation of SLT. -/
theorem sample_size_bracket [Fintype I] [Nonempty I] [DecidableEq I]
    {i j : I} {η ε : ℝ} (hβ : 0 < β)
    (hi : ∀ k, k ≠ i → (D i).lam < (D k).lam ∨ (D i).lam = (D k).lam ∧ (D k).m < (D i).m)
    (hij : i ≠ j) (hη : 0 < η) (hε : 0 < ε) :
    let a := (D j).lam - (D i).lam
    let b := ((D i).m : ℝ) - (D j).m
    ∃ C > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      let n := SampleSize.index a b (-C) (β * c)⁻¹
      let m := SampleSize.index a b C (β * c)⁻¹
      0 < n ∧ n < m ∧ Signal.P.real {ω | ¬ (∀ t ≥ 0,
        1 - η < posterior (energies D β (fun k => charge j c k + t) (n, ω)) i ∧
        1 - η < posterior (energies D β (fun k => charge j c k + t) (m, ω)) j)} ≤ ε := by
  have h := (offsetLaw D β).sample_size_bracket (expansion D hβ) hβ
    (i := i) (j := j) rfl (profiles_ahead D hβ hi) hij hη hε
  simp only [profiles, Profile.basin, sub_sub_sub_cancel_right] at h
  obtain ⟨C, hC, hw⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hw] with c hc
  obtain ⟨hn, hm, hp⟩ := hc
  refine ⟨hn, hm, le_trans ?_ hp⟩
  apply ENNReal.toReal_mono (measure_ne_top Signal.P _)
  apply measure_mono_ae
  filter_upwards [posterior_translation D hn,
    posterior_translation D (hn.trans hm)] with ω h₁ h₂
  intro hbad hok
  apply hbad
  intro t _
  rw [h₁, h₂]
  exact hok

/-- Whole free-energy curves with offsets chosen separately at each
horizon. Nonnegative offsets give normalized probability models. -/
def curve (δ : ℕ → I → ℝ) (β : ℝ) (x : ℕ × (ℕ → Bool)) :=
  energies D β (δ x.1) x

/-- Complexity advantage of `i` over `j` in log units, at target log
odds `r` for `j` over `i`. -/
def barrier (i j : I) (r : ℝ) (n : ℕ) :=
  ((D j).basin 0).penalty n - ((D i).basin 0).penalty n + r

theorem temperatureGap [Fintype I] [Nonempty I] (δ : ℕ → I → ℝ) (i j : I) (r : ℝ) :
    TemperatureGap Signal.P (oddsGap (curve D δ) i j r)
      (fun x => x.1 * (δ x.1 i - δ x.1 j)) (fun x => barrier D i j r x.1)
      (fun β => ((D i).basin 0).residual β sample)
      (fun β => ((D j).basin 0).residual β sample) where
  left := ((D i).basin 0).concaveRemainder iid
  right := ((D j).basin 0).concaveRemainder iid
  decompose := by
    refine eventually_of_ae ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [(D i).shift n hn, (D j).shift n hn] with ω hi hj β _
    have hf (k : I) : ((D k).basin 0).fit sample (n, ω) = Real.log 2 + 0 :=
      sample_loss (D k).geometry.zero 0 hn ω
    simp only [oddsGap, log_odds, curve, energies, barrier]
    rw [hi β (δ n i), hj β (δ n j), Basin.energy_eq, Basin.energy_eq, hf, hf]
    ring

end Model

/-! ## One family, two views of the transition

The same empirical posterior has a finite-sample random crossover
temperature and an asymptotic threshold for shared learning. The
latter includes a decision at the limiting threshold itself.
-/

/-- A strict initial winner and a positive loss-gap scale for each
possible target. The charge is `scale z * log n / n` off target `z`. -/
structure Family (I : Type*) where
  models : I → Model
  base : I
  scale : I → ℝ
  positive : ∀ z, 0 < scale z
  first : ∀ k, k ≠ base → (models base).lam < (models k).lam ∨
    (models base).lam = (models k).lam ∧ (models k).m < (models base).m

namespace Family

variable (F : Family I)

/-- Predicted critical inverse temperature. -/
def threshold (z : I) := ((F.models z).lam - (F.models F.base).lam) / F.scale z

def competition (hβ : 0 < β) : Competition I where
  base := F.base
  score := Model.profiles F.models β
  cost z := ⟨0, F.scale z, 0⟩
  first k hk := by
    rw [Model.profiles, Model.profiles, Profile.basin_ahead_iff hβ]
    exact .inr ⟨rfl, F.first k hk⟩
  nonneg z := by
    filter_upwards [Profile.log_top.eventually_ge_atTop 0] with n hn
    simpa only [Profile.score, zero_mul, zero_add, sub_zero] using
      mul_nonneg (F.positive z).le hn

theorem switches_iff (hβ : 0 < β) (z : I) :
    (F.competition hβ).switches β z ↔
      F.threshold z < β ∨ F.threshold z = β ∧ (F.models F.base).m < (F.models z).m := by
  simp only [Competition.switches, competition, Model.profiles, Profile.basin, Profile.shift,
    Profile.Ahead, mul_zero, add_zero, lt_self_iff_false, true_and, false_or,
    sub_lt_sub_iff_right, Nat.cast_lt, threshold, div_lt_iff₀ (F.positive z),
    div_eq_iff (F.positive z).ne']
  exact or_congr (by constructor <;> intro <;> linarith)
    (and_congr_left fun _ => by constructor <;> intro <;> linarith)

variable [DecidableEq I]

/-- The offsets of this same experiment for *all* temperatures. -/
def charges (z : I) (n : ℕ) := charge z (F.scale z * Real.log n / n)

theorem charges_nonneg (z : I) (n : ℕ) (k : I) : 0 ≤ F.charges z n k := by
  refine charge_nonneg z ?_ k
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  exact div_nonneg (mul_nonneg (F.positive z).le (Real.log_nonneg (by exact_mod_cast hn)))
    (Nat.cast_nonneg _)

theorem schedule_eq (hβ : 0 < β) (z : I) :
    schedule ((F.competition hβ).offset z) = F.charges z := by
  funext n k
  by_cases he : k = z <;>
    simp [schedule, Competition.offset, he, competition, Profile.score, charges, charge]

/-- The experiment for the condensation pillar. -/
def experiment [Fintype I] [Nonempty I] (hβ : 0 < β) (z : I) : Experiment (ℕ → Bool) I :=
  Model.experiment F.models hβ ((F.competition hβ).offset z)
    ((F.competition hβ).schedule_nonneg z)

theorem experiment_energy [Fintype I] [Nonempty I] (hβ : 0 < β) (z : I) :
    (F.experiment hβ z).energy = Model.curve F.models (F.charges z) β := by
  exact congrArg (fun δ => Model.curve F.models δ β) (F.schedule_eq hβ z)

variable [Fintype I] [Nonempty I]

theorem experiment_law (hβ : 0 < β) (z : I) :
    PhaseLaw Signal.P (F.experiment hβ z).energy ((F.competition hβ).adjusted β z) :=
  ((Model.offsetLaw F.models β).expansion (Model.expansion F.models hβ)
    ((F.competition hβ).offset z) ((F.competition hβ).schedule_nonneg z)).phaseLaw

/-- Exact uniform decomposition for the log odds of `z` over the
baseline, at a general target log odds `r`. -/
theorem temperatureGap {z : I} (hz : z ≠ F.base) (r : ℝ) :
    TemperatureGap Signal.P (oddsGap (Model.curve F.models (F.charges z)) F.base z r)
      (fun x => F.scale z * Real.log x.1) (fun x => Model.barrier F.models F.base z r x.1)
      (fun β => ((F.models F.base).basin 0).residual β sample)
      (fun β => ((F.models z).basin 0).residual β sample) := by
  have h := Model.temperatureGap F.models (F.charges z) F.base z r
  have he (n : ℕ) : n * (F.charges z n F.base - F.charges z n z) = F.scale z * Real.log n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    simp only [charges, charge, ite_eq_right (Ne.symm hz), ite_true, sub_zero]
    exact mul_div_cancel₀ _ (by positivity)
  simp only [he] at h
  exact h

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem advantage (z : I) :
    Tendsto (fun x => F.scale z * Real.log x.1) (inProbability Signal.P) atTop :=
  (Profile.log_top.const_mul_atTop (F.positive z)).comp horizon

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem barrier_eq (z : I) (r : ℝ) (n : ℕ) :
    Model.barrier F.models F.base z r n =
      ((F.models z).lam - (F.models F.base).lam) * Real.log n +
        (((F.models F.base).m : ℝ) - (F.models z).m) * Real.log (Real.log n) + r := by
  simp only [Model.barrier, Basin.penalty, Model.basin]
  ring

omit [Fintype I] [Nonempty I] [DecidableEq I] in
theorem barrier_ratio (z : I) (r : ℝ) :
    Tendsto (fun x => Model.barrier F.models F.base z r x.1 / (F.scale z * Real.log x.1))
      (inProbability Signal.P) (𝓝 (F.threshold z)) := by
  have hl := Profile.log_top
  have hr : Tendsto (fun n : ℕ => r / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hu := (((tendsto_const_nhds (x := (F.models z).lam - (F.models F.base).lam)).add
    (Profile.logLog_div_log.const_mul
      (((F.models F.base).m : ℝ) - (F.models z).m))).add hr).div_const (F.scale z)
  rw [mul_zero, add_zero, add_zero] at hu
  have h : Tendsto (fun n => Model.barrier F.models F.base z r n / (F.scale z * Real.log n))
      atTop (𝓝 (F.threshold z)) := by
    refine hu.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with n hn
    rw [F.barrier_eq]
    have ha := F.positive z
    field_simp
  exact h.comp horizon

/-- With probability tending to one the posterior odds attain the
chosen target exactly once anywhere in the specified interval. -/
theorem crossing {z : I} (hz : z ≠ F.base) (r : ℝ) {a b : ℝ} (ha : 0 < a)
    (hc : F.threshold z ∈ Set.Ioo a b) :
    ∀ᶠ x in inProbability Signal.P, ∃ t, Crossing a b
      (fun β => oddsGap (Model.curve F.models (F.charges z)) F.base z r β x) t :=
  (F.temperatureGap hz r).crossing (F.advantage z) (F.barrier_ratio z r) ha hc

omit [Fintype I] [Nonempty I] in
/-- The other basins become negligible even at a data-dependent
inverse temperature. Their charges cancel against the baseline. -/
theorem other_gap {z : I} (hz : z ≠ F.base) {u : ℕ × (ℕ → Bool) → ℝ} (hβ : 0 < β)
    (hu : Tendsto u (inProbability Signal.P) (𝓝 β)) (k : I) (hk : k ≠ F.base) (hk' : k ≠ z) :
    Tendsto (fun x => Model.curve F.models (F.charges z) (u x) x k -
      Model.curve F.models (F.charges z) (u x) x F.base) (inProbability Signal.P) atTop := by
  have he : (Model.profiles F.models 0 F.base).Ahead (Model.profiles F.models 0 k) := by
    simpa only [Model.profiles, Profile.Ahead, Profile.basin, lt_self_iff_false, true_and,
      false_or, sub_lt_sub_iff_right, Nat.cast_lt] using F.first k hk
  have hg := (Model.expansion_at F.models hβ hu).phaseLaw.separate F.base k he
  refine hg.congr' (eventually_of_ae ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  filter_upwards [(F.models k).shift n hn, (F.models F.base).shift n hn] with ω h₁ h₂
  simp only [Model.curve, Model.energies, charges, charge, ite_eq_right hk',
    ite_eq_right (Ne.symm hz), Pi.zero_apply]
  rw [h₁ _ (F.scale z * Real.log n / n), h₂ _ (F.scale z * Real.log n / n),
    add_sub_add_right_eq_sub]

/-- **Full posterior at the random crossing.** Any finite number
of other singular basins is allowed. The transition has logistic shape
with width `1 / (scale z * log n)` in inverse temperature units. -/
theorem logistic {z : I} (hz : z ≠ F.base) {a b : ℝ} (ha : 0 < a)
    (hc : F.threshold z ∈ Set.Ioo a b) (y : ℝ) :
    let G := Model.curve F.models (F.charges z)
    let t := TemperatureGap.root a b (oddsGap G F.base z 0)
    Tendsto (fun x => posterior (G (t x + y / (F.scale z * Real.log x.1)) x) z)
      (inProbability Signal.P) (𝓝 (1 + Real.exp (-y))⁻¹) := by
  have h := F.temperatureGap hz 0
  have hd := F.advantage z
  have ht := F.barrier_ratio z 0
  have hu := (h.root_tendsto hd ht ha hc).add (tendsto_const_nhds.div_atTop hd (a := y))
  rw [add_zero] at hu
  refine posterior_logistic (Ne.symm hz) ?_ (F.other_gap hz (ha.trans hc.1) hu)
  simpa only [oddsGap, log_odds, sub_zero] using h.local_limit hd ht ha hc y

/-- First random correction to the root: the multiplicity
contribution is explicit and, on the remaining `1 / log n` scale, only
the residuals at the *fixed* critical temperature are needed. -/
theorem root_correction {z : I} (hz : z ≠ F.base) (r : ℝ)
    {a b : ℝ} (ha : 0 < a) (hc : F.threshold z ∈ Set.Ioo a b) :
    let c := F.threshold z
    let t := TemperatureGap.root a b (oddsGap (Model.curve F.models (F.charges z)) F.base z r)
    Tendsto (fun x => F.scale z * Real.log x.1 * (t x - c) +
      (((F.models z).m : ℝ) - (F.models F.base).m) * Real.log (Real.log x.1) - r +
      (((F.models F.base).basin 0).residual c sample x -
        ((F.models z).basin 0).residual c sample x)) (inProbability Signal.P) (𝓝 0) := by
  refine ((F.temperatureGap hz r).root_expansion (F.advantage z)
    (F.barrier_ratio z r) ha hc).congr fun x => ?_
  rw [F.barrier_eq]
  have ht : F.scale z * F.threshold z = (F.models z).lam - (F.models F.base).lam :=
    mul_div_cancel₀ _ (F.positive z).ne'
  linear_combination Real.log x.1 * ht

section Readers

open Rati.Condensation Rati.Condensation.CommonRecovery

variable {J R Θ A : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  (S : Finset R) (D : R → Family J) (z : R → Θ → J)

/-- At any fixed positive β the partition of all states induced by
posterior basin draws is exactly the common part of the thresholded
observations. The baseline and the signal family can vary by reader. -/
theorem learnablePart_eq (hβ : 0 < β) :
    learnablePart S (Competition.reports (fun r x => (D r).experiment hβ (z r x))) =
      part (fun r x => ((D r).competition hβ).observation β (z r x)) S :=
  Competition.learnablePart_eq S _ (fun r => (D r).competition hβ) z hβ
    (fun _ _ _ => rfl)

/-- A common label is visible exactly past all the reader thresholds,
with the higher multiplicity deciding equality. -/
def visible (D : R → Family J) (S : Finset R) (β : ℝ) (k : J) : Prop :=
  ∀ r ∈ S, (D r).threshold k < β ∨ (D r).threshold k = β ∧
    ((D r).models (D r).base).m < ((D r).models k).m

open scoped Classical in
/-- When all readers have a common attained baseline, the entire
learnable part is the partition obtained by pooling the labels that
fail even one reader's test with the baseline. -/
theorem common_part (hβ : 0 < β) (f : Θ → J) (hS : S.Nonempty) {b : J}
    (hb : ∀ r ∈ S, (D r).base = b) (hf : ∃ w, f w = b) :
    let o := fun x => if visible D S β (f x) then f x else b
    learnablePart S (Competition.reports (fun r x => (D r).experiment hβ (f x))) =
      fun x => {y | o x = o y} := by
  have he := Competition.common_part S (fun r x => (D r).experiment hβ (f x))
    (fun r => (D r).competition hβ) hβ f hS hb hf (fun _ _ _ => rfl)
  have ho (k : J) : Competition.commonObservation S (fun r => (D r).competition hβ) β b k =
      if visible D S β k then k else b := by
    have hu : (∀ r ∈ S, ((D r).competition hβ).switches β k) ↔ visible D S β k :=
      forall_congr' fun r => forall_congr' fun _ => (D r).switches_iff hβ k
    unfold Competition.commonObservation
    by_cases hv : visible D S β k
    · rw [ite_eq_left (hu.mpr hv), ite_eq_left hv]
    · rw [ite_eq_right (mt hu.mp hv), ite_eq_right hv]
  simp only [ho] at he
  exact he

variable [Fintype Θ] [Nonempty Θ]

/-- Heating or cooling a posterior need not order the finite-sample
experiments by Blackwell dominance. In this family increasing inverse
temperature does preserve every asymptotically recoverable label. -/
theorem learns_mono [Fintype A] [Nonempty A] [DecidableEq A] {γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hle : β ≤ γ) (f : Θ → A)
    (hf : Learns S (Competition.reports (fun r x => (D r).experiment hβ (z r x))) f) :
    Learns S (Competition.reports (fun r x => (D r).experiment hγ (z r x))) f := by
  refine Competition.learns_mono S _ (fun r => (D r).competition hβ) z _
    (fun r => (D r).competition hγ) hβ hγ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) ?_ hf
  intro r _ i _ hi
  rw [(D r).switches_iff] at hi ⊢
  rcases hle.eq_or_lt with rfl | h
  · exact hi
  exact .inl ((hi.elim le_of_lt fun e => e.1.le).trans_lt h)

/-- **Sharp emergence of a common observable.** All readers recover
the same finite label iff every required temperature threshold is
passed. At equality a higher target multiplicity suffices. For equal
multiplicity both reports survive and the label is still hidden. -/
theorem learns_iff (hβ : 0 < β) (f : Θ → J) (hb : ∀ r ∈ S, ∃ x, f x = (D r).base) :
    Learns S (Competition.reports (fun r x => (D r).experiment hβ (f x))) f ↔
      ∀ r ∈ S, ∀ x, f x ≠ (D r).base →
        (D r).threshold (f x) < β ∨ (D r).threshold (f x) = β ∧
          ((D r).models (D r).base).m < ((D r).models (f x)).m := by
  rw [Competition.learns_target_iff S _ (fun r => (D r).competition hβ) hβ f
    (fun _ _ _ => rfl) hb]
  simp_rw [switches_iff]
  rfl

end Readers

end Family

end Signal

end

end Rati.SLT
