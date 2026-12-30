/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic
import RatiSLT.Phase.Risk

/-!
# When does posterior risk have a deterministic rate?

This optional module uses the full Watanabe theorem. The prior and its
cost tilt may have different leading basins. On the observed support
they share the same family of optimal reference log likelihoods. We
identify the risk exponent at each visible reference and decide both
consistency and the existence of a single deterministic two-sided rate.
Only contrasts against one reference require second moments.

The results allow arbitrary fixed positive prior masses. A localization
lemma also applies them to overlapping regions of one parameter space.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Real Set Topology SingularLearningTheory

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [Fintype I] [Nonempty I]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {β : ℝ} {v : I → ℝ}

/-- Power of the sample size times power of its logarithm. The
exponents here are signed, so a negative power describes decay. -/
def powerLog (a b : ℝ) (n : ℕ) := (n : ℝ) ^ a * log n ^ b

theorem powerLog_eq (a b : ℝ) :
    ∀ᶠ n in atTop, powerLog a b n = exp ((Profile.mk 0 a (-b)).score n) := by
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  rw [powerLog, Real.rpow_def_of_pos (one_pos.trans hn'), Real.rpow_def_of_pos (log_pos hn'),
    ← exp_add, Profile.score]
  ring_nf

theorem powerLog_zero_iff (a b : ℝ) :
    Tendsto (powerLog a b) atTop (𝓝 0) ↔ a < 0 ∨ a = 0 ∧ b < 0 := by
  let d := Profile.mk 0 a (-b)
  let o := Profile.mk 0 0 0
  have hs : (fun n => o.score n - d.score n) = fun n => -d.score n := by
    funext n
    simp [o, Profile.score]
  have hd : d.Ahead o ↔ a < 0 ∨ a = 0 ∧ b < 0 := by simp [d, o, Profile.Ahead]
  rw [tendsto_congr' (powerLog_eq a b), ← hd, ← Profile.gap_iff, hs]
  constructor
  · intro ht
    have hu := tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun _ => exp_pos _⟩)
    simpa only [Function.comp_def, log_exp] using tendsto_neg_atBot_atTop.comp hu
  · intro ht
    simpa only [Function.comp_def, neg_neg] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)

omit [IsProbabilityMeasure P] in
theorem rate_powerLog_iff {Y : ℕ → Ω → ℝ} {a b : ℝ} :
    HasRateInProbability P Y (powerLog a b) ↔
      HasRateInProbability P Y (fun n => exp ((Profile.mk 0 a (-b)).score n)) := by
  constructor <;> intro h
  · exact h.of_comparable one_pos one_pos ((powerLog_eq a b).mono fun n hn => by simp [hn])
  · exact h.of_comparable one_pos one_pos ((powerLog_eq a b).mono fun n hn => by simp [hn])

namespace Basin

variable (D : I → Basin q)

/-- Comparing two families with pairwise matching references. The
index pairing need not respect the sets of leading singularities. -/
theorem paired (H : I → Basin q) (a : I) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (he : ∀ i, (D i).reference =ᵐ[q] (H i).reference) :
    Paired P (energies D β Xs) (energies H β Xs) (Visible D) (Visible H)
      (fun i j => (D i).reference =ᵐ[q] (H j).reference) (profiles D β) (profiles H β) :=
  paired_of_tight D H a hβ hiid hint h₂
    (fun i => (D i).residual_tight hβ hiid) (fun i => (H i).residual_tight hβ hiid)
    (visible_support D a hβ hiid hint h₂) (visible_support H a hβ hiid
      (fun i => (hint i).congr (he i)) (fun i => (h₂ i).ae_eq ((he i).sub (he a))))
    (fun i _ => ⟨i, he i⟩) (fun j _ => ⟨j, (he j).symm⟩)

/-- Evidence pooled over a finite mixture, allowing varying dimensions. -/
def pooledEvidence (v : I → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  ∑ i, v i * evidence (D i).p (D i).W (D i).φ β Xs n ω

/-- The correction for local prior masses is additive in free energy. -/
def priorCorrection (v : I → ℝ) (i : I) := -log (v i)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] [Nonempty I] in
theorem ae_pooledEvidence (hv : ∀ i, 0 < v i) (hiid : IsIIDSample q Xs P)
    (β : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, pooledEvidence D v β Xs n ω =
      ∑ i, exp (-(energies D β Xs (n, ω) + priorCorrection v) i) := by
  have hp := ae_all_iff.mpr fun i => ae_positive_evidence (β := β)
    (D i).standing (D i).prior (D i).zeroSet hiid n
  filter_upwards [hp] with ω hω
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, priorCorrection, energies, energy, freeEnergy, ← neg_add, neg_neg,
    exp_add, exp_log (hω i), exp_log (hv i), mul_comm]

variable (T : ∀ i, (D i).Tilt)

/-- Multiplying each prior by its local cost defines a new competition. -/
def tilted (i : I) := (T i).basin

/-- Actual Bayesian posterior risk. The numerator and denominator are
computed on *one* sample, even with misspecified components. -/
def pooledCost (v : I → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  pooledEvidence (tilted D T) v β Xs n ω / pooledEvidence D v β Xs n ω

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem ae_pooledCost (hv : ∀ i, 0 < v i) (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, pooledCost D T v β Xs n ω =
      evidenceRatio (energies D β Xs (n, ω) + priorCorrection v)
        (energies (tilted D T) β Xs (n, ω) + priorCorrection v) := by
  filter_upwards [ae_pooledEvidence D hv hiid β n, ae_pooledEvidence (tilted D T) hv hiid β n]
    with ω hω hω'
  rw [pooledCost, hω, hω', evidenceRatio_eq]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
/-- Equivalently, first draw the component from its actual posterior
and then pay the posterior mean cost conditional on that component. -/
theorem pooledCost_expect (hv : ∀ i, 0 < v i) (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, pooledCost D T v β Xs n ω =
      (posterior (energies D β Xs (n, ω) + priorCorrection v)).expect
        (fun i => temperedCost (D i).p (D i).W (D i).φ (T i).cost β Xs n ω) := by
  have hp (H : I → Basin q) := ae_all_iff.mpr fun i => ae_positive_evidence (β := β)
    (H i).standing (H i).prior (H i).zeroSet hiid n
  filter_upwards [ae_pooledCost D T hv hiid β n, hp D, hp (tilted D T)] with ω hω h h'
  rw [hω, evidenceRatio_expect]
  congr 1
  funext i
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub, energies, energies,
    energy, energy, freeEnergy, freeEnergy, neg_sub_neg, exp_sub, exp_log (h' i), exp_log (h i)]
  rfl

omit [IsProbabilityMeasure q] in
theorem pooledCost_rate_congr (hv : ∀ i, 0 < v i) (hiid : IsIIDSample q Xs P) (β : ℝ)
    (r : ℕ → ℝ) :
    HasRateInProbability P (pooledCost D T v β Xs) r ↔
      HasRateInProbability P (fun n ω => evidenceRatio (energies D β Xs (n, ω))
        (energies (tilted D T) β Xs (n, ω))) r :=
  (rate_congr (eventually_of_ae (Eventually.of_forall fun n =>
    ae_pooledCost D T hv hiid β n))).trans (rate_shift_iff (priorCorrection v) r)

/-- One pair of visible components in the same reference class.
The first is visible under the original prior, the second under its tilt. -/
def Matched (i j : I) : Prop :=
  Visible D i ∧ Visible (tilted D T) j ∧ (D i).reference =ᵐ[q] (D j).reference

omit [IsProbabilityMeasure q] [Nonempty I] in
theorem Matched.difference {i j : I} (h : Matched D T i j) (β : ℝ) :
    (profiles D β i).difference (profiles (tilted D T) β j) =
      ⟨0, (D i).lam - (T j).lam, (D i).m - ((T j).m : ℝ)⟩ := by
  change (Profile.basin β (D i).loss (D i).lam (D i).m).difference
    (Profile.basin β (D j).loss (T j).lam (T j).m) = _
  rw [(D i).loss_eq_of_reference (D j) h.2.2]
  simp [Profile.basin, Profile.difference]

variable (a : I) (hβ : 0 < β) (hv : ∀ i, 0 < v i) (hiid : IsIIDSample q Xs P)
  (hint : ∀ i, Integrable (D i).reference q) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)

include a hβ hv hiid hint h₂

/-- A *prescribed* power-log rate holds precisely if all matched pairs
predict these exponents. The losses cancel inside each reference class. -/
theorem pooledCost_rate_iff (u w : ℝ) :
    HasRateInProbability P (pooledCost D T v β Xs) (powerLog u w) ↔
    ∀ i j, Matched D T i j →
      (D i).lam - (T j).lam = u ∧ ((T j).m : ℝ) - (D i).m = w := by
  rw [pooledCost_rate_congr D T hv hiid, rate_powerLog_iff,
    (paired D (tilted D T) a hβ hiid hint h₂ (fun _ => EventuallyEq.rfl)).profile_rate_iff]
  constructor
  · intro h i j hm
    have he := h i j hm.1 hm.2.1 hm.2.2
    rw [Matched.difference D T hm] at he
    exact ⟨congrArg Profile.logCoeff he, by
      have hu := congrArg Profile.logLogCoeff he
      dsimp only at hu
      linarith⟩
  · intro h i j hi hj hr
    have hm : Matched D T i j := ⟨hi, hj, hr⟩
    rw [Matched.difference D T hm]
    exact Profile.ext rfl (h i j hm).1 (by dsimp; linarith [(h i j hm).2])

/-- A common polynomial and logarithmic rate is *necessary* if there
is any deterministic rate at all. -/
theorem exists_pooledCost_rate_iff :
    (∃ r, HasRateInProbability P (pooledCost D T v β Xs) r) ↔
      ∃ u w, ∀ i j, Matched D T i j →
        (D i).lam - (T j).lam = u ∧ ((T j).m : ℝ) - (D i).m = w := by
  constructor
  · simp_rw [pooledCost_rate_congr D T hv hiid]
    rintro h
    obtain ⟨d, hd⟩ := (paired D (tilted D T) a hβ hiid hint h₂
      (fun _ => EventuallyEq.rfl)).exists_rate_iff.mp h
    refine ⟨d.logCoeff, -d.logLogCoeff, fun i j hm => ?_⟩
    have he := hd i j hm.1 hm.2.1 hm.2.2
    rw [Matched.difference D T hm] at he
    rw [← he]
    exact ⟨rfl, neg_sub _ _ |>.symm⟩
  rintro ⟨u, w, h⟩
  exact ⟨_, (pooledCost_rate_iff D T a hβ hv hiid hint h₂ u w).mpr h⟩

/-- A weaker requirement, possibly with incompatible rates on
different samples. Every visible reference must improve strictly. -/
theorem pooledCost_zero_iff :
    TendstoInMeasure P (pooledCost D T v β Xs) atTop (fun _ => 0) ↔
      ∀ i j, Matched D T i j →
        (D i).lam < (T j).lam ∨ (D i).lam = (T j).lam ∧ (T j).m < (D i).m := by
  let A := energies D β Xs
  let H := energies (tilted D T) β Xs
  have he : (fun x : ℕ × Ω => pooledCost D T v β Xs x.1 x.2) =ᶠ[inProbability P]
      fun x => evidenceRatio (A x + priorCorrection v) (H x + priorCorrection v) :=
    eventually_of_ae (Eventually.of_forall fun n => ae_pooledCost D T hv hiid β n)
  have ha (i j) (hr : (D i).reference =ᵐ[q] (D j).reference) :
      (profiles D β i).Ahead (profiles (tilted D T) β j) ↔
        (D i).lam < (T j).lam ∨ (D i).lam = (T j).lam ∧ (T j).m < (D i).m := by
    change (Profile.basin β (D i).loss (D i).lam (D i).m).Ahead
      (Profile.basin β (D j).loss (T j).lam (T j).m) ↔ _
    rw [Profile.basin_ahead_iff hβ, (D i).loss_eq_of_reference (D j) hr]
    simp
  rw [← tendsto_inProbability_iff (f := fun x => pooledCost D T v β Xs x.1 x.2),
    tendsto_congr' he, vanish_shift_iff, tendsto_inProbability_iff,
    (paired D (tilted D T) a hβ hiid hint h₂ (fun _ => EventuallyEq.rfl)).vanishes_iff]
  exact ⟨fun h i j hm => (ha i j hm.2.2).mp (h i j hm.1 hm.2.1 hm.2.2),
    fun h i j hi hj hr => (ha i j hr).mpr (h i j ⟨hi, hj, hr⟩)⟩

end Basin

namespace Localization

open Basin

variable {d : ℕ} {p : (Fin d → ℝ) → X → ℝ}
  {W : Set (Fin d → ℝ)} {φ g : (Fin d → ℝ) → ℝ}
  {U : I → Set (Fin d → ℝ)} {ψ : I → (Fin d → ℝ) → ℝ} {w₀ : I → Fin d → ℝ}
  {l : I → ℝ} {m : I → ℕ}
  (hA : ∀ i, StandingAssumptions 2 q p (U i) (w₀ i))
  (hφ : ∀ i, FundamentalConditionII (ψ i) (U i))
  (hZ : ∀ i, ZeroSetConditions (excessLoss q p (w₀ i)) (ψ i) (U i))
  (ht : ∀ i, HasLLCExponentsOn (priorMeasure (ψ i) univ) (U i)
    (excessLoss q p (w₀ i)) (l i) (m i))

/-- Assemble a family of local SLT problems on overlapping sets.
A single global minimizer need not satisfy the SLT hypotheses on the union. -/
def basins (i : I) : Basin q :=
  ⟨d, p, U i, ψ i, w₀ i, l i, m i, hA i, hφ i, hZ i, ht i⟩

variable (h : Localization W φ U ψ v) (T : ∀ i, (basins hA hφ hZ ht i).Tilt)
  (hg : ∀ i, (T i).cost = g)

include h hg

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] [Nonempty I] in
theorem temperedCost_eq (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, temperedCost p W φ g β Xs n ω =
      pooledCost (basins hA hφ hZ ht) T v β Xs n ω := by
  let D := basins hA hφ hZ ht
  have hr := ae_all_iff.mpr fun i => ae_regular (hA i) (hφ i) (hZ i) hiid n
  have hφ' (i) : FundamentalConditionII (g * ψ i) (U i) := by
    rw [← hg i]
    exact (T i).prior
  have hz' (i) : ZeroSetConditions (excessLoss q p (w₀ i)) (g * ψ i) (U i) := by
    rw [← hg i]
    exact (T i).zeroSet
  have hr' := ae_all_iff.mpr fun i => ae_regular (hA i) (hφ' i) (hz' i) hiid n
  filter_upwards [hr, hr'] with ω hω hω'
  rw [temperedCost, h.evidence_sum (fun i => (hω i β).1),
    (h.tilt g).evidence_sum (fun i => (hω' i β).1)]
  unfold pooledCost pooledEvidence
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hg i]
  rfl

/-- A global posterior decision rate from purely local SLT hypotheses,
including non-unique, misspecified optima. -/
theorem temperedCost_rate_iff (a : I) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (basins hA hφ hZ ht i).reference q)
    (h₂ : ∀ i, MemLp ((basins hA hφ hZ ht i).contrast (basins hA hφ hZ ht a)) 2 q)
    (u w : ℝ) :
    HasRateInProbability P (temperedCost p W φ g β Xs) (powerLog u w) ↔
      ∀ i j, Matched (basins hA hφ hZ ht) T i j →
        l i - (T j).lam = u ∧ ((T j).m : ℝ) - m i = w := by
  have he := eventually_of_ae (P := P)
    (p := fun x => temperedCost p W φ g β Xs x.1 x.2 =
      pooledCost (basins hA hφ hZ ht) T v β Xs x.1 x.2)
    (Eventually.of_forall fun n => temperedCost_eq hA hφ hZ ht h T hg hiid β n)
  exact (rate_congr he).trans (pooledCost_rate_iff _ T a hβ h.pos hiid hint h₂ u w)

end Localization

end Rati.SLT.Phase

namespace Rati.SLT.Signal.Model

open Phase Filter MeasureTheory Real Set Topology SingularLearningTheory

variable {I : Type*} [Fintype I] [Nonempty I] (D : I → Model)
  (T : ∀ i, ((D i).basin 0).Tilt) {β : ℝ} {v : I → ℝ}

/-- A loss offset changes the mixture weights but cancels exactly in a
local posterior, even for a signed cost. -/
theorem cost_offset (M : Model) (g : (Fin M.d → ℝ) → ℝ)
    (β c : ℝ) {n : ℕ} (hn : 0 < n) (ω : ℕ → Bool) :
    temperedCost (p M.u c) M.W M.φ g β sample n ω =
    temperedCost (p M.u 0) M.W M.φ g β sample n ω := by
  have he (ψ : (Fin M.d → ℝ) → ℝ) := evidence_shift (β := β) (φ := ψ) (Xs := sample)
    (p := p M.u 0) (p' := p M.u c) (ω := ω) M.geometry.compact.measurableSet hn
    (M.log_shift n ω c)
  rw [temperedCost, temperedCost, he, he, mul_div_mul_left _ _ (exp_ne_zero _)]

/-- The expected cost conditioned on data and then averaged over the
actual posterior on basins at arbitrary offsets. -/
def risk (v : I → ℝ) (β : ℝ) (δ : ℕ → I → ℝ) (n : ℕ) (ω : ℕ → Bool) :=
  (posterior (energies D β (δ n) (n, ω) + Basin.priorCorrection v)).expect
    (fun i => temperedCost (p (D i).u (δ n i)) (D i).W (D i).φ (T i).cost β sample n ω)

/-- Offset-shifted numerator energy. The local cost is fixed at zero
offset and the same extensive penalty appears on both sides. -/
def costEnergies (β : ℝ) (δ : I → ℝ) (x : ℕ × (ℕ → Bool)) (i : I) :=
  (T i).basin.energy β sample x + x.1 * β * δ i

theorem risk_ratio (v : I → ℝ) (β : ℝ) (δ : ℕ → I → ℝ) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂P, risk D T v β δ n ω =
      evidenceRatio (energies D β (δ n) (n, ω) + Basin.priorCorrection v)
        (costEnergies D T β (δ n) (n, ω) + Basin.priorCorrection v) := by
  have hp (H : I → Basin q) := ae_all_iff.mpr fun i => ae_positive_evidence (β := β)
    (H i).standing (H i).prior (H i).zeroSet iid n
  filter_upwards [hp (fun i => (D i).basin 0), hp (fun i => (T i).basin),
    ae_all_iff.mpr fun i => (D i).shift n hn] with ω h h' hs
  rw [risk, evidenceRatio_expect]
  congr 1
  funext i
  rw [cost_offset (D i) (T i).cost β (δ n i) hn ω,
    Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub,
    energies, costEnergies, hs i β (δ n i), add_sub_add_right_eq_sub, Basin.energy,
    Basin.energy, freeEnergy, freeEnergy, neg_sub_neg, exp_sub, exp_log (h' i), exp_log (h i)]
  rfl

def costProfiles (β : ℝ) (i : I) := Profile.basin β (log 2) (T i).lam (T i).m

omit [Fintype I] [Nonempty I] in
theorem costExpansion (hβ : 0 < β) (s : I → Profile)
    (hs : ∀ᶠ n in atTop, ∀ i, 0 ≤ schedule s n i) :
    Expansion P (fun x => costEnergies D T β (schedule s x.1) x)
      (fun i => (costProfiles D T β i).shift β (s i)) 0 := by
  have ho : OffsetLaw P (costEnergies D T β) β :=
    Eventually.of_forall fun x δ _ i => by simp [costEnergies]
  refine ho.expansion (fun i => ?_) s hs
  have ht := (T i).basin.residual_tight hβ iid
  have hn : (T i).basin.noise β sample = 0 := (D i).noise β 0
  have hp : (T i).basin.profile β = costProfiles D T β i := by
    have he : (T i).basin.loss = log 2 := by
      change ((D i).basin 0).loss = log 2
      rw [loss, add_zero]
    rw [Basin.profile, he]
    rfl
  unfold Basin.residual at ht
  rw [hn, hp] at ht
  simpa only [costEnergies, Pi.zero_apply, mul_zero, add_zero, sub_zero] using ht

/-- In the critical window both competitions see the *same* loss
schedule. Their best indices can nevertheless differ. -/
theorem risk_rate (hβ : 0 < β) (s : I → Profile) (v : I → ℝ)
    (hs : ∀ᶠ n in atTop, ∀ i, 0 ≤ schedule s n i) {i j : I}
    (hi : Optimal (fun k => (profiles D β k).shift β (s k)) i)
    (hj : Optimal (fun k => (costProfiles D T β k).shift β (s k)) j) :
    HasRateInProbability P (risk D T v β (schedule s))
      (fun n => exp (((profiles D β i).shift β (s i)).score n -
        ((costProfiles D T β j).shift β (s j)).score n)) := by
  have he := (offsetLaw D β).expansion (expansion D hβ) s hs
  have hp := he.paired (costExpansion D T hβ s hs)
  let A := fun x : ℕ × (ℕ → Bool) => energies D β (schedule s x.1) x
  let H := fun x : ℕ × (ℕ → Bool) => costEnergies D T β (schedule s x.1) x
  have hc : ∀ᶠ x in inProbability P, risk D T v β (schedule s) x.1 x.2 =
      evidenceRatio (A x + Basin.priorCorrection v) (H x + Basin.priorCorrection v) := by
    refine eventually_of_ae ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact risk_ratio D T v β (schedule s) hn
  refine (rate_congr hc).mpr ((rate_shift_iff (F := A) (H := H) _ _).mpr ?_)
  apply (hp.rate_iff (fun n => ((profiles D β i).shift β (s i)).score n -
    ((costProfiles D T β j).shift β (s j)).score n)).mpr
  intro k l hk hl _
  exact ⟨0, by simp [hk.eq_of_optimal hi, hl.eq_of_optimal hj]⟩

/-- Directly usable exponents for the common critical regime with
equal extensive loss. The correction can involve either multiplicity. -/
theorem risk_powerLog (hβ : 0 < β) (s : I → Profile) (v : I → ℝ)
    (hs : ∀ᶠ n in atTop, ∀ i, 0 ≤ schedule s n i) {i j : I}
    (hi : Optimal (fun k => (profiles D β k).shift β (s k)) i)
    (hj : Optimal (fun k => (costProfiles D T β k).shift β (s k)) j)
    (hl : (s i).linear = (s j).linear) :
    HasRateInProbability P (risk D T v β (schedule s))
      (powerLog ((D i).lam - (T j).lam + β * ((s i).logCoeff - (s j).logCoeff))
        (((T j).m : ℝ) - (D i).m + β * ((s j).logLogCoeff - (s i).logLogCoeff))) := by
  rw [rate_powerLog_iff]
  refine (risk_rate D T hβ s v hs hi hj).of_comparable one_pos one_pos
    (Eventually.of_forall fun n => ?_)
  simp only [Profile.score, Profile.shift, costProfiles, profiles, Profile.basin, hl, one_mul]
  ring_nf
  exact ⟨le_rfl, le_rfl⟩

end Rati.SLT.Signal.Model
