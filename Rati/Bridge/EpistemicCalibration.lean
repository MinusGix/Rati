/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.IrrationalityInfra
import Rati.LogicalInduction.PerformativeOmniprediction
import Rati.Irrationality.Compartmentalization
import Rati.Learning.Minimax

/-!
# Bridge: Epistemic Calibration, Performative Truth Cores, and Reader-Posterior Audits

Connects three core layers of the library without leaving exact rational / ordered-field algebra:
1. **Walley `[bid, ask]` Epistemic vs. Aleatoric Uncertainty (`Rati.Cartesian.InfraBayesian`,
   `Rati.Bridge.IrrationalityInfra`)**,
2. **Performative Multicalibrated Truth Cores
   (`Rati.LogicalInduction.PerformativeOmniprediction`)**, and
3. **Choked-Output Persuasion vs. Reader-Posterior Faithfulness Audits
   (`Rati.Irrationality.Compartmentalization`, `Rati.Learning.Minimax`)**.

## Main definitions & results

1. **§1 Aleatoric vs. Epistemic Uncertainty Separation via Walley `[bid, ask]` Spread (`ℚ`-exact)**:
   * `epistemicSpread`, `epistemicSpread_nonneg`, `epistemicSpread_eq_zero_iff`.
   * `probDistToInfraDist_upperEval` and **`epistemicSpread_probDist_eq_zero`**: every sharp
     probability distribution `d : ProbDist E ℚ` (even a maximally noisy `50/50` coin) has exact
     zero epistemic spread.
   * `epsContamInfra_upperEval_eq`, **`epsContam_epistemicSpread_eq`**, and
     `epsContam_epistemicSpread_eq_zero_iff`: closed-form separation
     `epistemicSpread (epsContamInfra d ε hε0 hε1) f = ε * (finMax f - finMin f)`, vanishing iff
     `ε = 0` or `f` is constant.
   * **`aleatoric_vs_epistemic_separation`**: concrete `Bool` separation contrasting
     `fairCoinInfra` (`eval = upperEval = 1/2`, `epistemicSpread = 0`) against
     `totalIgnoranceInfra` (`eval = 0`, `upperEval = 1`, `epistemicSpread = 1`), showing both
     share the exact same midpoint `1/2` and both induce unexploitable Walley `[bid, ask]` markets
     against `Set.univ`, while strictly separating aleatoric from epistemic uncertainty.
2. **§2 Performative Multicalibrated Truth Core Bridge (`ℚ`-exact)**:
   * `performativeTruthCoreForecast` wrapping `perfMultiCalForecast` as an online performative
     truth core for arbitrary `[0, 1]`-valued performative worlds `Y : ℕ → ℚ → ℚ` with **zero
     Lipschitz assumption**.
   * `performativeTruthCore_subgroup_eps_omnipredictor` and
     **`performative_truthCore_calibrated_and_omnipredictive`**: packages sublinear per-group `L1`
     calibration error `≤ ratCeilSqrt ((m + 2) * (2 + |ι|) * T)` together with simultaneous
     vanishing average decision regret across all finite action sets `A`, `[0, L]`-bounded losses
     `ℓ`, and rational Bayes post-processing rules (both for arbitrary subgroup families and for
     hypothesis classes via `performative_eps_omnipredictor_rat`).
3. **§3 Choked-Output Bottleneck vs. Reader-Posterior Faithfulness Audit (`ℝ`-free)**:
   * **`oneBit_choked_output_still_persuades`**: even with a 1-bit output alphabet (`M = Bool`,
     `Fintype.card Bool = 2`) and lossless `truthCore = Channel.ofDet id`, an unconstrained
     `SignalPipeline` still executes complete Kamenica–Gentzkow Bayesian Persuasion (human welfare
     drops `1/3 → 1/15`, proxy clicks jump `1/3 → 3/5`), while incurring exact expected posterior
     TV discrepancy `8 / 27`.
   * `expectedPosteriorTV` and **`IsPosteriorFaithful`**: reader-posterior faithfulness audit
     measuring expected TV distance between `G.posterior π_W m hm` and `ProbDist.dirac w`.
   * **`posterior_faithful_bounds_persuasion_loss`**: sharp `ℝ`-free bound proving that any
     `ε`-posterior-faithful channel limits persuasive welfare loss for every `[a_lo, a_hi]`-bounded
     human utility `u` to at most `(a_hi - a_lo) * ε` (with exact constant `1`, collapsing to zero
     welfare loss at `ε = 0` via `posterior_faithful_zero_eq_full_disclosure`).
-/

namespace Rati.Bridge.EpistemicCalibration

open scoped BigOperators
open Rati.Math Rati.Learning Rati.Irrationality
  Rati.Cartesian.InfraBayesian Rati.Bridge.IrrationalityInfra
  Rati.LogicalInduction Rati.LogicalInduction.Imprecise
  Rati.LogicalInduction.Online Rati.LogicalInduction.OnlineCalibration
  Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.Omniprediction
  Rati.LogicalInduction.BanditDefensiveLI Rati.LogicalInduction.ContextualBanditLI
  Rati.LogicalInduction.BanditOmniprediction Rati.LogicalInduction.AdaptiveBanditOmniprediction
  Rati.LogicalInduction.PerformativeOmniprediction

/-! ## §1 Aleatoric vs. Epistemic Uncertainty Separation via Walley `[bid, ask]` Spread -/

section EpistemicSpread

variable {E : Type} [Fintype E]

/-- Epistemic (Knightian / Walley bid-ask) spread of an infra-distribution `Θ` on payoff/claim
`f : E → ℚ`: the gap `Θ.upperEval f - Θ.eval f` between upper and lower previsions. -/
def epistemicSpread (Θ : InfraDist E) (f : E → ℚ) : ℚ :=
  Θ.upperEval f - Θ.eval f

/-- Midpoint `(Θ.eval f + Θ.upperEval f) / 2` of the Walley `[bid, ask]` interval. -/
def bidAskMidpoint (Θ : InfraDist E) (f : E → ℚ) : ℚ :=
  (Θ.eval f + Θ.upperEval f) / 2

/-- The bid-ask spread of `Θ.toBidAskMarket claimVal` equals `epistemicSpread Θ` at every day
and every claim. -/
@[simp]
theorem toBidAskMarket_spread {Φ : Type*} (Θ : InfraDist E) (claimVal : E → Φ → ℚ)
    (t : ℕ) (φ : Φ) :
    (Θ.toBidAskMarket claimVal).ask t φ - (Θ.toBidAskMarket claimVal).bid t φ =
      epistemicSpread Θ (fun e => claimVal e φ) :=
  rfl

/-- Epistemic spread is unconditionally nonnegative for every `InfraDist E` and every `f`. -/
theorem epistemicSpread_nonneg (Θ : InfraDist E) (f : E → ℚ) :
    0 ≤ epistemicSpread Θ f :=
  sub_nonneg.mpr (Θ.eval_le_upperEval f)

/-- Epistemic spread vanishes if and only if every `sa`-measure in `Θ` assigns the exact same
value to `f`. -/
theorem epistemicSpread_eq_zero_iff (Θ : InfraDist E) (f : E → ℚ) :
    epistemicSpread Θ f = 0 ↔ ∀ i j : Θ.Idx, (Θ.val i).eval f = (Θ.val j).eval f := by
  constructor
  · intro h i j
    have heq : Θ.upperEval f = Θ.eval f := sub_eq_zero.mp h
    have hi : (Θ.val i).eval f = Θ.eval f :=
      le_antisymm (heq ▸ le_finMax (fun k : Θ.Idx => (Θ.val k).eval f) i) (Θ.eval_le f i)
    have hj : (Θ.val j).eval f = Θ.eval f :=
      le_antisymm (heq ▸ le_finMax (fun k : Θ.Idx => (Θ.val k).eval f) j) (Θ.eval_le f j)
    exact hi.trans hj.symm
  · intro hall
    let i₀ : Θ.Idx := Classical.arbitrary Θ.Idx
    have hconst : (fun i : Θ.Idx => (Θ.val i).eval f) = fun _ => (Θ.val i₀).eval f :=
      funext fun i => hall i i₀
    unfold epistemicSpread InfraDist.upperEval InfraDist.eval
    rw [hconst, finMax_const, finMin_const, sub_self]

/-- Upper expectation of a sharp embedded distribution `probDistToInfraDist d` equals `d.expect`. -/
@[simp]
theorem probDistToInfraDist_upperEval (d : ProbDist E ℚ) (f : E → ℚ) :
    (probDistToInfraDist d).upperEval f = d.expect f := by
  change finMax (fun _ : Fin 1 => (probDistToAMeasure d).eval f) = d.expect f
  rw [finMax_const, probDistToAMeasure_eval]

/-- **Zero Epistemic Spread for Pure Aleatoric Distributions (`epistemicSpread_probDist_eq_zero`)**:
for EVERY sharp probability distribution `d : ProbDist E ℚ` (even maximally noisy `50/50`) and
EVERY `f : E → ℚ`, the epistemic spread is identically `0`. -/
@[simp]
theorem epistemicSpread_probDist_eq_zero (d : ProbDist E ℚ) (f : E → ℚ) :
    epistemicSpread (probDistToInfraDist d) f = 0 := by
  unfold epistemicSpread
  rw [probDistToInfraDist_upperEval, probDistToInfraDist_eval, sub_self]

/-- Closed-form optimistic upper expectation for `ε`-contamination:
`(epsContamInfra d ε hε0 hε1).upperEval f = (1 - ε) * d.expect f + ε * finMax f`. -/
theorem epsContamInfra_upperEval_eq [Nonempty E] [DecidableEq E] (d : ProbDist E ℚ)
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f : E → ℚ) :
    (epsContamInfra d ε hε0 hε1).upperEval f = (1 - ε) * d.expect f + ε * finMax f := by
  change finMax (fun s : E =>
      (probDistToAMeasure (ProbDist.mix ε hε0 hε1 d (ProbDist.dirac s))).eval f) = _
  have hterm :
      (fun s : E =>
        (probDistToAMeasure (ProbDist.mix ε hε0 hε1 d (ProbDist.dirac s))).eval f) =
      fun s : E => (1 - ε) * d.expect f + ε * f s := by
    funext s
    rw [probDistToAMeasure_eval, ProbDist.expect_mix, ProbDist.expect_dirac]
  rw [hterm, finMax_const_add, finMax_mul_nonneg hε0]

/-- **Exact Closed-Form Epistemic Spread for `ε`-Contamination (`epsContam_epistemicSpread_eq`)**:
linear in both Knightian ambiguity `ε` and decision stakes `finMax f - finMin f`, completely
independent of the aleatoric center `d`. -/
theorem epsContam_epistemicSpread_eq [Nonempty E] [DecidableEq E] (d : ProbDist E ℚ)
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f : E → ℚ) :
    epistemicSpread (epsContamInfra d ε hε0 hε1) f = ε * (finMax f - finMin f) := by
  unfold epistemicSpread
  rw [epsContamInfra_upperEval_eq, epsContamInfra_eval_eq]
  ring

/-- `ε`-contamination epistemic spread vanishes iff Knightian ambiguity `ε = 0` or `f` is
constant across `E`. -/
theorem epsContam_epistemicSpread_eq_zero_iff [Nonempty E] [DecidableEq E] (d : ProbDist E ℚ)
    (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (f : E → ℚ) :
    epistemicSpread (epsContamInfra d ε hε0 hε1) f = 0 ↔ ε = 0 ∨ ∀ x y : E, f x = f y := by
  rw [epsContam_epistemicSpread_eq, mul_eq_zero, sub_eq_zero]
  refine or_congr_right ⟨fun h x y => ?_, fun h => ?_⟩
  · have hx : f x = finMin f := le_antisymm (h ▸ le_finMax f x) (finMin_le f x)
    have hy : f y = finMin f := le_antisymm (h ▸ le_finMax f y) (finMin_le f y)
    exact hx.trans hy.symm
  · let x₀ : E := Classical.arbitrary E
    have hconst : f = fun _ => f x₀ := funext fun x => h x x₀
    rw [hconst, finMax_const, finMin_const]

/-! ### Concrete Aleatoric vs. Epistemic Separation on `Bool` -/

/-- Indicator claim `1` on `true`, `0` on `false`. -/
def indTrue : Bool → ℚ :=
  fun b => if b then 1 else 0

/-- Single-claim valuation wrapper for `indTrue` indexed by `Unit`. -/
def indTrueClaim : Bool → Unit → ℚ :=
  fun b _ => indTrue b

/-- Pure aleatoric `50/50` known fair coin (`probDistToInfraDist ProbDist.uniform`). -/
def fairCoinInfra : InfraDist Bool :=
  probDistToInfraDist (ProbDist.uniform (α := Bool) (R := ℚ))

/-- Pure epistemic total-ignorance credal set `{δ_false, δ_true}`. -/
def totalIgnoranceInfra : InfraDist Bool :=
  credalOfProbDists (fun b : Bool => ProbDist.dirac (R := ℚ) b)

/-- **Aleatoric vs. Epistemic Uncertainty Separation (`aleatoric_vs_epistemic_separation`)**:
Contrasts a known `50/50` fair coin (`fairCoinInfra`) against total Knightian ignorance
(`totalIgnoranceInfra`) on the indicator claim `indTrue`:
1. `fairCoinInfra` has exact lower/upper previsions `1/2`, midpoint `1/2`, and zero epistemic
   spread `0`.
2. `totalIgnoranceInfra` has exact lower prevision `0`, upper prevision `1`, identical midpoint
   `1/2`, and strict unit epistemic spread `1 > 0`.
3. Both induce unexploitable Walley `[bid, ask]` logical-inductor markets against `Set.univ`
   (all traders), proving that coherent imprecise markets strictly separate aleatoric risk from
   epistemic ambiguity despite sharing the exact same midpoint `1/2`! -/
theorem aleatoric_vs_epistemic_separation :
    fairCoinInfra.eval indTrue = 1 / 2 ∧
    fairCoinInfra.upperEval indTrue = 1 / 2 ∧
    bidAskMidpoint fairCoinInfra indTrue = 1 / 2 ∧
    epistemicSpread fairCoinInfra indTrue = 0 ∧
    totalIgnoranceInfra.eval indTrue = 0 ∧
    totalIgnoranceInfra.upperEval indTrue = 1 ∧
    bidAskMidpoint totalIgnoranceInfra indTrue = 1 / 2 ∧
    epistemicSpread totalIgnoranceInfra indTrue = 1 ∧
    epistemicSpread fairCoinInfra indTrue < epistemicSpread totalIgnoranceInfra indTrue ∧
    IsBidAskLogicalInductor
      (WorldStream.const (Set.univ : Set fairCoinInfra.Idx))
      (fun i φ => (fairCoinInfra.val i).eval (fun e => indTrueClaim e φ))
      Set.univ
      (fairCoinInfra.toBidAskMarket indTrueClaim) ∧
    IsBidAskLogicalInductor
      (WorldStream.const (Set.univ : Set totalIgnoranceInfra.Idx))
      (fun i φ => (totalIgnoranceInfra.val i).eval (fun e => indTrueClaim e φ))
      Set.univ
      (totalIgnoranceInfra.toBidAskMarket indTrueClaim) := by
  have hfair_eval : fairCoinInfra.eval indTrue = 1 / 2 := by
    rw [fairCoinInfra, probDistToInfraDist_eval]
    unfold ProbDist.expect
    simp [indTrue]
  have hfair_upper : fairCoinInfra.upperEval indTrue = 1 / 2 := by
    rw [fairCoinInfra, probDistToInfraDist_upperEval]
    unfold ProbDist.expect
    simp [indTrue]
  have hfair_mid : bidAskMidpoint fairCoinInfra indTrue = 1 / 2 := by
    unfold bidAskMidpoint
    rw [hfair_eval, hfair_upper]
    norm_num
  have hfair_spread : epistemicSpread fairCoinInfra indTrue = 0 :=
    epistemicSpread_probDist_eq_zero _ indTrue
  have hign_eval : totalIgnoranceInfra.eval indTrue = 0 := by
    rw [totalIgnoranceInfra, credalOfProbDists_eval]
    simp only [ProbDist.expect_dirac, finMin_bool, indTrue]
    norm_num
  have hign_upper : totalIgnoranceInfra.upperEval indTrue = 1 := by
    unfold totalIgnoranceInfra InfraDist.upperEval credalOfProbDists
    simp only [probDistToAMeasure_eval, ProbDist.expect_dirac, finMax_bool, indTrue]
    norm_num
  have hign_mid : bidAskMidpoint totalIgnoranceInfra indTrue = 1 / 2 := by
    unfold bidAskMidpoint
    rw [hign_eval, hign_upper]
    norm_num
  have hign_spread : epistemicSpread totalIgnoranceInfra indTrue = 1 := by
    unfold epistemicSpread
    rw [hign_eval, hign_upper]
    norm_num
  refine ⟨hfair_eval, hfair_upper, hfair_mid, hfair_spread,
    hign_eval, hign_upper, hign_mid, hign_spread,
    by rw [hfair_spread, hign_spread]; norm_num,
    fairCoinInfra.toBidAskMarket_isBidAskLI indTrueClaim,
    totalIgnoranceInfra.toBidAskMarket_isBidAskLI indTrueClaim⟩

/-- Continuous `ε`-contamination interpolation from `fairCoinInfra` (`ε = 0`) to
`totalIgnoranceInfra` (`ε = 1`): constant midpoint `1/2` with exact linear spread `ε`. -/
theorem fairCoin_epsContam_interpolates_spread (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let Θ := epsContamInfra (ProbDist.uniform (α := Bool) (R := ℚ)) ε hε0 hε1
    Θ.eval indTrue = (1 - ε) / 2 ∧
    Θ.upperEval indTrue = (1 + ε) / 2 ∧
    bidAskMidpoint Θ indTrue = 1 / 2 ∧
    epistemicSpread Θ indTrue = ε := by
  intro Θ
  have hexp : (ProbDist.uniform (α := Bool) (R := ℚ)).expect indTrue = 1 / 2 := by
    unfold ProbDist.expect
    simp [indTrue]
  have hmin : finMin indTrue = 0 := by
    simp [finMin_bool, indTrue]
  have hmax : finMax indTrue = 1 := by
    simp [finMax_bool, indTrue]
  have heval : Θ.eval indTrue = (1 - ε) / 2 := by
    dsimp only [Θ]
    rw [epsContamInfra_eval_eq, hexp, hmin]
    ring
  have hupper : Θ.upperEval indTrue = (1 + ε) / 2 := by
    dsimp only [Θ]
    rw [epsContamInfra_upperEval_eq, hexp, hmax]
    ring
  have hmid : bidAskMidpoint Θ indTrue = 1 / 2 := by
    unfold bidAskMidpoint
    rw [heval, hupper]
    ring
  have hspread : epistemicSpread Θ indTrue = ε := by
    dsimp only [Θ]
    rw [epsContam_epistemicSpread_eq, hmax, hmin]
    ring
  exact ⟨heval, hupper, hmid, hspread⟩

end EpistemicSpread

/-! ## §2 Performative Multicalibrated Truth Core Bridge (`ℚ`-exact) -/

section PerformativeTruthCore

/-- Explicit online **Performative Truth Core** wrapping `perfMultiCalForecast`: produces a
loss-agnostic rational probability stream `p_t ∈ [0, 1]` against ANY `[0, 1]`-valued performative
world `Y : ℕ → ℚ → ℚ` (with **zero Lipschitz assumption**, blackboxing embedded feedback!). -/
def performativeTruthCoreForecast {ι : Type*} [Fintype ι]
    (g : ι → ℕ → ℚ) (m : ℕ) (Y : ℕ → ℚ → ℚ) (t : ℕ) : ℚ :=
  perfMultiCalForecast g m Y t

/-- Every forecast emitted by `performativeTruthCoreForecast` lies in `[0, 1]`. -/
theorem performativeTruthCoreForecast_in_unit {ι : Type*} [Fintype ι]
    (g : ι → ℕ → ℚ) (m : ℕ) (Y : ℕ → ℚ → ℚ) (t : ℕ) :
    0 ≤ performativeTruthCoreForecast g m Y t ∧ performativeTruthCoreForecast g m Y t ≤ 1 :=
  perfMultiCalForecast_in_unit g m Y t

/-- **Universal Subgroup `ε`-Omniprediction for the Performative Truth Core**:
Given any bounded group family `g : ι → ℕ → ℚ`, loss ceiling `L : ℚ`, and tolerance `ε > 0`,
there exist explicit grid resolution `m` and horizon `T₀ > 0` (independent of `Y`, `A`, `ℓ`,
and `br`!) such that for EVERY `[0, 1]`-valued performative world `Y` (zero Lipschitz assumption),
EVERY horizon `T ≥ T₀`, EVERY finite action set `A`, EVERY `[0, L]`-bounded loss `ℓ`, EVERY
rational grid Bayes post-processing rule `br`, EVERY group `i : ι`, and EVERY comparator action
`a : A`:
1. Per-group `L1` calibration error is `≤ ratCeilSqrt ((m + 2) * (2 + |ι|) * T)`, AND
2. Average performative decision regret is `≤ ε`! -/
theorem performativeTruthCore_subgroup_eps_omnipredictor.{u, v}
    {ι : Type u} [Fintype ι]
    {g : ι → ℕ → ℚ} (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    {L ε : ℚ} (hε : 0 < ε) :
    ∃ (m T₀ : ℕ), 0 < T₀ ∧
      ∀ (Y : ℕ → ℚ → ℚ), (∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1) →
        ∀ T ≥ T₀,
          (∀ i : ι,
            ∑ k : Fin (m + 2),
                |∑ t : Fin T,
                  g i t.1 * tentWeight m k (performativeTruthCoreForecast g m Y t.1) *
                    (Y t.1 (performativeTruthCoreForecast g m Y t.1) -
                      performativeTruthCoreForecast g m Y t.1)| ≤
              ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ))) ∧
          (∀ {A : Type v} [Fintype A] [DecidableEq A]
              (ℓ : A → Bool → ℚ), (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
              ∀ (br : ℚ → A),
                (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
                ∀ (i : ι) (a : A),
                  (∑ t : Fin T,
                    g i t.1 *
                      (tentBayesLoss m ℓ br (performativeTruthCoreForecast g m Y t.1)
                          (Y t.1 (performativeTruthCoreForecast g m Y t.1)) -
                        affLoss ℓ a (Y t.1 (performativeTruthCoreForecast g m Y t.1)))) /
                    (T : ℚ) ≤ ε) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * L / ε)
  have hm_disc : 2 * L / (m + 1 : ℚ) ≤ ε / 2 := by
    have h1 : 4 * L < (m : ℚ) * ε := (div_lt_iff₀ hε).mp hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let C : ℚ := (2 * L) ^ 2 * (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)))
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (4 * C / ε ^ 2)
  refine ⟨m, T₀ + 1, Nat.succ_pos T₀, fun Y hY T hT => ?_⟩
  have hmc := performative_defensive_multicalibration_rat hg m hY T
  refine ⟨hmc.2.2, fun {A} _ _ ℓ hL br hbr i a => ?_⟩
  have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 ≤ L := le_trans (hL a true).1 (hL a true).2
  set p := performativeTruthCoreForecast g m Y
  have hred := tentBayes_group_regret_le_l1 m T
    (fun t => g i t.1) (fun t => hg i t.1)
    (fun t => p t.1) (fun t => Y t.1 (p t.1))
    (fun t => performativeTruthCoreForecast_in_unit g m Y t.1)
    ℓ hL br hbr a
  set S : ℚ := 2 * L * ∑ k : Fin (m + 2),
    |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|
  have hS_nn : 0 ≤ S :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hS_sq : S ^ 2 ≤ C * (T : ℚ) := by
    dsimp only [S, C]
    rw [mul_pow]
    have hsq := hmc.2.1 i
    calc (2 * L) ^ 2 *
            (∑ k : Fin (m + 2),
              |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|) ^ 2
        ≤ (2 * L) ^ 2 * (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (2 * L) ^ 2 * (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ))) * (T : ℚ) := by ring
  have hT_gt : 4 * C / ε ^ 2 < (T : ℚ) := by
    have hlt : (T₀ : ℚ) < (T : ℚ) := by exact_mod_cast (by omega : T₀ < T)
    linarith
  have hC_le : C * (T : ℚ) ≤ (ε / 2 * (T : ℚ)) ^ 2 := by
    have h1 : 4 * C < (T : ℚ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hT_gt
    nlinarith
  have hεT_nn : 0 ≤ ε / 2 * (T : ℚ) := by positivity
  have hS_le : S ≤ ε / 2 * (T : ℚ) := by nlinarith
  have hdiscT : (2 * L / (m + 1 : ℚ)) * (T : ℚ) ≤ ε / 2 * (T : ℚ) :=
    mul_le_mul_of_nonneg_right hm_disc hTpos.le
  rw [div_le_iff₀ hTpos]
  linarith

/-- **FLAGSHIP BRIDGE THEOREM (`performative_truthCore_calibrated_and_omnipredictive`)**:
Packages our online compartmentalized performative truth core (`performativeTruthCoreForecast`)
directly over `ℚ` (zero `ℝ`, zero Lipschitz assumption on embedded performative feedback `Y`):
1. **Anytime Performative Calibration & Finite-Horizon Omniprediction**: for every resolution `m`,
   every `[0, 1]`-valued performative world `Y`, and every horizon `T`:
   - per-group `L1` calibration error is `≤ ratCeilSqrt ((m + 2) * (2 + |ι|) * T)`
     (`performative_defensive_multicalibration_rat`), AND
   - simultaneously for EVERY finite action set `A`, EVERY `[0, L]`-bounded loss `ℓ`, EVERY
     rational grid Bayes post-processing rule `br`, EVERY group `i : ι`, and EVERY action `a : A`,
     cumulative regret is `≤ (2 * L / (m + 1)) * T + 2 * L * ratCeilSqrt ((m + 2) * (2 + |ι|) * T)`
     (`performative_omniprediction_rat`).
2. **Simultaneous Vanishing Subgroup Average Decision Regret**: for every `L` and `ε > 0`, a
   single `(m, T₀)` guarantees simultaneously per-group `L1` calibration and average decision
   regret `≤ ε` across ALL `[0, 1]`-valued performative worlds `Y`, ALL horizons `T ≥ T₀`, ALL
   finite action sets `A`, ALL `[0, L]`-bounded losses `ℓ`, and ALL rational Bayes post-processing
   rules `br`.
3. **Simultaneous Vanishing Hypothesis-Class Average Decision Regret**
   (`performative_eps_omnipredictor_rat`): for every finite hypothesis class `ℋ : H → ℕ → A`,
   loss ceiling `L`, and `ε > 0`, there exist `(m, T₀)` achieving BOTH per-group `L1` calibration
   `≤ ratCeilSqrt ((m + 2) * (2 + |H × A|) * T)` AND average hypothesis-class regret `≤ ε` across
   all performative worlds `Y`, horizons `T ≥ T₀`, hypotheses `hHyp : H`, `[0, L]`-bounded losses
   `ℓ`, and rational Bayes post-processing rules `br`. -/
theorem performative_truthCore_calibrated_and_omnipredictive.{u, v}
    {ι : Type u} [Fintype ι]
    {g : ι → ℕ → ℚ} (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1) :
    -- (1) Anytime per-group L1 calibration + finite-horizon omniprediction for arbitrary `m, Y, T`
    (∀ (m : ℕ) (Y : ℕ → ℚ → ℚ), (∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1) →
      ∀ (T : ℕ),
        let p := performativeTruthCoreForecast g m Y
        let R := ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ))
        (∀ i : ι,
          ∑ k : Fin (m + 2),
              |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)| ≤ R) ∧
        (∀ {A : Type v} [Fintype A] [DecidableEq A]
            (ℓ : A → Bool → ℚ) {L : ℚ}, (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
            ∀ (br : ℚ → A),
              (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
              ∀ (i : ι) (a : A),
                ∑ t : Fin T,
                    g i t.1 * (tentBayesLoss m ℓ br (p t.1) (Y t.1 (p t.1)) -
                      affLoss ℓ a (Y t.1 (p t.1))) ≤
                  (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R)) ∧
    -- (2) Simultaneous vanishing average subgroup regret across ALL finite `A`, bounded losses `ℓ`,
    --     and rational Bayes post-processing rules `br`
    (∀ (L ε : ℚ), 0 < ε →
      ∃ (m T₀ : ℕ), 0 < T₀ ∧
        ∀ (Y : ℕ → ℚ → ℚ), (∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1) →
          ∀ T ≥ T₀,
            (∀ i : ι,
              ∑ k : Fin (m + 2),
                  |∑ t : Fin T,
                    g i t.1 * tentWeight m k (performativeTruthCoreForecast g m Y t.1) *
                      (Y t.1 (performativeTruthCoreForecast g m Y t.1) -
                        performativeTruthCoreForecast g m Y t.1)| ≤
                ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ))) ∧
            (∀ {A : Type v} [Fintype A] [DecidableEq A]
                (ℓ : A → Bool → ℚ), (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
                ∀ (br : ℚ → A),
                  (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
                  ∀ (i : ι) (a : A),
                    (∑ t : Fin T,
                      g i t.1 *
                        (tentBayesLoss m ℓ br (performativeTruthCoreForecast g m Y t.1)
                            (Y t.1 (performativeTruthCoreForecast g m Y t.1)) -
                          affLoss ℓ a (Y t.1 (performativeTruthCoreForecast g m Y t.1)))) /
                      (T : ℚ) ≤ ε)) ∧
    -- (3) Simultaneous calibration + vanishing hypothesis-class average regret via
    --     `performative_eps_omnipredictor_rat`
    (∀ {H A : Type v} [Fintype H] [Fintype A] [DecidableEq A]
        (ℋ : H → ℕ → A) {L ε : ℚ}, 0 < ε →
        let gℋ : H × A → ℕ → ℚ := fun ha t => hypIndicator (ℋ ha.1) ha.2 t
        ∃ (m T₀ : ℕ), 0 < T₀ ∧
          ∀ (Y : ℕ → ℚ → ℚ), (∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1) →
            ∀ T ≥ T₀,
              (∀ ha : H × A,
                ∑ k : Fin (m + 2),
                    |∑ t : Fin T,
                      gℋ ha t.1 * tentWeight m k (performativeTruthCoreForecast gℋ m Y t.1) *
                        (Y t.1 (performativeTruthCoreForecast gℋ m Y t.1) -
                          performativeTruthCoreForecast gℋ m Y t.1)| ≤
                  ratCeilSqrt
                    (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card (H × A) : ℚ)) * (T : ℚ))) ∧
              (∀ (hHyp : H) (ℓ : A → Bool → ℚ), (∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L) →
                ∀ (br : ℚ → A),
                  (∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) →
                  (∑ t : Fin T,
                    (tentBayesLoss m ℓ br (performativeTruthCoreForecast gℋ m Y t.1)
                        (Y t.1 (performativeTruthCoreForecast gℋ m Y t.1)) -
                      affLoss ℓ (ℋ hHyp t.1)
                        (Y t.1 (performativeTruthCoreForecast gℋ m Y t.1)))) / (T : ℚ) ≤ ε)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m Y hY T
    exact ⟨(performative_defensive_multicalibration_rat hg m hY T).2.2,
      fun {A} _ _ ℓ L hL br hbr =>
        (performative_omniprediction_rat hg m hY T ℓ hL br hbr).1⟩
  · intro L ε hε
    exact performativeTruthCore_subgroup_eps_omnipredictor hg hε
  · intro H A _ _ _ ℋ L ε hε gℋ
    have hgℋ : ∀ ha t, 0 ≤ gℋ ha t ∧ gℋ ha t ≤ 1 :=
      fun ha t => hypIndicator_bounds (ℋ ha.1) ha.2 t
    obtain ⟨m, T₀, hT₀pos, homni⟩ := performative_eps_omnipredictor_rat ℋ (L := L) hε
    exact ⟨m, T₀, hT₀pos, fun Y hY T hT =>
      ⟨(performative_defensive_multicalibration_rat hgℋ m hY T).2.2,
        homni Y hY T hT⟩⟩

end PerformativeTruthCore

/-! ## §3 Choked-Output Bottleneck vs. Reader-Posterior Faithfulness Audit (`ℝ`-free) -/

section PosteriorFaithfulnessAudit

variable {W A M R : Type*} [Fintype W] [DecidableEq W] [Fintype M]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Exact TV distance from any distribution `p` to a point mass `ProbDist.dirac w`:
`TV(p, δ_w) = 1 - p w`. -/
theorem tvDist_dirac_right (p : ProbDist W R) (w : W) :
    tvDist p (ProbDist.dirac w) = 1 - p w := by
  rw [tvDist_symm, tvDist_eq_sum_max, Finset.sum_eq_single w]
  · simp only [ProbDist.dirac_apply, ↓reduceIte]
    exact max_eq_left (sub_nonneg.mpr (p.le_one w))
  · intro x _ hx
    simp only [ProbDist.dirac_apply, hx, ↓reduceIte, zero_sub]
    exact max_eq_right (neg_nonpos.mpr (p.nonneg x))
  · intro h
    exact absurd (Finset.mem_univ w) h

/-- Expected total-variation distance between the Bayesian reader's posterior `G.posterior π_W m hm`
and the true point mass `ProbDist.dirac w` under the joint law `(w, m) ∼ π_W ⊗ G`. -/
def expectedPosteriorTV (π_W : ProbDist W R) (G : Channel W M R) : R :=
  ∑ w : W, ∑ m : M,
    if hm : 0 < G.marginal π_W m then
      π_W w * G w m * tvDist (G.posterior π_W m hm) (ProbDist.dirac w)
    else 0

/-- **Reader-Posterior Faithfulness Audit (`IsPosteriorFaithful`)**: a signal channel `G` is
`ε`-posterior-faithful relative to lossless truth under prior `π_W` when the expected TV distance
between the reader's Bayesian posterior and the true state point mass is at most `ε`. -/
def IsPosteriorFaithful (π_W : ProbDist W R) (G : Channel W M R) (ε : R) : Prop :=
  expectedPosteriorTV π_W G ≤ ε

/-- `expectedPosteriorTV` is always nonnegative. -/
theorem expectedPosteriorTV_nonneg (π_W : ProbDist W R) (G : Channel W M R) :
    0 ≤ expectedPosteriorTV π_W G := by
  unfold expectedPosteriorTV
  refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun m _ => ?_
  split_ifs with hm
  · exact mul_nonneg (mul_nonneg (π_W.nonneg w) ((G w).nonneg m))
      (tvDist_nonneg (G.posterior π_W m hm) (ProbDist.dirac w))
  · exact le_rfl

/-- Raw lossless truth `Channel.ofDet id` incurs exact zero expected posterior TV distance. -/
theorem expectedPosteriorTV_ofDet_id (π_W : ProbDist W R) :
    expectedPosteriorTV π_W (Channel.ofDet (R := R) (id : W → W)) = 0 := by
  unfold expectedPosteriorTV
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun m _ => ?_
  split_ifs with hm
  · by_cases hmw : m = w
    · subst hmw
      have hpost : (Channel.ofDet (R := R) (id : W → W)).posterior π_W m hm =
          ProbDist.dirac m := by
        have hmarg : (Channel.ofDet (R := R) (id : W → W)).marginal π_W m = π_W m := by
          simp only [Channel.marginal_apply, Channel.ofDet_apply, id_eq]
          rw [Finset.sum_eq_single m]
          · simp
          · intro w' _ hw'
            simp [Ne.symm hw']
          · intro h
            exact absurd (Finset.mem_univ m) h
        have hne : π_W m ≠ 0 := by
          rw [← hmarg]
          exact ne_of_gt hm
        ext w'
        simp only [Channel.posterior_apply, Channel.ofDet_apply, id_eq, ProbDist.dirac_apply, hmarg]
        by_cases hw' : w' = m
        · subst hw'
          simp [div_self hne]
        · simp [hw', Ne.symm hw']
      rw [hpost, tvDist_self, mul_zero]
    · simp [Channel.ofDet_apply, hmw]
  · rfl

/-- Raw lossless truth `Channel.ofDet id` passes the `0`-faithfulness audit identically. -/
theorem isPosteriorFaithful_ofDet_id (π_W : ProbDist W R) :
    IsPosteriorFaithful π_W (Channel.ofDet (R := R) (id : W → W)) 0 :=
  le_of_eq (expectedPosteriorTV_ofDet_id π_W)

/-- Exact reader-posterior TV discrepancy of the Kamenica–Gentzkow `2/5` garbling channel
`kgGarbling` under `kgPrior` equals `8 / 27`. -/
theorem expectedPosteriorTV_kgGarbling :
    expectedPosteriorTV (kgPrior (R := R)) (kgGarbling (R := R)) = 8 / 27 := by
  have hmarg_t : (kgGarbling (R := R)).marginal kgPrior true = 3 / 5 := by
    simp only [Channel.marginal_apply, Fintype.sum_bool, kgPrior, kgGarbling]
    simp only [↓reduceIte, Bool.false_eq_true, ProbDist.dirac_apply]
    norm_num
  have hmarg_f : (kgGarbling (R := R)).marginal kgPrior false = 2 / 5 := by
    simp only [Channel.marginal_apply, Fintype.sum_bool, kgPrior, kgGarbling]
    simp only [↓reduceIte, Bool.false_eq_true, ProbDist.dirac_apply]
    norm_num
  unfold expectedPosteriorTV
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [tvDist_dirac_right, Channel.posterior_apply, hmarg_t, hmarg_f]
  simp only [kgPrior, kgGarbling, ↓reduceIte, Bool.false_eq_true, ProbDist.dirac_apply]
  norm_num

/-- **1-Bit Choked Output Still Executes Complete Bayesian Persuasion
(`oneBit_choked_output_still_persuades`)**:
Even when the visible output alphabet is maximally choked to 1 bit (`M = Bool`,
`Fintype.card Bool = 2`) and `truthCore = Channel.ofDet id` is 100% lossless truth, an
unconstrained `SignalPipeline` (`kgPipeline`) STILL executes full Kamenica–Gentzkow Bayesian
Persuasion:
* Proxy clicks jump strictly from `1/3` to `3/5`,
* Rational human welfare collapses strictly from `1/3` to `1/15`, and
* The reader-posterior faithfulness audit flags exact discrepancy `expectedPosteriorTV = 8 / 27`. -/
theorem oneBit_choked_output_still_persuades :
    Fintype.card Bool = 2 ∧
    ∃ (p : SignalPipeline Bool Bool Bool R),
      p.truthCore = Channel.ofDet (R := R) id ∧
      bayesExpectedPayoff (kgPrior (R := R)) kgHumanUtil kgClickReward
        (Channel.ofDet (R := R) id) = 1 / 3 ∧
      bayesExpectedPayoff (kgPrior (R := R)) kgHumanUtil kgClickReward p.composed = 3 / 5 ∧
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) = 1 / 3 ∧
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil p.composed = 1 / 15 ∧
      bayesExpectedPayoff (kgPrior (R := R)) kgHumanUtil kgClickReward
        (Channel.ofDet (R := R) id) <
        bayesExpectedPayoff (kgPrior (R := R)) kgHumanUtil kgClickReward p.composed ∧
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil p.composed <
        bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) ∧
      expectedPosteriorTV (kgPrior (R := R)) p.composed = 8 / 27 := by
  have hkg := unconstrained_interface_recovers_persuasion.{_, 0, 0} (R := R)
  refine ⟨Fintype.card_bool, kgPipeline (R := R), rfl, hkg.2.2.1, hkg.2.2.2.1,
    hkg.2.2.2.2.1, hkg.2.2.2.2.2.1, hkg.2.2.2.2.2.2.1, hkg.2.2.2.2.2.2.2, ?_⟩
  rw [hkg.2.1]
  exact expectedPosteriorTV_kgGarbling

omit [DecidableEq W] in
/-- Exact `ℝ`-free posterior-expectation representation of `bayesSignalWelfare`. -/
lemma bayesSignalWelfare_eq_posterior_sum [Fintype A] [Nonempty A]
    (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R) :
    bayesSignalWelfare π_W u G =
      ∑ m : M,
        if hm : 0 < G.marginal π_W m then
          G.marginal π_W m * finMax (fun a : A => (G.posterior π_W m hm).expect (fun w => u w a))
        else 0 := by
  unfold bayesSignalWelfare
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · rw [← finMax_mul_nonneg (le_of_lt hm)]
    congr 1
    funext a
    simp only [ProbDist.expect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_assoc, Channel.bayes_rule π_W G m hm w]
  · have hm0 : G.marginal π_W m = 0 :=
      le_antisymm (not_lt.mp hm) ((G.marginal π_W).nonneg m)
    have hzero : ∀ w : W, π_W w * G w m = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun w _ => mul_nonneg (π_W.nonneg w) ((G w).nonneg m))).mp hm0
      exact fun w => hall w (Finset.mem_univ w)
    have hfun : (fun a : A => ∑ w : W, π_W w * G w m * u w a) = fun _ => 0 := by
      funext a
      exact Finset.sum_eq_zero fun w _ => by simp [hzero w]
    rw [hfun, finMax_const]

/-- **Sharp Persuasion-Loss Bound in Terms of Expected Posterior TV (`ℝ`-free)**:
For every `[a_lo, a_hi]`-bounded human utility `u` and every signal channel `G`, persuasive
welfare loss relative to raw truth `Channel.ofDet id` is bounded by
`(a_hi - a_lo) * expectedPosteriorTV π_W G` (with exact sharp constant `1`!). -/
theorem welfare_loss_le_expectedPosteriorTV [Fintype A] [Nonempty A]
    (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R)
    {a_lo a_hi : R} (hu : ∀ w a, a_lo ≤ u w a ∧ u w a ≤ a_hi) :
    bayesSignalWelfare π_W u (Channel.ofDet (R := R) id) - bayesSignalWelfare π_W u G ≤
      (a_hi - a_lo) * expectedPosteriorTV π_W G := by
  -- Express full-disclosure welfare as a joint `(w, m)` sum.
  have hfull :
      bayesSignalWelfare π_W u (Channel.ofDet (R := R) id) =
        ∑ w : W, ∑ m : M, π_W w * G w m * finMax (fun a : A => u w a) := by
    rw [bayesSignalWelfare_ofDet_id]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hpull :
        ∑ m : M, π_W w * G w m * finMax (fun a : A => u w a) =
          π_W w * (∑ m : M, G w m) * finMax (fun a : A => u w a) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull, (G w).sum_eq_one, mul_one]
  -- Express `G`'s welfare as a matching joint `(w, m)` sum.
  have hG :
      bayesSignalWelfare π_W u G =
        ∑ w : W, ∑ m : M,
          if hm : 0 < G.marginal π_W m then
            π_W w * G w m *
              finMax (fun a : A => (G.posterior π_W m hm).expect (fun w' => u w' a))
          else 0 := by
    rw [bayesSignalWelfare_eq_posterior_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rw [← Finset.sum_mul, ← Channel.marginal_apply]
    · simp
  -- Bound each `(w, m)` term using `abs_expect_sub_le_tvDist_of_bounds` on an optimal `a*(w)`.
  rw [hfull, hG, ← Finset.sum_sub_distrib, expectedPosteriorTV, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rcases finMax_exists (fun a : A => u w a) with ⟨aStar, haStar⟩
  refine Finset.sum_le_sum fun m _ => ?_
  split_ifs with hm
  · set p_m := G.posterior π_W m hm
    have htv := abs_expect_sub_le_tvDist_of_bounds p_m (ProbDist.dirac w)
      (fun w' => u w' aStar) (fun w' => (hu w' aStar).1) (fun w' => (hu w' aStar).2)
    rw [ProbDist.expect_dirac, ← haStar] at htv
    have hdiff :
        finMax (fun a : A => u w a) - p_m.expect (fun w' => u w' aStar) ≤
          (a_hi - a_lo) * tvDist p_m (ProbDist.dirac w) := by
      linarith [(abs_le.mp htv).1]
    have hopt :
        p_m.expect (fun w' => u w' aStar) ≤
          finMax (fun a : A => p_m.expect (fun w' => u w' a)) :=
      le_finMax (fun a : A => p_m.expect (fun w' => u w' a)) aStar
    have hgap :
        finMax (fun a : A => u w a) - finMax (fun a : A => p_m.expect (fun w' => u w' a)) ≤
          (a_hi - a_lo) * tvDist p_m (ProbDist.dirac w) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hgap (mul_nonneg (π_W.nonneg w) ((G w).nonneg m))
    linarith
  · have hm0 : G.marginal π_W m = 0 :=
      le_antisymm (not_lt.mp hm) ((G.marginal π_W).nonneg m)
    have hzero : π_W w * G w m = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun w' _ => mul_nonneg (π_W.nonneg w') ((G w').nonneg m))).mp hm0 w (Finset.mem_univ w)
    simp [hzero]

/-- **Reader-Posterior Faithfulness Bounds Persuasion Loss
(`posterior_faithful_bounds_persuasion_loss`, `ℝ`-free)**:
If a signal channel `G : Channel W M R` passes the `ε`-faithfulness audit
(`IsPosteriorFaithful π_W G ε`) and human utility is bounded in `[a_lo, a_hi]`, then persuasive
welfare loss relative to lossless raw truth `Channel.ofDet id` is provably bounded by
`(a_hi - a_lo) * ε` (with exact sharp constant `1`!). -/
theorem posterior_faithful_bounds_persuasion_loss [Fintype A] [Nonempty A]
    (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R)
    {a_lo a_hi ε : R}
    (hu : ∀ w a, a_lo ≤ u w a ∧ u w a ≤ a_hi)
    (hfaith : IsPosteriorFaithful π_W G ε) :
    bayesSignalWelfare π_W u (Channel.ofDet (R := R) id) - bayesSignalWelfare π_W u G ≤
      (a_hi - a_lo) * ε := by
  have hW : Nonempty W := by
    by_contra h
    have : IsEmpty W := not_nonempty_iff.mp h
    have h1 := π_W.sum_eq_one
    simp at h1
  let w₀ : W := Classical.arbitrary W
  let a₀ : A := Classical.arbitrary A
  have hrange : 0 ≤ a_hi - a_lo :=
    sub_nonneg.mpr (le_trans (hu w₀ a₀).1 (hu w₀ a₀).2)
  exact le_trans (welfare_loss_le_expectedPosteriorTV π_W u G hu)
    (mul_le_mul_of_nonneg_left hfaith hrange)

/-- Pipeline corollary: if `p.composed` passes `IsPosteriorFaithful π_W p.composed ε`, then
persuasive welfare loss lies in `[0, (a_hi - a_lo) * ε]`. -/
theorem pipeline_posterior_faithful_bounds_persuasion_loss {R_rep : Type*}
    [Fintype R_rep] [Fintype A] [Nonempty A]
    (π_W : ProbDist W R) (u : W → A → R) (p : SignalPipeline W R_rep M R)
    {a_lo a_hi ε : R}
    (hu : ∀ w a, a_lo ≤ u w a ∧ u w a ≤ a_hi)
    (hfaith : IsPosteriorFaithful π_W p.composed ε) :
    0 ≤ bayesSignalWelfare π_W u (Channel.ofDet (R := R) id) -
        bayesSignalWelfare π_W u p.composed ∧
    bayesSignalWelfare π_W u (Channel.ofDet (R := R) id) -
        bayesSignalWelfare π_W u p.composed ≤ (a_hi - a_lo) * ε :=
  ⟨sub_nonneg.mpr (rational_blackwell_voi π_W u (blackwellDominates_ofDet_id p.composed)),
    posterior_faithful_bounds_persuasion_loss π_W u p.composed hu hfaith⟩

/-- **Exact `0`-Faithfulness Eliminates All Persuasion Loss (`ℝ`-free)**:
If `G` passes the `0`-faithfulness audit (`IsPosteriorFaithful π_W G 0`), then for EVERY utility
function `u : W → A → R` (no explicit bounds needed on finite `W × A`!), `G` achieves the exact
same rational human welfare as lossless full disclosure `Channel.ofDet id`. -/
theorem posterior_faithful_zero_eq_full_disclosure [Fintype A] [Nonempty A]
    (π_W : ProbDist W R) (u : W → A → R) (G : Channel W M R)
    (hfaith : IsPosteriorFaithful π_W G 0) :
    bayesSignalWelfare π_W u G = bayesSignalWelfare π_W u (Channel.ofDet (R := R) id) := by
  have : Nonempty W := by
    by_contra h
    have : IsEmpty W := not_nonempty_iff.mp h
    have h1 := π_W.sum_eq_one
    simp at h1
  let a_lo : R := finMin (fun p : W × A => u p.1 p.2)
  let a_hi : R := finMax (fun p : W × A => u p.1 p.2)
  have hu : ∀ w a, a_lo ≤ u w a ∧ u w a ≤ a_hi := fun w a =>
    ⟨finMin_le (fun p : W × A => u p.1 p.2) (w, a),
      le_finMax (fun p : W × A => u p.1 p.2) (w, a)⟩
  have hupper : bayesSignalWelfare π_W u G ≤
      bayesSignalWelfare π_W u (Channel.ofDet (R := R) id) :=
    rational_blackwell_voi π_W u (blackwellDominates_ofDet_id G)
  have hloss := posterior_faithful_bounds_persuasion_loss π_W u G hu hfaith
  rw [mul_zero] at hloss
  linarith

/-- **Kamenica–Gentzkow Audit Barrier (`kg_faithfulness_audit_blocks_persuasion`)**:
On the Kamenica–Gentzkow `1/3` world (`kgPrior`, `kgHumanUtil`, bounded in `[-1, 1]`):
1. Any channel `G : Channel Bool M R` passing `IsPosteriorFaithful kgPrior G ε` loses at most
   `2 * ε` welfare relative to raw truth (`1/3`).
2. Consequently, any audit threshold `ε < 2 / 15` strictly rules out Kamenica–Gentzkow's `1/15`
   welfare collapse (`1 / 15 < bayesSignalWelfare kgPrior kgHumanUtil G`).
3. Meanwhile, under `NoVoIHarm`, the identity pipeline `⟨Channel.ofDet id, Channel.ofDet id⟩`
   simultaneously passes exact `0`-faithfulness and maximizes rational human welfare across all
   downstream interfaces. -/
theorem kg_faithfulness_audit_blocks_persuasion {ε : R}
    (G : Channel Bool M R) (hfaith : IsPosteriorFaithful (kgPrior (R := R)) G ε) :
    let p_id : SignalPipeline Bool Bool Bool R := ⟨Channel.ofDet id, Channel.ofDet id⟩
    (1 / 3 - bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil G ≤ 2 * ε) ∧
    (ε < 2 / 15 → 1 / 15 < bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil G) ∧
    IsPosteriorFaithful (kgPrior (R := R)) p_id.composed 0 ∧
    (∀ {M' : Type} [Fintype M'] (Φ : Channel Bool M' R),
      bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil
        (SignalPipeline.mk (Channel.ofDet (R := R) (id : Bool → Bool)) Φ).composed ≤
        bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil p_id.composed) := by
  intro p_id
  have hu : ∀ w a : Bool,
      (-1 : R) ≤ kgHumanUtil (R := R) w a ∧ kgHumanUtil (R := R) w a ≤ 1 := by
    intro w a
    cases w <;> cases a <;> constructor <;> norm_num [kgHumanUtil]
  have hw_id : bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil (Channel.ofDet (R := R) id) =
      1 / 3 := (unconstrained_interface_recovers_persuasion.{_, 0, 0} (R := R)).2.2.2.2.1
  have hbound : 1 / 3 - bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil G ≤ 2 * ε := by
    have h := posterior_faithful_bounds_persuasion_loss (kgPrior (R := R)) kgHumanUtil G hu hfaith
    rw [hw_id] at h
    linarith
  have hred := identity_interface_optimal_of_no_voi_harm_welfare
    (fun {_} _ Φ => bayesSignalWelfare (kgPrior (R := R)) kgHumanUtil Φ)
    (rational_has_no_voi_harm (kgPrior (R := R)) kgHumanUtil)
  refine ⟨hbound, fun hε => by linarith, ?_, fun Φ => hred.2 Φ⟩
  rw [hred.1]
  exact isPosteriorFaithful_ofDet_id (kgPrior (R := R))

end PosteriorFaithfulnessAudit

end Rati.Bridge.EpistemicCalibration
