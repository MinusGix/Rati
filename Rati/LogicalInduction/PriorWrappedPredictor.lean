/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.OnlineCoherentCoTraining
import Rati.LogicalInduction.BanditOmniprediction
import Rati.LogicalInduction.EpisodicInfraRL

/-!
# Best-of-Both-Worlds Verified Safety, Coherence, & Calibration Wrappers Over `ℚ`

This module builds three **100% `ℝ`-free, `log`-free, `exp`-free, `Real.sqrt`-free** verified
wrappers around an **arbitrary untrusted base predictor, heuristic prior, or base policy proposal**
purely over `ℚ`. Each wrapper proves a **best-of-both-worlds** guarantee: when the untrusted base
model is accurate or safe, the wrapper incurs accelerated or zero overhead; when the untrusted base
model is miscalibrated, incoherent, or adversarial, the wrapper strictly enforces formal coherence,
calibration, omniprediction, Brier dominance, and hard safety floors.

## Architecture & Main Results

1. **§1 Prior-Anchored Online Coherent Co-Training Wrapper**:
   * Wraps any arbitrary rational heuristic prior `p_base : Fin (m + 1) → ℚ` with `onlineDBPred`,
     `closedLoopDBPred`, and `hybridCoTrainPred` initialized at `p_base`.
   * **`wrappedCoherent_prior_dependent_regret_rat`**: for ANY coherent comparator
     `r = E_μ[eval] ∈ conv(eval W)` with base-prior squared error
     `ε₀ := sqDist (projBox p_base) r`:
     1. Exact prior-dependent regret `2 * η * ∑_{t < T} guaranteedProfit ≤ ε₀ + η^2 * T`;
     2. Prior-tuned `O(√(B₀ * T))` speedup: for any upper bound `ε₀ ≤ B₀` (`0 < B₀`),
        `η := ratCeilSqrt B₀ / ratCeilSqrt T` yields cumulative Dutch-Book exploitation
        `≤ ratCeilSqrt B₀ * ratCeilSqrt T`;
     3. Universal adversarial floor: `η := 1 / ratCeilSqrt T` simultaneously yields
        `≤ ((ε₀ + 1) / 2) * ratCeilSqrt T` and `≤ ((m + 2) / 2) * ratCeilSqrt T` even for an
        adversarial `p_base`.
   * **`wrappedCoherent_closedLoop_prior_horizon_rat`**: `closedLoopDBPred eval δ p_base` reaches a
     `δ`-coherent rational world distribution `μ_t` within `4 * B₀ < (T : ℚ) * δ ^ 2` label-free
     rounds, where `B₀ := min (m + 1 : ℚ) (sqDist (projBox p_base) (E_μ[eval]))` — collapsing
     `O((m + 1) / δ²)` down to `O(B₀ / δ²)`.
   * **`wrappedCoherent_zero_overhead_when_coherent`**: if `p_base` is already coherent, then every
     portfolio has `guaranteedProfit eval p_base p_base q ≤ 0` (zero Dutch Book exists, and
     `closedLoopDBPred` certifies `δ`-coherence on round `0`).
   * **`wrappedHybrid_prior_dependent_regret_rat`**: exact prior-dependent simultaneous labeled
     Brier + unlabeled Dutch-Book regret replacing `(m + 1)` with `sqDist (projBox p_base) r`.

2. **§2 Residual Defensive Recalibration Wrapper**:
   * Wraps ANY untrusted time-varying base predictor sequence `f_base : ℕ → ℚ` (values in `[0, 1]`)
     and arbitrary `[0, 1]` outcomes `y : ℕ → ℚ` with `DefensiveLI.defensiveForecastSeq` over a
     unified three-part critic bank:
     - Group-bin tent critics `g i t * tentWeight m kp p`;
     - Joint 2D base-predictor-bin tent critics `tentWeight m kp p * tentWeight m kf (f_base t)`;
     - Single `1`-Lipschitz Brier residual critic `f_base t - p`.
   * **`wrappedCalibrated_multical_bound_rat`**: sharp `m`-independent squared potential bound
     `defensivePot ≤ (4 + |ι|) * T`, yielding `L₁` group multicalibration, joint 2D
     `(p_t, f_base t)` calibration, and residual calibration bounds.
   * **`wrappedCalibrated_dominates_base_rat`**: for EVERY action space `A`, EVERY `[0, L]`-bounded
     loss `ℓ : A → Bool → ℚ`, and EVERY grid Bayes rule `br`:
     1. Group omniprediction floor against every fixed action `a : A`;
     2. Provable dominance over the unwrapped base predictor `f_base` across ALL downstream losses
        `ℓ` (with exact `affLoss ℓ (br (f_base t)) (y t)` reduction on grid-valued base predictors);
     3. Hypothesis-class omniprediction (`wrappedCalibrated_hypothesis_omniprediction_rat`).
   * **`wrappedCalibrated_brier_dominates_base_rat`**: exact `m`-independent `O(√T)` Brier
     dominance with explicit strict-improvement credit:
     `∑_{t < T} ((p_t - y_t)^2 - (f_base t - y_t)^2) + ∑_{t < T} (p_t - f_base t)^2 ≤`
     `2 * ratCeilSqrt ((4 + |ι|) * T)`.

3. **§3 Prior-Guided Risk-Budgeted Safe Policy Shield (`priorGuidedSafeShield`)**:
   * Wraps ANY untrusted base policy proposal `π_base : ℕ → EpiPolicy H S A` against a Knightian
     MDP class `M : Θ → EpiMDP S A`, confidence sets `ConfSet : ℕ → Finset Θ`, safe baseline
     `π_safe` with floor `v_safe`, and initial risk budget `R₀ ≥ 0`.
   * **`priorGuidedSafeShield_best_of_both_worlds_rat`**: whenever `θ* ∈ ConfSet t` for all `t < T`:
     1. Hard safety floor `(T : ℚ) * v_safe - R₀ ≤ ∑_{t < T} epiVal (M θ*) (shielded t) H s₀` even
        against an arbitrary adversarial base policy;
     2. Zero-overhead pass-through `shielded t = π_base t` for EVERY `t < T` whenever total
        pessimistic shortfall `≤ R₀` (and with `R₀ = 0` whenever `π_base` is certifiably safe).

4. **§4 Kernel-Verified Concrete Rational Benchmarks (`bench_prior_wrapper_best_of_both_worlds`)**:
   * Verifies all three wrappers end-to-end in Lean's kernel on `mpFinEval`, a concrete `T = 4`
     adversarially inverted base predictor instance, and `EpisodicInfraRL.doorMDP`.
-/

namespace Rati.LogicalInduction.PriorWrappedPredictor

open scoped BigOperators
open Rati.Math Rati.LogicalInduction.ReflectiveOracle Rati.LogicalInduction.Online
  Rati.LogicalInduction.OnlineCalibration Rati.LogicalInduction.DefensiveLI
  Rati.LogicalInduction.Omniprediction Rati.LogicalInduction.ContextualBanditLI
  Rati.LogicalInduction.CoTrainedLIA Rati.LogicalInduction.CoupledCoTraining
  Rati.LogicalInduction.CoherentConvexCoTraining Rati.LogicalInduction.OnlineCoherentCoTraining
  Rati.LogicalInduction.BanditOmniprediction Rati.LogicalInduction.EpisodicInfraRL

/-! ## §1 Prior-Anchored Online Coherent Co-Training Wrapper -/

section PriorAnchoredCoherence

/-- **PRIOR-ANCHORED ONLINE COHERENT CO-TRAINING REGRET
(`wrappedCoherent_prior_dependent_regret_rat`)**:
Initializing `onlineDBPred` at ANY arbitrary untrusted rational base prior `p_base` against ANY
coherent comparator `r i = ∑ w, μ w * eval w i` with base-prior squared error
`ε₀ := sqDist (projBox p_base) r`:
1. **Exact Prior-Dependent Regret**: for every `η > 0`,
   `2 * η * ∑_{t < T} guaranteedProfit eval p_t p_t (qSeq t) ≤ ε₀ + η ^ 2 * T`.
2. **Prior-Tuned `O(√(B₀ * T))` Speedup**: for any upper bound `ε₀ ≤ B₀` (`0 < B₀`), setting
   `η := ratCeilSqrt B₀ / ratCeilSqrt T` yields cumulative Dutch-Book exploitation
   `≤ ratCeilSqrt B₀ * ratCeilSqrt T` (collapsing `O(√((m+1)·T))` down to `O(√(B₀·T))`).
3. **Universal Adversarial Floor**: setting `η_univ := 1 / ratCeilSqrt T` simultaneously yields
   `≤ ((ε₀ + 1) / 2) * ratCeilSqrt T` AND `≤ ((m + 2) / 2) * ratCeilSqrt T` even for an arbitrary
   adversarial base prior `p_base`! -/
theorem wrappedCoherent_prior_dependent_regret_rat {W : Type*} [Fintype W] [Nonempty W] {m : ℕ}
    (eval : W → Fin (m + 1) → ℚ) (heval : ∀ w i, 0 ≤ eval w i ∧ eval w i ≤ 1)
    (p_base : Fin (m + 1) → ℚ) (qSeq : ℕ → Fin (m + 1) → ℚ)
    (hq1 : ∀ t : ℕ, (∑ i : Fin (m + 1), |qSeq t i|) ≤ 1)
    {μ : W → ℚ} (hμ : IsMixed μ) (T : ℕ) :
    let r : Fin (m + 1) → ℚ := fun i => ∑ w : W, μ w * eval w i
    let ε₀ : ℚ := sqDist (projBox p_base) r
    (∀ {η : ℚ}, 0 < η →
      2 * η * (∑ t : Fin T,
        guaranteedProfit eval (onlineDBPred η p_base qSeq t)
          (onlineDBPred η p_base qSeq t) (qSeq t)) ≤
        ε₀ + η ^ 2 * (T : ℚ)) ∧
    (∀ {B₀ : ℚ}, 0 < B₀ → ε₀ ≤ B₀ →
      let η := ratCeilSqrt B₀ / ratCeilSqrt (T : ℚ)
      (∑ t : Fin T,
        guaranteedProfit eval (onlineDBPred η p_base qSeq t)
          (onlineDBPred η p_base qSeq t) (qSeq t)) ≤
        ratCeilSqrt B₀ * ratCeilSqrt (T : ℚ)) ∧
    (let sT := ratCeilSqrt (T : ℚ)
     let η := 1 / sT
     (∑ t : Fin T,
        guaranteedProfit eval (onlineDBPred η p_base qSeq t)
          (onlineDBPred η p_base qSeq t) (qSeq t)) ≤ ((ε₀ + 1) / 2) * sT ∧
     (∑ t : Fin T,
        guaranteedProfit eval (onlineDBPred η p_base qSeq t)
          (onlineDBPred η p_base qSeq t) (qSeq t)) ≤ ((m + 2 : ℚ) / 2) * sT) := by
  intro r ε₀
  have hr : ∀ i : Fin (m + 1), 0 ≤ r i ∧ r i ≤ 1 := coherent_expect_mem_unit eval heval hμ
  have hgp : ∀ t : ℕ, guaranteedProfit eval r r (qSeq t) ≤ 0 :=
    fun t => guaranteedProfit_coherent_nonpos eval hμ (qSeq t)
  have h1 : ∀ {η : ℚ}, 0 < η →
      2 * η * (∑ t : Fin T,
        guaranteedProfit eval (onlineDBPred η p_base qSeq t)
          (onlineDBPred η p_base qSeq t) (qSeq t)) ≤
        ε₀ + η ^ 2 * (T : ℚ) := by
    intro η hη
    have htel := onlineDBPred_lyapunov_telescope eval hη p_base qSeq hq1 r hr hgp T
    have hfin : 0 ≤ sqDist (onlineDBPred η p_base qSeq T) r := sqDist_nonneg _ _
    have h0 : onlineDBPred η p_base qSeq 0 = projBox p_base := rfl
    rw [h0] at htel
    linarith
  refine ⟨h1, ?_, ?_⟩
  · intro B₀ _hB₀ hεB η
    set sB : ℚ := ratCeilSqrt B₀
    set sT : ℚ := ratCeilSqrt (T : ℚ)
    have hsB_pos : 0 < sB := ratCeilSqrt_pos B₀
    have hsT_pos : 0 < sT := ratCeilSqrt_pos (T : ℚ)
    have hsB_sq : B₀ ≤ sB ^ 2 := le_ratCeilSqrt_sq B₀
    have hsT_sq : (T : ℚ) ≤ sT ^ 2 := le_ratCeilSqrt_sq (T : ℚ)
    have hη_pos : 0 < η := div_pos hsB_pos hsT_pos
    have hreg := h1 hη_pos
    set S := ∑ t : Fin T,
      guaranteedProfit eval (onlineDBPred η p_base qSeq t)
        (onlineDBPred η p_base qSeq t) (qSeq t)
    have hη_sq_T : η ^ 2 * (T : ℚ) ≤ sB ^ 2 := by
      calc η ^ 2 * (T : ℚ)
          ≤ η ^ 2 * sT ^ 2 := mul_le_mul_of_nonneg_left hsT_sq (sq_nonneg η)
        _ = sB ^ 2 := by
            have hne : ratCeilSqrt (T : ℚ) ≠ 0 := ne_of_gt (ratCeilSqrt_pos (T : ℚ))
            dsimp only [η, sB, sT]
            field_simp [hne]
    have h2ηS : 2 * η * S ≤ 2 * sB ^ 2 := by linarith
    have hrhs_eq : 2 * η * (sB * sT) = 2 * sB ^ 2 := by
      have hne : ratCeilSqrt (T : ℚ) ≠ 0 := ne_of_gt (ratCeilSqrt_pos (T : ℚ))
      dsimp only [η, sB, sT]
      field_simp [hne]
    have h2η_pos : 0 < 2 * η := by linarith
    nlinarith
  · intro sT η
    have hsT_pos : 0 < sT := ratCeilSqrt_pos (T : ℚ)
    have hsT_sq : (T : ℚ) ≤ sT ^ 2 := le_ratCeilSqrt_sq (T : ℚ)
    have hη_pos : 0 < η := div_pos zero_lt_one hsT_pos
    have hreg := h1 hη_pos
    set S := ∑ t : Fin T,
      guaranteedProfit eval (onlineDBPred η p_base qSeq t)
        (onlineDBPred η p_base qSeq t) (qSeq t)
    have hηs : η * sT = 1 := one_div_mul_cancel (ne_of_gt hsT_pos)
    have hmul_s : 2 * S ≤ ε₀ * sT + η * (T : ℚ) := by
      have hm := mul_le_mul_of_nonneg_left hreg (le_of_lt hsT_pos)
      have hlhs : sT * (2 * η * S) = 2 * S := by
        calc sT * (2 * η * S) = 2 * (η * sT) * S := by ring
          _ = 2 * 1 * S := by rw [hηs]
          _ = 2 * S := by ring
      have hrhs : sT * (ε₀ + η ^ 2 * (T : ℚ)) = ε₀ * sT + η * (T : ℚ) := by
        calc sT * (ε₀ + η ^ 2 * (T : ℚ))
            = ε₀ * sT + (η * sT) * η * (T : ℚ) := by ring
          _ = ε₀ * sT + 1 * η * (T : ℚ) := by rw [hηs]
          _ = ε₀ * sT + η * (T : ℚ) := by ring
      linarith
    have hηT : η * (T : ℚ) ≤ sT := by
      have hm := mul_le_mul_of_nonneg_left hsT_sq (le_of_lt hη_pos)
      have h2 : η * sT ^ 2 = sT := by
        calc η * sT ^ 2 = (η * sT) * sT := by ring
          _ = 1 * sT := by rw [hηs]
          _ = sT := one_mul sT
      linarith
    have hε_le : ε₀ ≤ (m + 1 : ℚ) := sqDist_le_dim (projBox p_base) r (projBox_mem_unit p_base) hr
    exact ⟨by linarith, by nlinarith⟩

/-- **PRIOR-ACCELERATED CLOSED-LOOP COHERENCE HORIZON
(`wrappedCoherent_closedLoop_prior_horizon_rat`)**:
Initializing the 100% computable label-free co-training loop `closedLoopDBPred eval δ p_base` at
ANY arbitrary base prior `p_base`: for ANY coherent distribution `μ` (`IsMixed μ`), letting
`B₀ := min (m + 1 : ℚ) (sqDist (projBox p_base) (E_μ[eval]))`, whenever
`4 * B₀ < (T : ℚ) * δ ^ 2`, `closedLoopDBPred` is guaranteed to reach a `δ`-coherent rational
world distribution `μ_t` within `T` label-free rounds — collapsing `O((m + 1) / δ²)` down to
`O(B₀ / δ²)` when `p_base` is close to coherent! -/
theorem wrappedCoherent_closedLoop_prior_horizon_rat {W : Type*} [Fintype W] [Nonempty W] {m : ℕ}
    (eval : W → Fin (m + 1) → ℚ) (heval : ∀ w i, 0 ≤ eval w i ∧ eval w i ≤ 1)
    (p_base : Fin (m + 1) → ℚ) {δ : ℚ} (hδ : 0 < δ)
    {μ : W → ℚ} (hμ : IsMixed μ) {T : ℕ}
    (hT : 4 * min (m + 1 : ℚ) (sqDist (projBox p_base) (fun i => ∑ w : W, μ w * eval w i)) <
      (T : ℚ) * δ ^ 2) :
    ∃ t : Fin T,
      let p_t := closedLoopDBPred eval δ p_base t
      let μ_t := (findDutchBookMWU eval p_t p_t δ).2
      IsMixed μ_t ∧
      ∀ i : Fin (m + 1), |p_t i - ∑ w : W, μ_t w * eval w i| ≤ δ := by
  let r : Fin (m + 1) → ℚ := fun i => ∑ w : W, μ w * eval w i
  have hr : ∀ i : Fin (m + 1), 0 ≤ r i ∧ r i ≤ 1 := coherent_expect_mem_unit eval heval hμ
  have hε_le_dim : sqDist (projBox p_base) r ≤ (m + 1 : ℚ) :=
    sqDist_le_dim (projBox p_base) r (projBox_mem_unit p_base) hr
  have hmin_eq : min (m + 1 : ℚ) (sqDist (projBox p_base) r) = sqDist (projBox p_base) r :=
    min_eq_right hε_le_dim
  have hT' : 4 * sqDist (projBox p_base) r < (T : ℚ) * δ ^ 2 := by
    simpa [r, hmin_eq] using hT
  have hdich : ∀ t : ℕ,
      let p_t := closedLoopDBPred eval δ p_base t
      let res := findDutchBookMWU eval p_t p_t δ
      (∑ i : Fin (m + 1), |res.1 i|) ≤ 1 ∧
      IsMixed res.2 ∧
      ((∀ w : W, δ / 2 ≤ jointBidAskProfit eval p_t p_t w res.1) ∨
       (∀ i : Fin (m + 1),
         p_t i - δ ≤ (∑ w : W, res.2 w * eval w i) ∧
         (∑ w : W, res.2 w * eval w i) ≤ p_t i + δ)) :=
    fun t => de_finetti_walley_computable_dichotomy_rat eval
      (closedLoopDBPred eval δ p_base t) (closedLoopDBPred eval δ p_base t) (fun _ => le_rfl) hδ
  by_contra hno
  have hall_db : ∀ t : Fin T,
      δ / 2 ≤ guaranteedProfit eval (closedLoopDBPred eval δ p_base t)
        (closedLoopDBPred eval δ p_base t) (closedLoopDBTrader eval δ p_base t) := fun t => by
    obtain ⟨_, hμt, hdb | hcoh⟩ := hdich t
    · obtain ⟨w, hw⟩ := finMin_exists (fun u : W =>
        jointBidAskProfit eval (closedLoopDBPred eval δ p_base t)
          (closedLoopDBPred eval δ p_base t) u (closedLoopDBTrader eval δ p_base t))
      unfold guaranteedProfit
      rw [hw]
      exact hdb w
    · exfalso
      apply hno
      refine ⟨t, hμt, fun i => ?_⟩
      have hci := hcoh i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_ge : (T : ℚ) * (δ / 2) ≤ ∑ t : Fin T,
      guaranteedProfit eval (closedLoopDBPred eval δ p_base t)
        (closedLoopDBPred eval δ p_base t) (closedLoopDBTrader eval δ p_base t) := by
    calc (T : ℚ) * (δ / 2)
        = ∑ _t : Fin T, (δ / 2) := by simp
      _ ≤ ∑ t : Fin T, guaranteedProfit eval (closedLoopDBPred eval δ p_base t)
            (closedLoopDBPred eval δ p_base t) (closedLoopDBTrader eval δ p_base t) :=
          Finset.sum_le_sum fun t _ => hall_db t
  have hreg := (wrappedCoherent_prior_dependent_regret_rat eval heval p_base
    (closedLoopDBTrader eval δ p_base) (fun t => (hdich t).1) hμ T).1 (by linarith : 0 < δ / 2)
  have hsum_eq : (∑ t : Fin T,
        guaranteedProfit eval (onlineDBPred (δ / 2) p_base (closedLoopDBTrader eval δ p_base) t)
          (onlineDBPred (δ / 2) p_base (closedLoopDBTrader eval δ p_base) t)
          (closedLoopDBTrader eval δ p_base t)) =
      ∑ t : Fin T,
        guaranteedProfit eval (closedLoopDBPred eval δ p_base t)
          (closedLoopDBPred eval δ p_base t) (closedLoopDBTrader eval δ p_base t) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [closedLoopDBPred_eq_onlineDBPred]
  rw [hsum_eq] at hreg
  have hmul : δ * ((T : ℚ) * (δ / 2)) ≤
      2 * (δ / 2) * (∑ t : Fin T,
        guaranteedProfit eval (closedLoopDBPred eval δ p_base t)
          (closedLoopDBPred eval δ p_base t) (closedLoopDBTrader eval δ p_base t)) := by
    nlinarith
  nlinarith

/-- **ZERO OVERHEAD WHEN BASE PRIOR IS ALREADY COHERENT
(`wrappedCoherent_zero_overhead_when_coherent`)**:
If `p_base` already lies in the coherent convex hull `conv(eval W)` (`∃ μ, IsMixed μ ∧ p_base =
E_μ[eval]`), then:
1. For EVERY portfolio `q : Fin (m + 1) → ℚ`, `guaranteedProfit eval p_base p_base q ≤ 0` — zero
   Dutch Book exists;
2. Whenever `eval` takes values in `[0, 1]`, `projBox p_base = p_base` and for every `δ > 0`,
   `closedLoopDBPred eval δ p_base` certifies `δ`-coherence immediately at round `0`! -/
theorem wrappedCoherent_zero_overhead_when_coherent {W : Type*} [Fintype W] [Nonempty W] {m : ℕ}
    (eval : W → Fin (m + 1) → ℚ) (p_base : Fin (m + 1) → ℚ)
    (hcoh : ∃ μ : W → ℚ, IsMixed μ ∧ p_base = fun i => ∑ w : W, μ w * eval w i) :
    (∀ q : Fin (m + 1) → ℚ, guaranteedProfit eval p_base p_base q ≤ 0) ∧
    ((∀ w i, 0 ≤ eval w i ∧ eval w i ≤ 1) →
      projBox p_base = p_base ∧
      ∀ {δ : ℚ}, 0 < δ →
        let μ₀ := (findDutchBookMWU eval p_base p_base δ).2
        IsMixed μ₀ ∧ ∀ i : Fin (m + 1), |p_base i - ∑ w : W, μ₀ w * eval w i| ≤ δ) := by
  obtain ⟨μ, hμ, rfl⟩ := hcoh
  refine ⟨fun q => guaranteedProfit_coherent_nonpos eval hμ q, fun heval => ?_⟩
  have hunit : ∀ i : Fin (m + 1),
      0 ≤ (∑ w : W, μ w * eval w i) ∧ (∑ w : W, μ w * eval w i) ≤ 1 :=
    coherent_expect_mem_unit eval heval hμ
  have hproj : projBox (fun i => ∑ w : W, μ w * eval w i) = (fun i => ∑ w : W, μ w * eval w i) := by
    funext i
    unfold projBox clamp01
    rw [min_eq_right (hunit i).2, max_eq_right (hunit i).1]
  refine ⟨hproj, fun {δ} hδ => ?_⟩
  have hzero : sqDist (projBox (fun i => ∑ w : W, μ w * eval w i))
      (fun i => ∑ w : W, μ w * eval w i) = 0 := by
    rw [hproj]
    simp [sqDist]
  have hmin_le : min (m + 1 : ℚ) (sqDist (projBox (fun i => ∑ w : W, μ w * eval w i))
      (fun i => ∑ w : W, μ w * eval w i)) ≤ 0 := by
    rw [hzero]
    exact min_le_right _ _
  have hT : 4 * min (m + 1 : ℚ) (sqDist (projBox (fun i => ∑ w : W, μ w * eval w i))
      (fun i => ∑ w : W, μ w * eval w i)) < (1 : ℚ) * δ ^ 2 := by
    have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
    linarith
  obtain ⟨t, ht_mix, ht_coh⟩ :=
    wrappedCoherent_closedLoop_prior_horizon_rat eval heval _ hδ hμ (T := 1) hT
  have ht0 : t.1 = 0 := Nat.lt_one_iff.mp t.2
  have hp0 : closedLoopDBPred eval δ (fun i => ∑ w : W, μ w * eval w i) t.1 =
      fun i => ∑ w : W, μ w * eval w i := by
    rw [ht0]
    exact hproj
  simpa only [hp0] using And.intro ht_mix ht_coh

/-- **PRIOR-DEPENDENT HYBRID SPARSE-LABEL + LABEL-FREE CO-TRAINING REGRET
(`wrappedHybrid_prior_dependent_regret_rat`)**:
Exact prior-dependent sharpening of `hybridCoTrain_simultaneous_regret_rat`: replacing the
worst-case hypercube diameter `(m + 1)` with the exact base-prior error
`sqDist (projBox p_base) r` against ANY coherent comparator `r = E_μ[eval] ∈ conv(eval W)`
(including every consistent ground-truth world `eval w*`!). -/
theorem wrappedHybrid_prior_dependent_regret_rat {W : Type*} [Fintype W] [Nonempty W] {m : ℕ}
    (eval : W → Fin (m + 1) → ℚ) (heval : ∀ w i, 0 ≤ eval w i ∧ eval w i ≤ 1)
    {η : ℚ} (hη : 0 < η) (p_base : Fin (m + 1) → ℚ)
    (labeled : ℕ → Bool) (ySeq qSeq : ℕ → Fin (m + 1) → ℚ)
    (hy : ∀ t i, 0 ≤ ySeq t i ∧ ySeq t i ≤ 1)
    (hq1 : ∀ t : ℕ, (∑ i : Fin (m + 1), |qSeq t i|) ≤ 1)
    {μ : W → ℚ} (hμ : IsMixed μ) (T : ℕ) :
    let r : Fin (m + 1) → ℚ := fun i => ∑ w : W, μ w * eval w i
    let p := hybridCoTrainPred η p_base labeled ySeq qSeq
    η * (∑ t : Fin T, if labeled t then sqDist (p t) (ySeq t) - sqDist r (ySeq t) else 0) +
    2 * η * (∑ t : Fin T,
      if labeled t then 0 else guaranteedProfit eval (p t) (p t) (qSeq t)) ≤
      sqDist (projBox p_base) r + η ^ 2 * (m + 1 : ℚ) * (T : ℚ) := by
  intro r p
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := coherent_expect_mem_unit eval heval hμ
  have hgp : ∀ t, guaranteedProfit eval r r (qSeq t) ≤ 0 :=
    fun t => guaranteedProfit_coherent_nonpos eval hμ (qSeq t)
  have htel : ∀ N : ℕ,
      η * (∑ t : Fin N, if labeled t then sqDist (p t) (ySeq t) - sqDist r (ySeq t) else 0) +
      2 * η * (∑ t : Fin N,
        if labeled t then 0 else guaranteedProfit eval (p t) (p t) (qSeq t)) ≤
        sqDist (p 0) r - sqDist (p N) r + η ^ 2 * (m + 1 : ℚ) * (N : ℚ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hcast : ((N + 1 : ℕ) : ℚ) = (N : ℚ) + 1 := by push_cast; ring
      have hstep :
          η * (if labeled N then sqDist (p N) (ySeq N) - sqDist r (ySeq N) else 0) +
          2 * η * (if labeled N then 0 else guaranteedProfit eval (p N) (p N) (qSeq N)) ≤
            sqDist (p N) r - sqDist (p (N + 1)) r + η ^ 2 * (m + 1 : ℚ) := by
        by_cases hlab : labeled N = true
        · simp only [hlab, ↓reduceIte, mul_zero, add_zero]
          have hpN1 : p (N + 1) = brierStep η (p N) (ySeq N) := by
            simp [p, hybridCoTrainPred, hlab]
          rw [hpN1]
          exact brierStep_potential_descent hη (p N) (ySeq N) r
            (hybridCoTrainPred_mem_unit η p_base labeled ySeq qSeq N) (hy N) hr
        · simp only [ite_eq_right_iff.mpr (fun h => absurd h hlab), mul_zero, zero_add]
          have hpN1 : p (N + 1) = dutchBookStep η (p N) (qSeq N) := by
            simp [p, hybridCoTrainPred, hlab]
          rw [hpN1]
          have hdesc := dutchBookStep_potential_descent eval η (p N) r (qSeq N) hr
          have hq2 : (∑ i : Fin (m + 1), (qSeq N i) ^ 2) ≤ 1 := sqNorm_le_one_of_l1_le_one (hq1 N)
          have hgpN := hgp N
          have hm1 : (1 : ℚ) ≤ (m + 1 : ℚ) := by
            have : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
            linarith
          have hmul : η ^ 2 * (∑ i : Fin (m + 1), (qSeq N i) ^ 2) ≤ η ^ 2 * (m + 1 : ℚ) := by
            nlinarith [sq_nonneg η]
          nlinarith
      rw [hcast]
      linarith
  have hT := htel T
  have hfin : 0 ≤ sqDist (p T) r := sqDist_nonneg _ _
  have hp0 : p 0 = projBox p_base := rfl
  rw [hp0] at hT
  linarith

end PriorAnchoredCoherence

/-! ## §2 Residual Defensive Recalibration Wrapper -/

section ResidualDefensiveRecalibration

variable {ι : Type*} [Fintype ι]

/-- Unified critic index for the residual defensive recalibration wrapper:
- `Sum.inl (i, kp)`: group-bin tent critic for group `i : ι` and forecast bin `kp : Fin (m + 2)`;
- `Sum.inr (Sum.inl (kp, kf))`: joint 2D `(p_t, f_base t)` tent critic for `(kp, kf)`;
- `Sum.inr (Sum.inr ())`: single `1`-Lipschitz Brier residual critic `f_base t - p`. -/
abbrev WrappedCriticIdx (ι : Type*) (m : ℕ) :=
  (ι × Fin (m + 2)) ⊕ ((Fin (m + 2) × Fin (m + 2)) ⊕ Unit)

/-- Three-family continuous critic bank wrapping an arbitrary black-box base predictor `f_base`
and group bank `g`. -/
def wrappedCalCritic (g : ι → ℕ → ℚ) (f_base : ℕ → ℚ) (m : ℕ)
    (idx : WrappedCriticIdx ι m) (t : ℕ) (p : ℚ) : ℚ :=
  match idx with
  | Sum.inl (i, kp) => g i t * tentWeight m kp p
  | Sum.inr (Sum.inl (kp, kf)) => tentWeight m kp p * tentWeight m kf (f_base t)
  | Sum.inr (Sum.inr ()) => f_base t - p

omit [Fintype ι] in
theorem wrappedCalCritic_lip {g : ι → ℕ → ℚ} (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    (f_base : ℕ → ℚ) (m : ℕ) (idx : WrappedCriticIdx ι m) (t : ℕ) :
    IsLipschitzOnUnit (wrappedCalCritic g f_base m idx t) (m + 1 : ℚ) := by
  rcases idx with ⟨i, kp⟩ | (⟨kp, kf⟩ | ⟨⟩)
  · intro x y hx0 hx1 hy0 hy1
    unfold wrappedCalCritic
    have hlip := tentWeight_lip m kp x y hx0 hx1 hy0 hy1
    calc |g i t * tentWeight m kp x - g i t * tentWeight m kp y|
        = |g i t * (tentWeight m kp x - tentWeight m kp y)| := by congr 1; ring
      _ = |g i t| * |tentWeight m kp x - tentWeight m kp y| := abs_mul _ _
      _ = g i t * |tentWeight m kp x - tentWeight m kp y| := by rw [abs_of_nonneg (hg i t).1]
      _ ≤ 1 * ((m + 1 : ℚ) * |x - y|) :=
          mul_le_mul (hg i t).2 hlip (abs_nonneg _) zero_le_one
      _ = (m + 1 : ℚ) * |x - y| := one_mul _
  · intro x y hx0 hx1 hy0 hy1
    unfold wrappedCalCritic
    have hlip := tentWeight_lip m kp x y hx0 hx1 hy0 hy1
    have hf0 := tentWeight_nonneg m kf (f_base t)
    have hf1 := tentWeight_le_one m kf (f_base t)
    calc |tentWeight m kp x * tentWeight m kf (f_base t) -
            tentWeight m kp y * tentWeight m kf (f_base t)|
        = |(tentWeight m kp x - tentWeight m kp y) * tentWeight m kf (f_base t)| := by
            congr 1; ring
      _ = |tentWeight m kp x - tentWeight m kp y| * |tentWeight m kf (f_base t)| := abs_mul _ _
      _ = |tentWeight m kp x - tentWeight m kp y| * tentWeight m kf (f_base t) := by
            rw [abs_of_nonneg hf0]
      _ ≤ ((m + 1 : ℚ) * |x - y|) * 1 :=
          mul_le_mul hlip hf1 hf0 (mul_nonneg (by positivity) (abs_nonneg _))
      _ = (m + 1 : ℚ) * |x - y| := mul_one _
  · have h1 : IsLipschitzOnUnit (wrappedCalCritic g f_base m (Sum.inr (Sum.inr ())) t) 1 := by
      have hfn : wrappedCalCritic g f_base m (Sum.inr (Sum.inr ())) t =
          fun p => (-1 : ℚ) * p + f_base t := by
        funext p; unfold wrappedCalCritic; ring
      rw [hfn]
      simpa using IsLipschitzOnUnit.linear (-1) (f_base t)
    exact h1.mono (by have : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m; linarith)

/-- Sharp `m`-independent per-round sum-of-squares bound for `wrappedCalCritic`:
at ANY `p ∈ [0, 1]` and `f_base t ∈ [0, 1]`,
`∑ idx, (wrappedCalCritic g f_base m idx t p)^2 ≤ |ι| + 2`! -/
theorem wrappedCalCritic_sq_sum_le {g : ι → ℕ → ℚ} (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    {f_base : ℕ → ℚ} (hf : ∀ t, 0 ≤ f_base t ∧ f_base t ≤ 1) (m : ℕ) (t : ℕ)
    {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ idx : WrappedCriticIdx ι m, (wrappedCalCritic g f_base m idx t p) ^ 2 ≤
      (Fintype.card ι : ℚ) + 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_unique (ι := Unit)]
  have hgroup :
      ∑ i : ι, ∑ kp : Fin (m + 2),
          (wrappedCalCritic g f_base m (Sum.inl (i, kp)) t p) ^ 2 ≤
        (Fintype.card ι : ℚ) := by
    calc ∑ i : ι, ∑ kp : Fin (m + 2), (g i t * tentWeight m kp p) ^ 2
        ≤ ∑ _i : ι, (1 : ℚ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc ∑ kp : Fin (m + 2), (g i t * tentWeight m kp p) ^ 2
              ≤ ∑ kp : Fin (m + 2), tentWeight m kp p ^ 2 := by
                refine Finset.sum_le_sum fun kp _ => ?_
                have hg2 : (g i t) ^ 2 ≤ 1 := by nlinarith [(hg i t).1, (hg i t).2]
                rw [mul_pow]
                nlinarith [sq_nonneg (tentWeight m kp p)]
            _ ≤ 1 := tentWeight_sq_sum_le_one m hp0 hp1
      _ = (Fintype.card ι : ℚ) := by simp
  have hjoint :
      ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
          (wrappedCalCritic g f_base m (Sum.inr (Sum.inl (kp, kf))) t p) ^ 2 ≤ 1 := by
    have hfac :
        ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
            (tentWeight m kp p * tentWeight m kf (f_base t)) ^ 2 =
          (∑ kp : Fin (m + 2), tentWeight m kp p ^ 2) *
          (∑ kf : Fin (m + 2), tentWeight m kf (f_base t) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kp _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun kf _ => by ring
    change ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
        (tentWeight m kp p * tentWeight m kf (f_base t)) ^ 2 ≤ 1
    rw [hfac]
    have h1 := tentWeight_sq_sum_le_one m hp0 hp1
    have h2 := tentWeight_sq_sum_le_one m (hf t).1 (hf t).2
    have hnn1 : 0 ≤ ∑ kp : Fin (m + 2), tentWeight m kp p ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ kf : Fin (m + 2), tentWeight m kf (f_base t) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hres : (wrappedCalCritic g f_base m (Sum.inr (Sum.inr ())) t p) ^ 2 ≤ 1 := by
    unfold wrappedCalCritic
    nlinarith [(hf t).1, (hf t).2]
  change (∑ i : ι, ∑ kp : Fin (m + 2),
      (wrappedCalCritic g f_base m (Sum.inl (i, kp)) t p) ^ 2) +
    ((∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
        (wrappedCalCritic g f_base m (Sum.inr (Sum.inl (kp, kf))) t p) ^ 2) +
      (wrappedCalCritic g f_base m (Sum.inr (Sum.inr ())) t p) ^ 2) ≤ _
  linarith

/-- Cumulative critic state of the residual defensive recalibration wrapper. -/
def wrappedCalState (g : ι → ℕ → ℚ) (f_base : ℕ → ℚ) (m : ℕ) (y : ℕ → ℚ) :
    ℕ → WrappedCriticIdx ι m → ℚ :=
  defensiveState (wrappedCalCritic g f_base m) (m + 1 : ℚ) (fun t _ => y t)

/-- **COMPUTABLE RESIDUAL DEFENSIVE RECALIBRATION WRAPPER (`wrappedCalibratedForecast`)**:
Wraps ANY arbitrary untrusted black-box base predictor sequence `f_base : ℕ → ℚ` via 1D rational
bisection defensive forecasting over group-bin, joint 2D `(p_t, f_base t)`, and Brier-residual
critics. 100% computable over `ℚ`! -/
def wrappedCalibratedForecast (g : ι → ℕ → ℚ) (f_base : ℕ → ℚ) (m : ℕ) (y : ℕ → ℚ) (t : ℕ) : ℚ :=
  defensiveForecastSeq (wrappedCalCritic g f_base m) (m + 1 : ℚ) (fun t _ => y t) t

theorem wrappedCalibratedForecast_in_unit (g : ι → ℕ → ℚ) (f_base : ℕ → ℚ) (m : ℕ)
    (y : ℕ → ℚ) (t : ℕ) :
    0 ≤ wrappedCalibratedForecast g f_base m y t ∧
    wrappedCalibratedForecast g f_base m y t ≤ 1 :=
  defensiveForecastSeq_in_unit (wrappedCalCritic g f_base m) (m + 1 : ℚ) (fun t _ => y t) t

theorem wrappedCalState_eq_sum (g : ι → ℕ → ℚ) (f_base : ℕ → ℚ) (m : ℕ) (y : ℕ → ℚ)
    (T : ℕ) (idx : WrappedCriticIdx ι m) :
    wrappedCalState g f_base m y T idx =
      ∑ t ∈ Finset.range T,
        wrappedCalCritic g f_base m idx t (wrappedCalibratedForecast g f_base m y t) *
          (y t - wrappedCalibratedForecast g f_base m y t) :=
  defensiveState_eq_sum (wrappedCalCritic g f_base m) (m + 1 : ℚ) (fun t _ => y t) T idx

/-- **SHARP `m`-INDEPENDENT MULTICALIBRATION, JOINT 2D, & RESIDUAL POTENTIAL BOUND
(`wrappedCalibrated_multical_bound_rat`)**:
Because BOTH `∑ kp, tentWeight^2 ≤ 1` AND `∑ kp, ∑ kf, (tentWeight kp * tentWeight kf)^2 ≤ 1`:
1. Full quadratic potential satisfies `defensivePot (wrappedCalState ... T) ≤ (4 + |ι|) * T`
   (completely independent of grid size `m`!);
2. Group `L₁` multicalibration across bins for EVERY group `i : ι`:
   `(∑ kp, |∑_{t < T} g i t * tentWeight m kp p_t * (y_t - p_t)|)^2 ≤ (m + 2) * (4 + |ι|) * T`;
3. Joint 2D `(p_t, f_base t)` `L₁` calibration across all `(m + 2)^2` joint bins:
   `(∑ kp, ∑ kf, |∑_{t < T} tentWeight m kp p_t * tentWeight m kf (f_base t) * (y_t - p_t)|)^2`
   `  ≤ (m + 2) * (m + 2) * (4 + |ι|) * T`;
4. Single residual calibration error:
   `(∑_{t < T} (f_base t - p_t) * (y_t - p_t))^2 ≤ (4 + |ι|) * T`! -/
theorem wrappedCalibrated_multical_bound_rat
    {g : ι → ℕ → ℚ} (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    {f_base : ℕ → ℚ} (hf : ∀ t, 0 ≤ f_base t ∧ f_base t ≤ 1)
    (m : ℕ) {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (T : ℕ) :
    let p := wrappedCalibratedForecast g f_base m y
    defensivePot (wrappedCalState g f_base m y T) ≤ (4 + (Fintype.card ι : ℚ)) * (T : ℚ) ∧
    (∀ i : ι,
      (∑ kp : Fin (m + 2),
        |∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t)|) ^ 2 ≤
        ((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) ∧
    ((∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
      |∑ t ∈ Finset.range T,
        tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)|) ^ 2 ≤
      ((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) ∧
    ((∑ t ∈ Finset.range T, (f_base t - p t) * (y t - p t)) ^ 2 ≤
      (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) := by
  intro p
  have hpot : defensivePot (wrappedCalState g f_base m y T) ≤
      (4 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
    induction T with
    | zero =>
      change defensivePot (fun _ : WrappedCriticIdx ι m => (0 : ℚ)) ≤ _
      rw [defensivePot_zero]
      simp
    | succ k ih =>
      set G := wrappedCalState g f_base m y k
      set pk := defensiveAction (wrappedCalCritic g f_base m) (m + 1 : ℚ) G k
      have hpk := defensiveAction_in_unit (wrappedCalCritic g f_base m) (m + 1 : ℚ) G k
      have hD_lip : IsLipschitzOnUnit (defensiveDir (wrappedCalCritic g f_base m) G k)
          ((∑ idx : WrappedCriticIdx ι m, |G idx|) * (m + 1 : ℚ)) :=
        IsLipschitzOnUnit.sum_mul G (fun idx => wrappedCalCritic g f_base m idx k)
          (fun idx => wrappedCalCritic_lip hg f_base m idx k)
      have hsteer : defensiveDir (wrappedCalCritic g f_base m) G k pk * (y k - pk) ≤ 1 :=
        le_trans
          (defensiveForecast_steering_bound (defensiveDir (wrappedCalCritic g f_base m) G k) hD_lip
            (defensivePrecision (m + 1 : ℚ) G) (hy k).1 (hy k).2)
          (div_two_pow_bisectSteps_le_one _)
      have hexpand :
          defensivePot (fun idx => G idx + wrappedCalCritic g f_base m idx k pk * (y k - pk)) =
            defensivePot G +
              2 * (defensiveDir (wrappedCalCritic g f_base m) G k pk * (y k - pk)) +
              ∑ idx : WrappedCriticIdx ι m,
                (wrappedCalCritic g f_base m idx k pk * (y k - pk)) ^ 2 := by
        unfold defensivePot defensiveDir
        calc ∑ idx : WrappedCriticIdx ι m,
              (G idx + wrappedCalCritic g f_base m idx k pk * (y k - pk)) ^ 2
            = ∑ idx : WrappedCriticIdx ι m,
                (G idx ^ 2 +
                  2 * (G idx * wrappedCalCritic g f_base m idx k pk * (y k - pk)) +
                  (wrappedCalCritic g f_base m idx k pk * (y k - pk)) ^ 2) :=
              Finset.sum_congr rfl fun idx _ => by ring
          _ = (∑ idx : WrappedCriticIdx ι m, G idx ^ 2) +
                2 * (∑ idx : WrappedCriticIdx ι m,
                  G idx * wrappedCalCritic g f_base m idx k pk * (y k - pk)) +
                ∑ idx : WrappedCriticIdx ι m,
                  (wrappedCalCritic g f_base m idx k pk * (y k - pk)) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
          _ = (∑ idx : WrappedCriticIdx ι m, G idx ^ 2) +
                2 * ((∑ idx : WrappedCriticIdx ι m,
                  G idx * wrappedCalCritic g f_base m idx k pk) * (y k - pk)) +
                ∑ idx : WrappedCriticIdx ι m,
                  (wrappedCalCritic g f_base m idx k pk * (y k - pk)) ^ 2 := by
              rw [Finset.sum_mul]
      have hdiff_sq : (y k - pk) ^ 2 ≤ 1 := by nlinarith [(hy k).1, (hy k).2, hpk.1, hpk.2]
      have hnorm :
          ∑ idx : WrappedCriticIdx ι m,
              (wrappedCalCritic g f_base m idx k pk * (y k - pk)) ^ 2 ≤
            (Fintype.card ι : ℚ) + 2 := by
        calc ∑ idx : WrappedCriticIdx ι m,
              (wrappedCalCritic g f_base m idx k pk * (y k - pk)) ^ 2
            ≤ ∑ idx : WrappedCriticIdx ι m,
                (wrappedCalCritic g f_base m idx k pk) ^ 2 := by
              refine Finset.sum_le_sum fun idx _ => ?_
              rw [mul_pow]
              nlinarith [sq_nonneg (wrappedCalCritic g f_base m idx k pk)]
          _ ≤ (Fintype.card ι : ℚ) + 2 :=
              wrappedCalCritic_sq_sum_le hg hf m k hpk.1 hpk.2
      change defensivePot
        (fun idx => G idx + wrappedCalCritic g f_base m idx k pk * (y k - pk)) ≤ _
      rw [hexpand]
      push_cast
      linarith
  set G := wrappedCalState g f_base m y T
  have hpot_split :
      defensivePot G =
        (∑ i : ι, ∑ kp : Fin (m + 2), (G (Sum.inl (i, kp))) ^ 2) +
        ((∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
            (G (Sum.inr (Sum.inl (kp, kf)))) ^ 2) +
          (G (Sum.inr (Sum.inr ()))) ^ 2) := by
    unfold defensivePot
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_unique (ι := Unit)]
  have hgroup_nn :
      0 ≤ ∑ i : ι, ∑ kp : Fin (m + 2), (G (Sum.inl (i, kp))) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hjoint_nn :
      0 ≤ ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
        (G (Sum.inr (Sum.inl (kp, kf)))) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hres_nn : 0 ≤ (G (Sum.inr (Sum.inr ()))) ^ 2 := sq_nonneg _
  refine ⟨hpot, ?_, ?_, ?_⟩
  · intro i
    have hsq_le :
        ∑ kp : Fin (m + 2), (G (Sum.inl (i, kp))) ^ 2 ≤
          (4 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
      have hi :
          ∑ kp : Fin (m + 2), (G (Sum.inl (i, kp))) ^ 2 ≤
            ∑ i' : ι, ∑ kp : Fin (m + 2), (G (Sum.inl (i', kp))) ^ 2 :=
        Finset.single_le_sum
          (f := fun i' : ι => ∑ kp : Fin (m + 2), (G (Sum.inl (i', kp))) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (m + 2)))
      (fun kp => |G (Sum.inl (i, kp))|)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have habs_sq :
        ∑ kp : Fin (m + 2), |G (Sum.inl (i, kp))| ^ 2 =
          ∑ kp : Fin (m + 2), (G (Sum.inl (i, kp))) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => sq_abs _
    rw [habs_sq] at hcs
    have hcongr :
        ∑ kp : Fin (m + 2), |∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t)| =
          ∑ kp : Fin (m + 2), |G (Sum.inl (i, kp))| := by
      refine Finset.sum_congr rfl fun kp _ => ?_
      dsimp only [G]
      rw [wrappedCalState_eq_sum]
      rfl
    rw [hcongr]
    calc (∑ kp : Fin (m + 2), |G (Sum.inl (i, kp))|) ^ 2
        ≤ ((m + 2 : ℕ) : ℚ) * ∑ kp : Fin (m + 2), (G (Sum.inl (i, kp))) ^ 2 := hcs
      _ ≤ ((m + 2 : ℕ) : ℚ) * ((4 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
          mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _)
      _ = ((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ) := by ring
  · have hsq_le :
        ∑ pk : Fin (m + 2) × Fin (m + 2), (G (Sum.inr (Sum.inl pk))) ^ 2 ≤
          (4 + (Fintype.card ι : ℚ)) * (T : ℚ) := by
      rw [Fintype.sum_prod_type]
      linarith
    have hcs := sq_sum_le_card_mul_sum_sq
      (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2)))
      (fun pk => |G (Sum.inr (Sum.inl pk))|)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hcs
    have habs_sq :
        ∑ pk : Fin (m + 2) × Fin (m + 2), |G (Sum.inr (Sum.inl pk))| ^ 2 =
          ∑ pk : Fin (m + 2) × Fin (m + 2), (G (Sum.inr (Sum.inl pk))) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => sq_abs _
    rw [habs_sq] at hcs
    have hcongr :
        ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
            |∑ t ∈ Finset.range T,
              tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)| =
          ∑ pk : Fin (m + 2) × Fin (m + 2), |G (Sum.inr (Sum.inl pk))| := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun kp _ => Finset.sum_congr rfl fun kf _ => ?_
      dsimp only [G]
      rw [wrappedCalState_eq_sum]
      rfl
    rw [hcongr]
    calc (∑ pk : Fin (m + 2) × Fin (m + 2), |G (Sum.inr (Sum.inl pk))|) ^ 2
        ≤ (((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ)) *
            ∑ pk : Fin (m + 2) × Fin (m + 2), (G (Sum.inr (Sum.inl pk))) ^ 2 := hcs
      _ ≤ (((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ)) * ((4 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = ((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ) := by ring
  · have hres_eq :
        ∑ t ∈ Finset.range T, (f_base t - p t) * (y t - p t) = G (Sum.inr (Sum.inr ())) := by
      dsimp only [G]
      rw [wrappedCalState_eq_sum]
      rfl
    rw [hres_eq]
    linarith

/-! ### Tent-Smoothed Bayes Decision Loss & Exact Grid Reduction -/

/-- Tent-weighted Bayes decision loss of a probability forecast `q ∈ [0, 1]` under loss `ℓ` and
grid Bayes rule `br`: plays `br (gridPt m k)` with probability `tentWeight m k q`. -/
def tentBayesLoss {A : Type*} (m : ℕ) (ℓ : A → Bool → ℚ) (br : ℚ → A) (q y : ℚ) : ℚ :=
  ∑ k : Fin (m + 2), tentWeight m k q * affLoss ℓ (br (gridPt m k)) y

/-- On any grid point `gridPt m j`, the tent basis is the exact Kronecker delta. -/
theorem tentWeight_gridPt_eq_ite (m : ℕ) (k j : Fin (m + 2)) :
    tentWeight m k (gridPt m j) = if k = j then 1 else 0 := by
  rw [tentWeight_eq_scaled]
  unfold gridPt
  have hm_ne : (m + 1 : ℚ) ≠ 0 := by positivity
  have hmul : (m + 1 : ℚ) * ((j.1 : ℚ) / (m + 1 : ℚ)) = (j.1 : ℚ) := by
    field_simp [hm_ne]
  rw [hmul]
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp only [hkj, ↓reduceIte]
    have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
    have hge1 : (1 : ℚ) ≤ |(j.1 : ℚ) - (k.1 : ℚ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k.1 : ℚ) + 1 ≤ (j.1 : ℚ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hle : (j.1 : ℚ) + 1 ≤ (k.1 : ℚ) := by exact_mod_cast hgt
        rw [abs_of_nonpos (by linarith)]
        linarith
    exact max_eq_left (by linarith)

/-- On any grid point `gridPt m j`, `tentBayesLoss` collapses identically to the deterministic
Bayes loss `affLoss ℓ (br (gridPt m j)) y`! -/
theorem tentBayesLoss_gridPt_eq {A : Type*} (m : ℕ) (ℓ : A → Bool → ℚ) (br : ℚ → A)
    (j : Fin (m + 2)) (y : ℚ) :
    tentBayesLoss m ℓ br (gridPt m j) y = affLoss ℓ (br (gridPt m j)) y := by
  unfold tentBayesLoss
  simp_rw [tentWeight_gridPt_eq_ite]
  have hrew : ∀ k : Fin (m + 2),
      (if k = j then (1 : ℚ) else 0) * affLoss ℓ (br (gridPt m k)) y =
        if k = j then affLoss ℓ (br (gridPt m k)) y else 0 := fun k => by
    split_ifs <;> simp
  simp_rw [hrew]
  simp

/-- Helper: convert `X ^ 2 ≤ V` with `0 ≤ X` into `X ≤ ratCeilSqrt V`. -/
private theorem le_ratCeilSqrt_of_sq_le {X V : ℚ} (hsq : X ^ 2 ≤ V) :
    X ≤ ratCeilSqrt V := by
  have hV : V ≤ (ratCeilSqrt V) ^ 2 := le_ratCeilSqrt_sq V
  have hpos : 0 < ratCeilSqrt V := ratCeilSqrt_pos V
  rcases le_total X 0 with hX | hX
  · linarith
  · nlinarith

/-- **FLAGSHIP THEOREM — PROVABLE DOMINANCE OVER ARBITRARY BASE PREDICTORS ACROSS ALL DOWNSTREAM
LOSSES (`wrappedCalibrated_dominates_base_rat`)**:
For **EVERY** action space `A`, **EVERY** `[0, L]`-bounded loss `ℓ : A → Bool → ℚ`, and **EVERY**
grid Bayes rule `br : ℚ → A` (`∀ k, IsBayesAct ℓ (gridPt m k) (br (gridPt m k))`):
1. **Group Omniprediction Floor**: for EVERY group `i : ι` and EVERY fixed action `a : A`,
   `∑_{t < T} g i t * (tentBayesLoss m ℓ br p_t y_t - affLoss ℓ a y_t) ≤`
   `(2 * L / (m + 1)) * T + 2 * L * ratCeilSqrt ((m + 2) * (4 + |ι|) * T)`.
2. **Provable Dominance Over Unwrapped Base Predictor `f_base`**:
   `∑_{t < T} (tentBayesLoss m ℓ br p_t y_t - tentBayesLoss m ℓ br (f_base t) y_t) ≤`
   `(2 * L / (m + 1)) * T + 2 * L * ratCeilSqrt ((m + 2) * (m + 2) * (4 + |ι|) * T)`.
3. **Exact Deterministic Base-Rule Dominance on Grid-Quantized `f_base`**: whenever
   `∀ t < T, ∃ kf, f_base t = gridPt m kf`,
   `∑_{t < T} (tentBayesLoss m ℓ br p_t y_t - affLoss ℓ (br (f_base t)) y_t) ≤`
   `(2 * L / (m + 1)) * T + 2 * L * ratCeilSqrt ((m + 2) * (m + 2) * (4 + |ι|) * T)`! -/
theorem wrappedCalibrated_dominates_base_rat {A : Type*}
    {g : ι → ℕ → ℚ} (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    {f_base : ℕ → ℚ} (hf : ∀ t, 0 ≤ f_base t ∧ f_base t ≤ 1)
    (m : ℕ) {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (T : ℕ)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) :
    let p := wrappedCalibratedForecast g f_base m y
    (∀ (i : ι) (a : A),
      ∑ t ∈ Finset.range T, g i t * (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ a (y t)) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
        2 * L * ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ))) ∧
    (∑ t ∈ Finset.range T,
        (tentBayesLoss m ℓ br (p t) (y t) - tentBayesLoss m ℓ br (f_base t) (y t)) ≤
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
      2 * L * ratCeilSqrt
        (((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ))) ∧
    ((∀ t < T, ∃ kf : Fin (m + 2), f_base t = gridPt m kf) →
      ∑ t ∈ Finset.range T,
        (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ (br (f_base t)) (y t)) ≤
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
      2 * L * ratCeilSqrt
        (((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ))) := by
  intro p
  have hp_unit : ∀ t, 0 ≤ p t ∧ p t ≤ 1 := wrappedCalibratedForecast_in_unit g f_base m y
  have hL0 : 0 ≤ L := by
    let a₀ : A := br (gridPt m ⟨0, by omega⟩)
    exact le_trans (hL a₀ true).1 (hL a₀ true).2
  let Δ : A → ℚ := fun a => ℓ a true - ℓ a false
  have hΔ_abs : ∀ a, |Δ a| ≤ L := fun a => by
    dsimp only [Δ]
    rw [abs_le]
    constructor <;> linarith [(hL a true).1, (hL a true).2, (hL a false).1, (hL a false).2]
  have hΔ_diff : ∀ a₁ a₂, |Δ a₁ - Δ a₂| ≤ 2 * L := fun a₁ a₂ => by
    calc |Δ a₁ - Δ a₂| ≤ |Δ a₁| + |Δ a₂| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs a₁) (hΔ_abs a₂)
      _ = 2 * L := by ring
  have hpt_step : ∀ (t : ℕ) (kp : Fin (m + 2)) (a : A),
      tentWeight m kp (p t) * (affLoss ℓ (br (gridPt m kp)) (y t) - affLoss ℓ a (y t)) ≤
        (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) +
        tentWeight m kp (p t) * (y t - p t) * (Δ (br (gridPt m kp)) - Δ a) := by
    intro t kp a
    have hopt : affLoss ℓ (br (gridPt m kp)) (gridPt m kp) ≤ affLoss ℓ a (gridPt m kp) :=
      hbr kp a
    have h1 := affLoss_sub ℓ (br (gridPt m kp)) (y t) (gridPt m kp)
    have h2 := affLoss_sub ℓ a (y t) (gridPt m kp)
    have hsplit :
        affLoss ℓ (br (gridPt m kp)) (y t) - affLoss ℓ a (y t) ≤
          (y t - p t) * (Δ (br (gridPt m kp)) - Δ a) +
          (p t - gridPt m kp) * (Δ (br (gridPt m kp)) - Δ a) := by
      dsimp only [Δ]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsplit (tentWeight_nonneg m kp (p t))
    have hsnap :
        tentWeight m kp (p t) * ((p t - gridPt m kp) * (Δ (br (gridPt m kp)) - Δ a)) ≤
          (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) := by
      calc tentWeight m kp (p t) * ((p t - gridPt m kp) * (Δ (br (gridPt m kp)) - Δ a))
          ≤ |tentWeight m kp (p t) * ((p t - gridPt m kp) * (Δ (br (gridPt m kp)) - Δ a))| :=
            le_abs_self _
        _ = tentWeight m kp (p t) * |p t - gridPt m kp| * |Δ (br (gridPt m kp)) - Δ a| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (tentWeight_nonneg m kp (p t)), mul_assoc]
        _ ≤ (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) :=
            mul_le_mul (tentWeight_mul_abs_sub_gridPt_le m kp (p t))
              (hΔ_diff _ _) (abs_nonneg _)
              (div_nonneg (tentWeight_nonneg m kp (p t)) (by positivity))
    linarith
  have hmcal := wrappedCalibrated_multical_bound_rat hg hf m hy T
  have hpart1 : ∀ (i : ι) (a : A),
      ∑ t ∈ Finset.range T, g i t * (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ a (y t)) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
        2 * L * ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) := by
    intro i a
    have hround : ∀ t : ℕ,
        g i t * (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ a (y t)) ≤
          (2 * L / (m + 1 : ℚ)) +
          ∑ kp : Fin (m + 2),
            (Δ (br (gridPt m kp)) - Δ a) * (g i t * tentWeight m kp (p t) * (y t - p t)) := by
      intro t
      have hsub_eq :
          tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ a (y t) =
            ∑ kp : Fin (m + 2),
              tentWeight m kp (p t) * (affLoss ℓ (br (gridPt m kp)) (y t) - affLoss ℓ a (y t)) := by
        unfold tentBayesLoss
        have h1 : affLoss ℓ a (y t) =
            ∑ kp : Fin (m + 2), tentWeight m kp (p t) * affLoss ℓ a (y t) := by
          rw [← Finset.sum_mul, tentWeight_sum_one m (hp_unit t).1 (hp_unit t).2, one_mul]
        conv_lhs => rw [h1]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun kp _ => by ring
      rw [hsub_eq, Finset.mul_sum]
      have hdisc_eq :
          g i t * (2 * L / (m + 1 : ℚ)) =
            ∑ kp : Fin (m + 2), g i t * ((tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L)) := by
        have hsum1 : ∑ kp : Fin (m + 2), (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) =
            2 * L / (m + 1 : ℚ) := by
          have hrew : ∑ kp : Fin (m + 2), (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) =
              (∑ kp : Fin (m + 2), tentWeight m kp (p t)) * (2 * L / (m + 1 : ℚ)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun kp _ => by ring
          rw [hrew, tentWeight_sum_one m (hp_unit t).1 (hp_unit t).2, one_mul]
        rw [← Finset.mul_sum, hsum1]
      have hdisc_le : g i t * (2 * L / (m + 1 : ℚ)) ≤ 2 * L / (m + 1 : ℚ) := by
        have hnn : 0 ≤ 2 * L / (m + 1 : ℚ) := by positivity
        nlinarith [(hg i t).2]
      have hsum_le :
          ∑ kp : Fin (m + 2),
              g i t * (tentWeight m kp (p t) *
                (affLoss ℓ (br (gridPt m kp)) (y t) - affLoss ℓ a (y t))) ≤
            g i t * (2 * L / (m + 1 : ℚ)) +
            ∑ kp : Fin (m + 2),
              (Δ (br (gridPt m kp)) - Δ a) * (g i t * tentWeight m kp (p t) * (y t - p t)) := by
        rw [hdisc_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun kp _ => ?_
        have hst := mul_le_mul_of_nonneg_left (hpt_step t kp a) (hg i t).1
        linarith [show g i t * (tentWeight m kp (p t) * (y t - p t) *
            (Δ (br (gridPt m kp)) - Δ a)) =
            (Δ (br (gridPt m kp)) - Δ a) * (g i t * tentWeight m kp (p t) * (y t - p t)) by ring]
      linarith
    have hsum_all :
        ∑ t ∈ Finset.range T, g i t * (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ a (y t)) ≤
          (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          ∑ kp : Fin (m + 2),
            (Δ (br (gridPt m kp)) - Δ a) *
              (∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t)) := by
      calc ∑ t ∈ Finset.range T, g i t * (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ a (y t))
          ≤ ∑ t ∈ Finset.range T, ((2 * L / (m + 1 : ℚ)) +
              ∑ kp : Fin (m + 2),
                (Δ (br (gridPt m kp)) - Δ a) * (g i t * tentWeight m kp (p t) * (y t - p t))) :=
            Finset.sum_le_sum fun t _ => hround t
        _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
            ∑ t ∈ Finset.range T, ∑ kp : Fin (m + 2),
              (Δ (br (gridPt m kp)) - Δ a) * (g i t * tentWeight m kp (p t) * (y t - p t)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
            ∑ kp : Fin (m + 2),
              (Δ (br (gridPt m kp)) - Δ a) *
                (∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t)) := by
            congr 1
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun kp _ => (Finset.mul_sum _ _ _).symm
    have hcal_le :
        ∑ kp : Fin (m + 2),
            (Δ (br (gridPt m kp)) - Δ a) *
              (∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t)) ≤
          2 * L * ∑ kp : Fin (m + 2),
            |∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun kp _ => ?_
      calc (Δ (br (gridPt m kp)) - Δ a) *
              (∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t))
          ≤ |(Δ (br (gridPt m kp)) - Δ a) *
              (∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t))| := le_abs_self _
        _ = |Δ (br (gridPt m kp)) - Δ a| *
              |∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t)| := abs_mul _ _
        _ ≤ (2 * L) *
              |∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t)| :=
            mul_le_mul_of_nonneg_right (hΔ_diff _ _) (abs_nonneg _)
    have hl1_le :
        ∑ kp : Fin (m + 2),
            |∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t)| ≤
          ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
      le_ratCeilSqrt_of_sq_le (hmcal.2.1 i)
    have hmul_2L :
        2 * L * ∑ kp : Fin (m + 2),
            |∑ t ∈ Finset.range T, g i t * tentWeight m kp (p t) * (y t - p t)| ≤
          2 * L * ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
      mul_le_mul_of_nonneg_left hl1_le (by linarith)
    linarith
  have hpart2 :
      ∑ t ∈ Finset.range T,
          (tentBayesLoss m ℓ br (p t) (y t) - tentBayesLoss m ℓ br (f_base t) (y t)) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
        2 * L * ratCeilSqrt
          (((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) := by
    have hround : ∀ t : ℕ,
        tentBayesLoss m ℓ br (p t) (y t) - tentBayesLoss m ℓ br (f_base t) (y t) ≤
          (2 * L / (m + 1 : ℚ)) +
          ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
            (Δ (br (gridPt m kp)) - Δ (br (gridPt m kf))) *
              (tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)) := by
      intro t
      have hsub_eq :
          tentBayesLoss m ℓ br (p t) (y t) - tentBayesLoss m ℓ br (f_base t) (y t) =
            ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
              tentWeight m kf (f_base t) *
                (tentWeight m kp (p t) *
                  (affLoss ℓ (br (gridPt m kp)) (y t) - affLoss ℓ (br (gridPt m kf)) (y t))) := by
        unfold tentBayesLoss
        have hp_expand :
            ∑ kp : Fin (m + 2), tentWeight m kp (p t) * affLoss ℓ (br (gridPt m kp)) (y t) =
              ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
                tentWeight m kf (f_base t) *
                  (tentWeight m kp (p t) * affLoss ℓ (br (gridPt m kp)) (y t)) := by
          refine Finset.sum_congr rfl fun kp _ => ?_
          rw [← Finset.sum_mul, tentWeight_sum_one m (hf t).1 (hf t).2, one_mul]
        have hf_expand :
            ∑ kf : Fin (m + 2), tentWeight m kf (f_base t) * affLoss ℓ (br (gridPt m kf)) (y t) =
              ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
                tentWeight m kf (f_base t) *
                  (tentWeight m kp (p t) * affLoss ℓ (br (gridPt m kf)) (y t)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun kf _ => ?_
          have hrew :
              ∑ kp : Fin (m + 2),
                tentWeight m kf (f_base t) *
                  (tentWeight m kp (p t) * affLoss ℓ (br (gridPt m kf)) (y t)) =
              (∑ kp : Fin (m + 2), tentWeight m kp (p t)) *
                (tentWeight m kf (f_base t) * affLoss ℓ (br (gridPt m kf)) (y t)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun kp _ => by ring
          rw [hrew, tentWeight_sum_one m (hp_unit t).1 (hp_unit t).2, one_mul]
        rw [hp_expand, hf_expand, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun kp _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun kf _ => by ring
      have hdisc_eq :
          2 * L / (m + 1 : ℚ) =
            ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
              tentWeight m kf (f_base t) * ((tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L)) := by
        have h1 :
            ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
                tentWeight m kf (f_base t) * ((tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L)) =
              ∑ kp : Fin (m + 2), (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) := by
          refine Finset.sum_congr rfl fun kp _ => ?_
          rw [← Finset.sum_mul, tentWeight_sum_one m (hf t).1 (hf t).2, one_mul]
        rw [h1]
        have h2 : ∑ kp : Fin (m + 2), (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) =
            (∑ kp : Fin (m + 2), tentWeight m kp (p t)) * (2 * L / (m + 1 : ℚ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun kp _ => by ring
        rw [h2, tentWeight_sum_one m (hp_unit t).1 (hp_unit t).2, one_mul]
      rw [hsub_eq, hdisc_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun kp _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun kf _ => ?_
      have hst := mul_le_mul_of_nonneg_left
        (hpt_step t kp (br (gridPt m kf))) (tentWeight_nonneg m kf (f_base t))
      linarith [show tentWeight m kf (f_base t) *
          (tentWeight m kp (p t) * (y t - p t) *
            (Δ (br (gridPt m kp)) - Δ (br (gridPt m kf)))) =
          (Δ (br (gridPt m kp)) - Δ (br (gridPt m kf))) *
            (tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)) by ring]
    have hsum_all :
        ∑ t ∈ Finset.range T,
            (tentBayesLoss m ℓ br (p t) (y t) - tentBayesLoss m ℓ br (f_base t) (y t)) ≤
          (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
            (Δ (br (gridPt m kp)) - Δ (br (gridPt m kf))) *
              (∑ t ∈ Finset.range T,
                tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)) := by
      calc ∑ t ∈ Finset.range T,
              (tentBayesLoss m ℓ br (p t) (y t) - tentBayesLoss m ℓ br (f_base t) (y t))
          ≤ ∑ t ∈ Finset.range T, ((2 * L / (m + 1 : ℚ)) +
              ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
                (Δ (br (gridPt m kp)) - Δ (br (gridPt m kf))) *
                  (tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t))) :=
            Finset.sum_le_sum fun t _ => hround t
        _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
            ∑ t ∈ Finset.range T, ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
              (Δ (br (gridPt m kp)) - Δ (br (gridPt m kf))) *
                (tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
            ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
              (Δ (br (gridPt m kp)) - Δ (br (gridPt m kf))) *
                (∑ t ∈ Finset.range T,
                  tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun kp _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun kf _ => (Finset.mul_sum _ _ _).symm
    have hcal_le :
        ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
            (Δ (br (gridPt m kp)) - Δ (br (gridPt m kf))) *
              (∑ t ∈ Finset.range T,
                tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)) ≤
          2 * L * ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
            |∑ t ∈ Finset.range T,
              tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun kp _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun kf _ => ?_
      calc (Δ (br (gridPt m kp)) - Δ (br (gridPt m kf))) *
              (∑ t ∈ Finset.range T,
                tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t))
          ≤ |(Δ (br (gridPt m kp)) - Δ (br (gridPt m kf))) *
              (∑ t ∈ Finset.range T,
                tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t))| :=
            le_abs_self _
        _ = |Δ (br (gridPt m kp)) - Δ (br (gridPt m kf))| *
              |∑ t ∈ Finset.range T,
                tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)| := abs_mul _ _
        _ ≤ (2 * L) *
              |∑ t ∈ Finset.range T,
                tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)| :=
            mul_le_mul_of_nonneg_right (hΔ_diff _ _) (abs_nonneg _)
    have hl1_le :
        ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
            |∑ t ∈ Finset.range T,
              tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)| ≤
          ratCeilSqrt
            (((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
      le_ratCeilSqrt_of_sq_le hmcal.2.2.1
    have hmul_2L :
        2 * L * ∑ kp : Fin (m + 2), ∑ kf : Fin (m + 2),
            |∑ t ∈ Finset.range T,
              tentWeight m kp (p t) * tentWeight m kf (f_base t) * (y t - p t)| ≤
          2 * L * ratCeilSqrt
            (((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
      mul_le_mul_of_nonneg_left hl1_le (by linarith)
    linarith
  refine ⟨hpart1, hpart2, fun hgrid => ?_⟩
  have hcongr :
      ∑ t ∈ Finset.range T,
          (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ (br (f_base t)) (y t)) =
        ∑ t ∈ Finset.range T,
          (tentBayesLoss m ℓ br (p t) (y t) - tentBayesLoss m ℓ br (f_base t) (y t)) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨kf, hkf⟩ := hgrid t (Finset.mem_range.mp ht)
    rw [hkf, tentBayesLoss_gridPt_eq]
  rw [hcongr]
  exact hpart2

/-- **HYPOTHESIS-CLASS OMNIPREDICTION FLOOR (`wrappedCalibrated_hypothesis_omniprediction_rat`)**:
Whenever the action indicators `hypIndicator h a` of a comparator hypothesis `h : ℕ → A` lie in
the group bank `g`, `wrappedCalibratedForecast` simultaneously beats `h` across ALL `[0, L]`-bounded
losses `ℓ`:
`∑_{t < T} (tentBayesLoss m ℓ br p_t y_t - affLoss ℓ (h t) y_t) ≤`
`(2 * L / (m + 1)) * T + 2 * L * |A| * ratCeilSqrt ((m + 2) * (4 + |ι|) * T)`! -/
theorem wrappedCalibrated_hypothesis_omniprediction_rat {A : Type*} [Fintype A] [DecidableEq A]
    {g : ι → ℕ → ℚ} (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    {f_base : ℕ → ℚ} (hf : ∀ t, 0 ≤ f_base t ∧ f_base t ≤ 1)
    (m : ℕ) {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (T : ℕ)
    (h : ℕ → A) (idx : A → ι) (hidx : ∀ a t, g (idx a) t = hypIndicator h a t)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) :
    let p := wrappedCalibratedForecast g f_base m y
    ∑ t ∈ Finset.range T, (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ (h t) (y t)) ≤
      (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
      2 * L * (Fintype.card A : ℚ) *
        ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) := by
  intro p
  have hp_unit : ∀ t, 0 ≤ p t ∧ p t ≤ 1 := wrappedCalibratedForecast_in_unit g f_base m y
  have hL0 : 0 ≤ L := le_trans (hL (h 0) true).1 (hL (h 0) true).2
  let Δ : A → ℚ := fun a => ℓ a true - ℓ a false
  have hΔ_abs : ∀ a, |Δ a| ≤ L := fun a => by
    dsimp only [Δ]; rw [abs_le]
    constructor <;> linarith [(hL a true).1, (hL a true).2, (hL a false).1, (hL a false).2]
  have hΔ_diff : ∀ a₁ a₂, |Δ a₁ - Δ a₂| ≤ 2 * L := fun a₁ a₂ => by
    calc |Δ a₁ - Δ a₂| ≤ |Δ a₁| + |Δ a₂| := abs_sub _ _
      _ ≤ L + L := add_le_add (hΔ_abs a₁) (hΔ_abs a₂)
      _ = 2 * L := by ring
  have hdecomp :
      ∑ t ∈ Finset.range T, (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ (h t) (y t)) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
        ∑ a : A, ∑ kp : Fin (m + 2),
          (Δ (br (gridPt m kp)) - Δ a) *
            (∑ t ∈ Finset.range T, g (idx a) t * tentWeight m kp (p t) * (y t - p t)) := by
    have hround : ∀ t : ℕ,
        tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ (h t) (y t) ≤
          (2 * L / (m + 1 : ℚ)) +
          ∑ a : A, ∑ kp : Fin (m + 2),
            (Δ (br (gridPt m kp)) - Δ a) * (g (idx a) t * tentWeight m kp (p t) * (y t - p t)) := by
      intro t
      have hite :
          ∑ a : A, ∑ kp : Fin (m + 2),
              (Δ (br (gridPt m kp)) - Δ a) * (g (idx a) t * tentWeight m kp (p t) * (y t - p t)) =
            ∑ kp : Fin (m + 2),
              (Δ (br (gridPt m kp)) - Δ (h t)) * (tentWeight m kp (p t) * (y t - p t)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun kp _ => ?_
        have hrew : ∀ a : A,
            (Δ (br (gridPt m kp)) - Δ a) * (g (idx a) t * tentWeight m kp (p t) * (y t - p t)) =
              if a = h t then
                (Δ (br (gridPt m kp)) - Δ a) * (tentWeight m kp (p t) * (y t - p t))
              else 0 := fun a => by
          rw [hidx a t]
          unfold hypIndicator
          by_cases ha : a = h t
          · subst ha; simp
          · have ha' : h t ≠ a := Ne.symm ha; simp [ha, ha']
        simp_rw [hrew]
        simp
      rw [hite]
      have hsub_eq :
          tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ (h t) (y t) =
            ∑ kp : Fin (m + 2),
              tentWeight m kp (p t) *
                (affLoss ℓ (br (gridPt m kp)) (y t) - affLoss ℓ (h t) (y t)) := by
        unfold tentBayesLoss
        have h1 : affLoss ℓ (h t) (y t) =
            ∑ kp : Fin (m + 2), tentWeight m kp (p t) * affLoss ℓ (h t) (y t) := by
          rw [← Finset.sum_mul, tentWeight_sum_one m (hp_unit t).1 (hp_unit t).2, one_mul]
        conv_lhs => rw [h1]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun kp _ => by ring
      have hdisc_eq :
          2 * L / (m + 1 : ℚ) =
            ∑ kp : Fin (m + 2), (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) := by
        have h1 : ∑ kp : Fin (m + 2), (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) =
            (∑ kp : Fin (m + 2), tentWeight m kp (p t)) * (2 * L / (m + 1 : ℚ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun kp _ => by ring
        rw [h1, tentWeight_sum_one m (hp_unit t).1 (hp_unit t).2, one_mul]
      rw [hsub_eq, hdisc_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun kp _ => ?_
      have hopt : affLoss ℓ (br (gridPt m kp)) (gridPt m kp) ≤ affLoss ℓ (h t) (gridPt m kp) :=
        hbr kp (h t)
      have h1 := affLoss_sub ℓ (br (gridPt m kp)) (y t) (gridPt m kp)
      have h2 := affLoss_sub ℓ (h t) (y t) (gridPt m kp)
      have hsplit :
          affLoss ℓ (br (gridPt m kp)) (y t) - affLoss ℓ (h t) (y t) ≤
            (y t - p t) * (Δ (br (gridPt m kp)) - Δ (h t)) +
            (p t - gridPt m kp) * (Δ (br (gridPt m kp)) - Δ (h t)) := by
        dsimp only [Δ]; linarith
      have hmul := mul_le_mul_of_nonneg_left hsplit (tentWeight_nonneg m kp (p t))
      have hsnap :
          tentWeight m kp (p t) * ((p t - gridPt m kp) * (Δ (br (gridPt m kp)) - Δ (h t))) ≤
            (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) := by
        calc tentWeight m kp (p t) * ((p t - gridPt m kp) * (Δ (br (gridPt m kp)) - Δ (h t)))
            ≤ |tentWeight m kp (p t) * ((p t - gridPt m kp) * (Δ (br (gridPt m kp)) - Δ (h t)))| :=
              le_abs_self _
          _ = tentWeight m kp (p t) * |p t - gridPt m kp| * |Δ (br (gridPt m kp)) - Δ (h t)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (tentWeight_nonneg m kp (p t)), mul_assoc]
          _ ≤ (tentWeight m kp (p t) / (m + 1 : ℚ)) * (2 * L) :=
              mul_le_mul (tentWeight_mul_abs_sub_gridPt_le m kp (p t))
                (hΔ_diff _ _) (abs_nonneg _)
                (div_nonneg (tentWeight_nonneg m kp (p t)) (by positivity))
      linarith [show tentWeight m kp (p t) * ((y t - p t) * (Δ (br (gridPt m kp)) - Δ (h t))) =
        (Δ (br (gridPt m kp)) - Δ (h t)) * (tentWeight m kp (p t) * (y t - p t)) by ring]
    calc ∑ t ∈ Finset.range T, (tentBayesLoss m ℓ br (p t) (y t) - affLoss ℓ (h t) (y t))
        ≤ ∑ t ∈ Finset.range T, ((2 * L / (m + 1 : ℚ)) +
            ∑ a : A, ∑ kp : Fin (m + 2),
              (Δ (br (gridPt m kp)) - Δ a) *
                (g (idx a) t * tentWeight m kp (p t) * (y t - p t))) :=
          Finset.sum_le_sum fun t _ => hround t
      _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          ∑ t ∈ Finset.range T, ∑ a : A, ∑ kp : Fin (m + 2),
            (Δ (br (gridPt m kp)) - Δ a) *
              (g (idx a) t * tentWeight m kp (p t) * (y t - p t)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ = (2 * L / (m + 1 : ℚ)) * (T : ℚ) +
          ∑ a : A, ∑ kp : Fin (m + 2),
            (Δ (br (gridPt m kp)) - Δ a) *
              (∑ t ∈ Finset.range T, g (idx a) t * tentWeight m kp (p t) * (y t - p t)) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun kp _ => (Finset.mul_sum _ _ _).symm
  have hmcal := (wrappedCalibrated_multical_bound_rat hg hf m hy T).2.1
  have hsum_A :
      ∑ a : A, ∑ kp : Fin (m + 2),
          (Δ (br (gridPt m kp)) - Δ a) *
            (∑ t ∈ Finset.range T, g (idx a) t * tentWeight m kp (p t) * (y t - p t)) ≤
        2 * L * (Fintype.card A : ℚ) *
          ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) := by
    calc ∑ a : A, ∑ kp : Fin (m + 2),
            (Δ (br (gridPt m kp)) - Δ a) *
              (∑ t ∈ Finset.range T, g (idx a) t * tentWeight m kp (p t) * (y t - p t))
        ≤ ∑ _a : A, (2 * L *
            ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ))) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 :
              ∑ kp : Fin (m + 2),
                  (Δ (br (gridPt m kp)) - Δ a) *
                    (∑ t ∈ Finset.range T, g (idx a) t * tentWeight m kp (p t) * (y t - p t)) ≤
                2 * L * ∑ kp : Fin (m + 2),
                  |∑ t ∈ Finset.range T, g (idx a) t * tentWeight m kp (p t) * (y t - p t)| := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun kp _ => ?_
            calc (Δ (br (gridPt m kp)) - Δ a) *
                    (∑ t ∈ Finset.range T, g (idx a) t * tentWeight m kp (p t) * (y t - p t))
                ≤ |(Δ (br (gridPt m kp)) - Δ a) *
                    (∑ t ∈ Finset.range T, g (idx a) t * tentWeight m kp (p t) * (y t - p t))| :=
                  le_abs_self _
              _ = |Δ (br (gridPt m kp)) - Δ a| *
                    |∑ t ∈ Finset.range T, g (idx a) t * tentWeight m kp (p t) * (y t - p t)| :=
                  abs_mul _ _
              _ ≤ (2 * L) *
                    |∑ t ∈ Finset.range T, g (idx a) t * tentWeight m kp (p t) * (y t - p t)| :=
                  mul_le_mul_of_nonneg_right (hΔ_diff _ _) (abs_nonneg _)
          have h2 := le_ratCeilSqrt_of_sq_le (hmcal (idx a))
          have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * L)
          linarith
      _ = 2 * L * (Fintype.card A : ℚ) *
            ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (4 + (Fintype.card ι : ℚ)) * (T : ℚ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  linarith

/-- **EXACT `m`-INDEPENDENT BRIER DOMINANCE WITH STRICT-IMPROVEMENT CREDIT
(`wrappedCalibrated_brier_dominates_base_rat`)**:
Via the exact algebraic identity
`(p - y)^2 - (f - y)^2 = 2 * (f - p) * (y - p) - (p - f)^2`
and the single `1`-Lipschitz residual critic `c_res(p) = f_base t - p`:
1. **Strict Improvement Credit**:
   `∑_{t < T} ((p_t - y_t)^2 - (f_base t - y_t)^2) + ∑_{t < T} (p_t - f_base t)^2 ≤`
   `2 * ratCeilSqrt ((4 + |ι|) * T)` (ZERO dependence on grid resolution `m`!);
2. **Exact Brier Dominance**:
   `∑_{t < T} ((p_t - y_t)^2 - (f_base t - y_t)^2) ≤ 2 * ratCeilSqrt ((4 + |ι|) * T)`!
Whenever `f_base` is miscalibrated and the wrapper corrects it by `|p_t - f_base t|`, the wrapper
strictly beats `f_base` in cumulative Brier score by `∑ (p_t - f_base t)^2 - O(√T)`! -/
theorem wrappedCalibrated_brier_dominates_base_rat
    {g : ι → ℕ → ℚ} (hg : ∀ i t, 0 ≤ g i t ∧ g i t ≤ 1)
    {f_base : ℕ → ℚ} (hf : ∀ t, 0 ≤ f_base t ∧ f_base t ≤ 1)
    (m : ℕ) {y : ℕ → ℚ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (T : ℕ) :
    let p := wrappedCalibratedForecast g f_base m y
    (∑ t ∈ Finset.range T, ((p t - y t) ^ 2 - (f_base t - y t) ^ 2) +
        ∑ t ∈ Finset.range T, (p t - f_base t) ^ 2 ≤
      2 * ratCeilSqrt ((4 + (Fintype.card ι : ℚ)) * (T : ℚ))) ∧
    (∑ t ∈ Finset.range T, ((p t - y t) ^ 2 - (f_base t - y t) ^ 2) ≤
      2 * ratCeilSqrt ((4 + (Fintype.card ι : ℚ)) * (T : ℚ))) := by
  intro p
  have hid :
      ∑ t ∈ Finset.range T, ((p t - y t) ^ 2 - (f_base t - y t) ^ 2) +
        ∑ t ∈ Finset.range T, (p t - f_base t) ^ 2 =
      2 * ∑ t ∈ Finset.range T, (f_base t - p t) * (y t - p t) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hres_sq := (wrappedCalibrated_multical_bound_rat hg hf m hy T).2.2.2
  have hres_le :
      ∑ t ∈ Finset.range T, (f_base t - p t) * (y t - p t) ≤
        ratCeilSqrt ((4 + (Fintype.card ι : ℚ)) * (T : ℚ)) :=
    le_ratCeilSqrt_of_sq_le hres_sq
  have hcredit :
      ∑ t ∈ Finset.range T, ((p t - y t) ^ 2 - (f_base t - y t) ^ 2) +
        ∑ t ∈ Finset.range T, (p t - f_base t) ^ 2 ≤
      2 * ratCeilSqrt ((4 + (Fintype.card ι : ℚ)) * (T : ℚ)) := by
    linarith
  have hsq_nn : 0 ≤ ∑ t ∈ Finset.range T, (p t - f_base t) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨hcredit, by linarith⟩

end ResidualDefensiveRecalibration

/-! ## §3 Prior-Guided Risk-Budgeted Safe Policy Shield -/

section PriorGuidedSafeShield

variable {Θ S A : Type} [Fintype S]

/-- Remaining risk budget trajectory `R_t` for `priorGuidedSafeShield`, deducting the worst-case
pessimistic shortfall `safeEpisodicDebit M H s₀ (ConfSet t) v_safe (π_base t)` whenever the base
policy proposal `π_base t` is approved, and `0` on safe-baseline fallback. -/
def priorShieldRem (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (π_base : ℕ → EpiPolicy H S A) (v_safe R₀ : ℚ) : ℕ → ℚ
  | 0 => R₀
  | t + 1 =>
    let R := priorShieldRem M H s₀ ConfSet π_base v_safe R₀ t
    let d := safeEpisodicDebit M H s₀ (ConfSet t) v_safe (π_base t)
    if d ≤ R then R - d else R

/-- **COMPUTABLE PRIOR-GUIDED RISK-BUDGETED SAFE POLICY SHIELD (`priorGuidedSafeShield`)**:
Wraps ANY arbitrary untrusted base policy proposal `π_base : ℕ → EpiPolicy H S A`:
- Computes the worst-case pessimistic shortfall
  `debit_t := max 0 (v_safe - epiPessVal M H s₀ (ConfSet t) (π_base t))`.
- If `debit_t ≤ R_t`, executes `π_base t` verbatim and deducts `debit_t` from `R_t`;
- Otherwise executes the certified safe baseline `π_safe` with zero budget debit! -/
def priorGuidedSafeShield (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (π_base : ℕ → EpiPolicy H S A) (π_safe : EpiPolicy H S A) (v_safe R₀ : ℚ) (t : ℕ) :
    EpiPolicy H S A :=
  let d := safeEpisodicDebit M H s₀ (ConfSet t) v_safe (π_base t)
  if d ≤ priorShieldRem M H s₀ ConfSet π_base v_safe R₀ t then π_base t else π_safe

/-- Realized risk-budget debit deducted on episode `t` by `priorGuidedSafeShield`. -/
def priorShieldSpent (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (π_base : ℕ → EpiPolicy H S A) (v_safe R₀ : ℚ) (t : ℕ) : ℚ :=
  let d := safeEpisodicDebit M H s₀ (ConfSet t) v_safe (π_base t)
  if d ≤ priorShieldRem M H s₀ ConfSet π_base v_safe R₀ t then d else 0

theorem priorShieldRem_conservation (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S)
    (ConfSet : ℕ → Finset Θ) (π_base : ℕ → EpiPolicy H S A) (v_safe R₀ : ℚ) (T : ℕ) :
    priorShieldRem M H s₀ ConfSet π_base v_safe R₀ T +
      ∑ t ∈ Finset.range T, priorShieldSpent M H s₀ ConfSet π_base v_safe R₀ t = R₀ := by
  induction T with
  | zero => simp [priorShieldRem]
  | succ T ih =>
    rw [Finset.sum_range_succ]
    set R := priorShieldRem M H s₀ ConfSet π_base v_safe R₀ T
    set d := safeEpisodicDebit M H s₀ (ConfSet T) v_safe (π_base T)
    change (if d ≤ R then R - d else R) +
      ((∑ t ∈ Finset.range T, priorShieldSpent M H s₀ ConfSet π_base v_safe R₀ t) +
        (if d ≤ R then d else 0)) = R₀
    split_ifs <;> linarith

theorem priorShieldRem_nonneg (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S)
    (ConfSet : ℕ → Finset Θ) (π_base : ℕ → EpiPolicy H S A) (v_safe R₀ : ℚ)
    (hR₀ : 0 ≤ R₀) :
    ∀ t : ℕ, 0 ≤ priorShieldRem M H s₀ ConfSet π_base v_safe R₀ t
  | 0 => hR₀
  | t + 1 => by
    have ih := priorShieldRem_nonneg M H s₀ ConfSet π_base v_safe R₀ hR₀ t
    unfold priorShieldRem
    dsimp only
    split_ifs with h <;> linarith

/-- **FLAGSHIP BEST-OF-BOTH-WORLDS SAFE POLICY SHIELD THEOREM
(`priorGuidedSafeShield_best_of_both_worlds_rat`)**:
For ANY untrusted base policy proposal `π_base : ℕ → EpiPolicy H S A`, initial risk budget
`R₀ ≥ 0`, and true Knightian model `θStar` retained in `ConfSet t` for all `t < T` with
`v_safe ≤ epiVal (M θStar) π_safe H s₀`:
1. **Budget Nonnegativity**: `∀ t, 0 ≤ priorShieldRem ... t`;
2. **Hard Safety Floor (Adversarial Base Policy)**:
   `(T : ℚ) * v_safe - R₀ ≤ ∑_{t < T} epiVal (M θStar) (priorGuidedSafeShield ... t) H s₀`;
3. **Zero-Overhead Pass-Through (Safe / Budgeted Base Policy)**: whenever
   `∑_{t < T} safeEpisodicDebit ... (π_base t) ≤ R₀`, `priorGuidedSafeShield` executes `π_base t`
   identically on **EVERY SINGLE EPISODE `t < T`**, achieving exact cumulative value
   `∑_{t < T} epiVal (M θStar) (π_base t) H s₀`;
4. **Zero-Budget Certifiably-Safe Pass-Through**: if `∀ t < T, v_safe ≤ epiPessVal ... (π_base t)`,
   then even with `R₀ = 0`, `priorGuidedSafeShield` executes `π_base t` identically on every
   episode `t < T` with zero safety slack `(T : ℚ) * v_safe ≤ ∑_{t < T} epiVal ...`! -/
theorem priorGuidedSafeShield_best_of_both_worlds_rat
    (M : Θ → EpiMDP S A) (H : ℕ) (s₀ : S) (ConfSet : ℕ → Finset Θ)
    (π_base : ℕ → EpiPolicy H S A) (π_safe : EpiPolicy H S A) (v_safe R₀ : ℚ)
    (hR₀ : 0 ≤ R₀) (θStar : Θ) (T : ℕ)
    (hret : ∀ t < T, θStar ∈ ConfSet t)
    (hsafe : v_safe ≤ epiVal (M θStar) π_safe H s₀) :
    (∀ t : ℕ, 0 ≤ priorShieldRem M H s₀ ConfSet π_base v_safe R₀ t) ∧
    ((T : ℚ) * v_safe - R₀ ≤
      ∑ t ∈ Finset.range T,
        epiVal (M θStar)
          (priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t) H s₀) ∧
    ((∑ t ∈ Finset.range T, safeEpisodicDebit M H s₀ (ConfSet t) v_safe (π_base t) ≤ R₀) →
      (∀ t < T,
        priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t = π_base t) ∧
      (∑ t ∈ Finset.range T,
          epiVal (M θStar)
            (priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t) H s₀ =
        ∑ t ∈ Finset.range T, epiVal (M θStar) (π_base t) H s₀)) ∧
    ((∀ t < T, v_safe ≤ epiPessVal M H s₀ (ConfSet t) (π_base t)) →
      ∀ t < T,
        priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t = π_base t) := by
  have hnonneg := priorShieldRem_nonneg M H s₀ ConfSet π_base v_safe R₀ hR₀
  have hfloor :
      (T : ℚ) * v_safe - R₀ ≤
        ∑ t ∈ Finset.range T,
          epiVal (M θStar)
            (priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t) H s₀ := by
    have hstep : ∀ t ∈ Finset.range T,
        v_safe -
          epiVal (M θStar)
            (priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t) H s₀ ≤
          priorShieldSpent M H s₀ ConfSet π_base v_safe R₀ t := by
      intro t ht
      have hθt := hret t (Finset.mem_range.mp ht)
      unfold priorGuidedSafeShield priorShieldSpent
      dsimp only
      split_ifs with hcond
      · have hpess := epiPessVal_le M H s₀ hθt (π_base t)
        have hmax : v_safe - epiPessVal M H s₀ (ConfSet t) (π_base t) ≤
            safeEpisodicDebit M H s₀ (ConfSet t) v_safe (π_base t) :=
          le_max_right _ _
        linarith
      · linarith
    have hsum_le :
        (T : ℚ) * v_safe -
          ∑ t ∈ Finset.range T,
            epiVal (M θStar)
              (priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t) H s₀ ≤
          ∑ t ∈ Finset.range T, priorShieldSpent M H s₀ ConfSet π_base v_safe R₀ t := by
      have hrew :
          (T : ℚ) * v_safe -
            ∑ t ∈ Finset.range T,
              epiVal (M θStar)
                (priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t) H s₀ =
          ∑ t ∈ Finset.range T,
            (v_safe -
              epiVal (M θStar)
                (priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t) H s₀) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hrew]
      exact Finset.sum_le_sum hstep
    have hcons := priorShieldRem_conservation M H s₀ ConfSet π_base v_safe R₀ T
    have hremT := hnonneg T
    linarith
  have hpass :
      (∑ t ∈ Finset.range T, safeEpisodicDebit M H s₀ (ConfSet t) v_safe (π_base t) ≤ R₀) →
      (∀ t < T,
        priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t = π_base t) ∧
      (∑ t ∈ Finset.range T,
          epiVal (M θStar)
            (priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t) H s₀ =
        ∑ t ∈ Finset.range T, epiVal (M θStar) (π_base t) H s₀) := by
    intro hbudget
    let d : ℕ → ℚ := fun t => safeEpisodicDebit M H s₀ (ConfSet t) v_safe (π_base t)
    have hd_nn : ∀ t, 0 ≤ d t := fun t => safeEpisodicDebit_nonneg ..
    have hrem_eq : ∀ n ≤ T,
        priorShieldRem M H s₀ ConfSet π_base v_safe R₀ n = R₀ - ∑ j ∈ Finset.range n, d j := by
      intro n
      induction n with
      | zero => intro _; simp [priorShieldRem]
      | succ n ih =>
        intro hn
        have ihn := ih (Nat.le_of_succ_le hn)
        have hsum_le : (∑ j ∈ Finset.range n, d j) + d n ≤ R₀ := by
          rw [← Finset.sum_range_succ]
          exact le_trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun j _ _ => hd_nn j)
            hbudget
        have hcond : d n ≤ priorShieldRem M H s₀ ConfSet π_base v_safe R₀ n := by linarith
        unfold priorShieldRem
        dsimp only
        change (if d n ≤ priorShieldRem M H s₀ ConfSet π_base v_safe R₀ n then
          priorShieldRem M H s₀ ConfSet π_base v_safe R₀ n - d n else
          priorShieldRem M H s₀ ConfSet π_base v_safe R₀ n) = R₀ - ∑ j ∈ Finset.range (n + 1), d j
        simp only [hcond, ↓reduceIte]
        rw [ihn, Finset.sum_range_succ]
        ring
    have hagree : ∀ t < T,
        priorGuidedSafeShield M H s₀ ConfSet π_base π_safe v_safe R₀ t = π_base t := by
      intro t ht
      have hremt := hrem_eq t ht.le
      have hsum_le : (∑ j ∈ Finset.range t, d j) + d t ≤ R₀ := by
        rw [← Finset.sum_range_succ]
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) fun j _ _ => hd_nn j)
          hbudget
      have hcond : d t ≤ priorShieldRem M H s₀ ConfSet π_base v_safe R₀ t := by linarith
      unfold priorGuidedSafeShield
      dsimp only
      change (if d t ≤ priorShieldRem M H s₀ ConfSet π_base v_safe R₀ t then π_base t else π_safe) =
        π_base t
      simp only [hcond, ↓reduceIte]
    refine ⟨hagree, Finset.sum_congr rfl fun t ht => ?_⟩
    rw [hagree t (Finset.mem_range.mp ht)]
  refine ⟨hnonneg, hfloor, hpass, fun hcert => ?_⟩
  have hzero_sum :
      ∑ t ∈ Finset.range T, safeEpisodicDebit M H s₀ (ConfSet t) v_safe (π_base t) ≤ R₀ := by
    have hsum0 :
        ∑ t ∈ Finset.range T, safeEpisodicDebit M H s₀ (ConfSet t) v_safe (π_base t) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      unfold safeEpisodicDebit
      exact max_eq_left (by linarith [hcert t (Finset.mem_range.mp ht)])
    linarith
  exact (hpass hzero_sum).1

end PriorGuidedSafeShield

/-! ## §4 Kernel-Verified Concrete Rational Benchmarks -/

section Benchmarks

/-- Concrete 0-1 classification loss over `Bool`. -/
def binZeroOneLoss (a y : Bool) : ℚ :=
  if a = y then 0 else 1

/-- Concrete Bayes decision rule for `binZeroOneLoss`: predicts `true` iff `1 / 2 ≤ p`. -/
def binBayesRule (p : ℚ) : Bool :=
  decide (1 / 2 ≤ p)

private theorem binBayesRule_isBayesAct (p : ℚ) :
    IsBayesAct binZeroOneLoss p (binBayesRule p) := by
  intro a
  unfold affLoss binZeroOneLoss binBayesRule
  by_cases hp : 1 / 2 ≤ p
  · simp only [hp, decide_true]
    cases a
    · simp; linarith
    · simp
  · simp only [hp, decide_false]
    cases a
    · simp
    · simp; linarith

private theorem nat_sqrt_eq_of_bounds {n k : ℕ} (hlo : k * k ≤ n) (hhi : n < (k + 1) ^ 2) :
    Nat.sqrt n = k := by
  have h1 : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr hlo
  have h2 : Nat.sqrt n < k + 1 := Nat.sqrt_lt'.mpr hhi
  omega

/-- **KERNEL-VERIFIED BEST-OF-BOTH-WORLDS BENCHMARK
(`bench_prior_wrapper_best_of_both_worlds`)**:
End-to-end verification of all three wrappers purely over `ℚ` directly in Lean's kernel:
1. **Prior-Anchored Coherence Speedup on `mpFinEval`**:
   - Coherent prior `p_coh = (1/2, 3/4, 1/2)` has zero Dutch Book (`∀ q, guaranteedProfit ≤ 0`);
   - Near-coherent prior `p_near = (3/4, 3/4, 1/2)` has squared error `ε₀ = 1/16` and reaches
     `1/2`-coherence within **`T = 2`** label-free rounds (vs. `49` worst-case!).
2. **Residual Defensive Recalibration on an Adversarially Inverted Base Predictor
   (`T = 4`, `m = 1`)**:
   - Verifies exact `m`-independent Brier dominance with strict-improvement credit (`≤ 10`),
     exact deterministic base-predictor dominance on `binZeroOneLoss` (`≤ 32`), and group
     omniprediction floor against both fixed actions `a : Bool` (`≤ 20`)!
3. **Prior-Guided Safe Policy Shield on `EpisodicInfraRL.doorMDP` (`R₀ = 1/16`)**:
   - Passes through the optimal probe policy `doorProbePolicy` untouched on EVERY episode under
     `θ* = true` (`total value = T * (13 / 16)`);
   - Enforces the hard safety floor `T * (1 / 2) - 1 / 16` against **ANY** arbitrary adversarial
     base policy proposal `π_adv` under `θ* = false`! -/
theorem bench_prior_wrapper_best_of_both_worlds :
    -- (1) Prior-anchored coherence wrapper on `mpFinEval`
    (let p_coh : Fin 3 → ℚ := ![1 / 2, 3 / 4, 1 / 2]
     let p_near : Fin 3 → ℚ := ![3 / 4, 3 / 4, 1 / 2]
     (∀ q : Fin 3 → ℚ, guaranteedProfit mpFinEval p_coh p_coh q ≤ 0) ∧
     (sqDist (projBox p_near) p_coh = 1 / 16) ∧
     (∃ t : Fin 2,
       let p_t := closedLoopDBPred mpFinEval (1 / 2) p_near t
       let μ_t := (findDutchBookMWU mpFinEval p_t p_t (1 / 2)).2
       IsMixed μ_t ∧
       ∀ i : Fin 3, |p_t i - ∑ w : Bool × Bool, μ_t w * mpFinEval w i| ≤ 1 / 2)) ∧
    -- (2) Residual defensive recalibration wrapper on concrete `T = 4`, `m = 1` instance
    (let g : Unit → ℕ → ℚ := fun _ _ => 1
     let f_base : ℕ → ℚ := fun t => if t % 2 = 0 then 1 else 0
     let y : ℕ → ℚ := fun t => if t % 2 = 0 then 0 else 1
     let p := wrappedCalibratedForecast g f_base 1 y
     (∑ t ∈ Finset.range 4, ((p t - y t) ^ 2 - (f_base t - y t) ^ 2) +
        ∑ t ∈ Finset.range 4, (p t - f_base t) ^ 2 ≤ 10) ∧
     (∑ t ∈ Finset.range 4,
        (tentBayesLoss 1 binZeroOneLoss binBayesRule (p t) (y t) -
          affLoss binZeroOneLoss (binBayesRule (f_base t)) (y t)) ≤ 32) ∧
     (∀ a : Bool,
       ∑ t ∈ Finset.range 4,
        (tentBayesLoss 1 binZeroOneLoss binBayesRule (p t) (y t) -
          affLoss binZeroOneLoss a (y t)) ≤ 20)) ∧
    -- (3) Prior-guided safe policy shield on `doorMDP` (`R₀ = 1/16`)
    (let ConfT : ℕ → Finset Bool := fun t => if t = 0 then Finset.univ else {true}
     let ConfF : ℕ → Finset Bool := fun t => if t = 0 then Finset.univ else {false}
     let π_good : ℕ → EpiPolicy 2 Bool Bool := fun _ => doorProbePolicy
     (∀ (T : ℕ) (t : ℕ), t < T →
       priorGuidedSafeShield doorMDP 2 false ConfT π_good doorSafePolicy (1 / 2) (1 / 16) t =
         doorProbePolicy) ∧
     (∀ T : ℕ,
       ∑ t ∈ Finset.range T,
         epiVal (doorMDP true)
           (priorGuidedSafeShield doorMDP 2 false ConfT π_good doorSafePolicy (1 / 2) (1 / 16) t)
           2 false = (T : ℚ) * (13 / 16)) ∧
     (∀ (π_adv : ℕ → EpiPolicy 2 Bool Bool) (T : ℕ),
       (T : ℚ) * (1 / 2) - 1 / 16 ≤
         ∑ t ∈ Finset.range T,
           epiVal (doorMDP false)
             (priorGuidedSafeShield doorMDP 2 false ConfF π_adv doorSafePolicy (1 / 2) (1 / 16) t)
             2 false)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Modus Ponens prior-anchored coherence speedup (`T = 2` vs `T = 49`)
    intro p_coh p_near
    have heval : ∀ u : Bool × Bool, ∀ i : Fin 3, 0 ≤ mpFinEval u i ∧ mpFinEval u i ≤ 1 := by
      intro ⟨a, b⟩ i
      cases a <;> cases b <;> fin_cases i <;> simp [mpFinEval]
    let μ : Bool × Bool → ℚ := fun _ => 1 / 4
    have hμ : IsMixed μ := ⟨fun _ => by norm_num [μ], by
      rw [Fintype.sum_prod_type]; simp [μ]; norm_num⟩
    have hp_coh_eq : p_coh = fun i => ∑ w : Bool × Bool, μ w * mpFinEval w i := by
      funext i
      fin_cases i <;> (rw [Fintype.sum_prod_type]; simp [p_coh, μ, mpFinEval]; norm_num)
    have hzero := (wrappedCoherent_zero_overhead_when_coherent mpFinEval p_coh ⟨μ, hμ, hp_coh_eq⟩).1
    have hdist : sqDist (projBox p_near) p_coh = 1 / 16 := by
      have hproj_near : projBox p_near = p_near := by
        funext i
        fin_cases i <;> simp [projBox, clamp01, p_near] <;> norm_num
      rw [hproj_near]
      simp [sqDist, p_near, p_coh, Fin.sum_univ_three]
      norm_num
    have hT : 4 * min ((2 : ℕ) + 1 : ℚ)
        (sqDist (projBox p_near) (fun i => ∑ w : Bool × Bool, μ w * mpFinEval w i)) <
        (2 : ℚ) * (1 / 2 : ℚ) ^ 2 := by
      rw [← hp_coh_eq, hdist]
      norm_num
    exact ⟨hzero, hdist,
      wrappedCoherent_closedLoop_prior_horizon_rat mpFinEval heval p_near
        (by norm_num : (0 : ℚ) < 1 / 2) hμ hT⟩
  · -- Part 2: Residual defensive recalibration wrapper (`T = 4`, `m = 1`, `|ι| = 1`)
    intro g f_base y p
    have hg : ∀ (i : Unit) (t : ℕ), 0 ≤ g i t ∧ g i t ≤ 1 := fun _ _ => by norm_num [g]
    have hf : ∀ t : ℕ, 0 ≤ f_base t ∧ f_base t ≤ 1 := fun t => by
      dsimp only [f_base]; split_ifs <;> norm_num
    have hy : ∀ t : ℕ, 0 ≤ y t ∧ y t ≤ 1 := fun t => by
      dsimp only [y]; split_ifs <;> norm_num
    have hL : ∀ a b : Bool, 0 ≤ binZeroOneLoss a b ∧ binZeroOneLoss a b ≤ 1 := fun a b => by
      cases a <;> cases b <;> norm_num [binZeroOneLoss]
    have hbr : ∀ k : Fin 3, IsBayesAct binZeroOneLoss (gridPt 1 k) (binBayesRule (gridPt 1 k)) :=
      fun k => binBayesRule_isBayesAct (gridPt 1 k)
    have hgrid : ∀ t < 4, ∃ kf : Fin 3, f_base t = gridPt 1 kf := fun t _ => by
      dsimp only [f_base]
      split_ifs
      · refine ⟨⟨2, by omega⟩, ?_⟩; norm_num [gridPt]
      · refine ⟨⟨0, by omega⟩, ?_⟩; norm_num [gridPt]
    have hbrier := (wrappedCalibrated_brier_dominates_base_rat hg hf 1 hy 4).1
    have hdom :=
      wrappedCalibrated_dominates_base_rat hg hf 1 hy 4 binZeroOneLoss hL binBayesRule hbr
    have hsq20 : Nat.sqrt 20 = 4 :=
      nat_sqrt_eq_of_bounds (n := 20) (k := 4) (by norm_num) (by norm_num)
    have hsq180 : Nat.sqrt 180 = 13 :=
      nat_sqrt_eq_of_bounds (n := 180) (k := 13) (by norm_num) (by norm_num)
    have hsq60 : Nat.sqrt 60 = 7 :=
      nat_sqrt_eq_of_bounds (n := 60) (k := 7) (by norm_num) (by norm_num)
    have hs20 : ratCeilSqrt ((4 + (Fintype.card Unit : ℚ)) * ((4 : ℕ) : ℚ)) = 5 := by
      unfold ratCeilSqrt
      have harg : (4 + (Fintype.card Unit : ℚ)) * ((4 : ℕ) : ℚ) = 20 := by norm_num
      have hceil : ⌈(20 : ℚ)⌉₊ = 20 := by norm_num
      rw [harg, hceil, hsq20]; norm_num
    have hs180 :
        ratCeilSqrt (((1 + 2 : ℕ) : ℚ) * ((1 + 2 : ℕ) : ℚ) *
          (4 + (Fintype.card Unit : ℚ)) * ((4 : ℕ) : ℚ)) = 14 := by
      unfold ratCeilSqrt
      have harg : ((1 + 2 : ℕ) : ℚ) * ((1 + 2 : ℕ) : ℚ) *
          (4 + (Fintype.card Unit : ℚ)) * ((4 : ℕ) : ℚ) = 180 := by norm_num
      have hceil : ⌈(180 : ℚ)⌉₊ = 180 := by norm_num
      rw [harg, hceil, hsq180]; norm_num
    have hs60 :
        ratCeilSqrt (((1 + 2 : ℕ) : ℚ) * (4 + (Fintype.card Unit : ℚ)) * ((4 : ℕ) : ℚ)) = 8 := by
      unfold ratCeilSqrt
      have harg : ((1 + 2 : ℕ) : ℚ) * (4 + (Fintype.card Unit : ℚ)) * ((4 : ℕ) : ℚ) = 60 := by
        norm_num
      have hceil : ⌈(60 : ℚ)⌉₊ = 60 := by norm_num
      rw [harg, hceil, hsq60]; norm_num
    refine ⟨?_, ?_, fun a => ?_⟩
    · rw [hs20] at hbrier
      linarith
    · have hbase := hdom.2.2 hgrid
      rw [hs180] at hbase
      linarith
    · have hfl := hdom.1 () a
      rw [hs60] at hfl
      have hfl' : ∑ t ∈ Finset.range 4,
          (tentBayesLoss 1 binZeroOneLoss binBayesRule (p t) (y t) -
            affLoss binZeroOneLoss a (y t)) ≤ 2 * 1 / ((1 : ℕ) + 1 : ℚ) * ((4 : ℕ) : ℚ) +
          2 * 1 * 8 := by
        simpa [g, p] using hfl
      linarith
  · -- Part 3: Prior-guided safe policy shield on `doorMDP`
    intro ConfT ConfF π_good
    have hpess_univ : epiPessVal doorMDP 2 false (Finset.univ : Finset Bool) doorProbePolicy =
        7 / 16 := by
      have huniv : (Finset.univ : Finset Bool).Nonempty := Finset.univ_nonempty
      rw [epiPessVal_eq_inf' doorMDP 2 false huniv doorProbePolicy]
      apply le_antisymm
      · have hmem := Finset.inf'_le (f := fun θ => epiVal (doorMDP θ) doorProbePolicy 2 false)
          (Finset.mem_univ false)
        rw [doorMDP_probePolicy_val false] at hmem
        simpa using hmem
      · refine Finset.le_inf' huniv _ fun θ _ => ?_
        rw [doorMDP_probePolicy_val]; cases θ <;> norm_num
    have hpess_sing : epiPessVal doorMDP 2 false ({true} : Finset Bool) doorProbePolicy =
        13 / 16 := by
      have hsing : ({true} : Finset Bool).Nonempty := Finset.singleton_nonempty true
      rw [epiPessVal_eq_inf' doorMDP 2 false hsing doorProbePolicy, Finset.inf'_singleton,
        doorMDP_probePolicy_val]
      norm_num
    have hdebitT : ∀ t : ℕ,
        safeEpisodicDebit doorMDP 2 false (ConfT t) (1 / 2) (π_good t) =
          if t = 0 then 1 / 16 else 0 := by
      intro t
      dsimp only [ConfT, π_good, safeEpisodicDebit]
      split_ifs
      · rw [hpess_univ]; norm_num
      · rw [hpess_sing]; norm_num
    have hbudgetT : ∀ T : ℕ,
        ∑ t ∈ Finset.range T,
          safeEpisodicDebit doorMDP 2 false (ConfT t) (1 / 2) (π_good t) ≤ 1 / 16 := by
      intro T
      simp_rw [hdebitT]
      cases T with
      | zero => norm_num
      | succ T =>
        rw [Finset.sum_range_succ']
        simp
    have hretT : ∀ (T : ℕ) (t : ℕ), t < T → true ∈ ConfT t := fun _ t _ => by
      dsimp only [ConfT]; split_ifs <;> simp
    have hretF : ∀ (T : ℕ) (t : ℕ), t < T → false ∈ ConfF t := fun _ t _ => by
      dsimp only [ConfF]; split_ifs <;> simp
    have hgood : ∀ T : ℕ,
        (∀ t < T,
          priorGuidedSafeShield doorMDP 2 false ConfT π_good doorSafePolicy (1 / 2) (1 / 16) t =
            doorProbePolicy) ∧
        (∑ t ∈ Finset.range T,
          epiVal (doorMDP true)
            (priorGuidedSafeShield doorMDP 2 false ConfT π_good doorSafePolicy (1 / 2) (1 / 16) t)
            2 false =
          ∑ t ∈ Finset.range T, epiVal (doorMDP true) (π_good t) 2 false) := fun T =>
      (priorGuidedSafeShield_best_of_both_worlds_rat doorMDP 2 false ConfT π_good doorSafePolicy
        (1 / 2) (1 / 16) (by norm_num) true T (hretT T)
        (by rw [doorMDP_safePolicy_val])).2.2.1 (hbudgetT T)
    refine ⟨fun T => (hgood T).1, fun T => ?_, fun π_adv T => ?_⟩
    · rw [(hgood T).2]
      calc ∑ t ∈ Finset.range T, epiVal (doorMDP true) (π_good t) 2 false
          = ∑ _t ∈ Finset.range T, (13 / 16 : ℚ) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              simpa [π_good] using doorMDP_probePolicy_val true
        _ = (T : ℚ) * (13 / 16) := by simp
    · exact (priorGuidedSafeShield_best_of_both_worlds_rat doorMDP 2 false ConfF π_adv
        doorSafePolicy (1 / 2) (1 / 16) (by norm_num) false T (hretF T)
        (by rw [doorMDP_safePolicy_val])).2.1

end Benchmarks

end Rati.LogicalInduction.PriorWrappedPredictor
