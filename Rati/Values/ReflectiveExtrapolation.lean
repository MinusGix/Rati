/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.BoundedReflectiveValues
import Rati.Values.AgentRelativeCones
import Rati.LogicalInduction.GapThreshold

/-!
# General Reflective Extrapolation: Comparative Bid-Ask Cones, Heterogeneous-Compute ROSE,
# Leontief Vector Performative Drift & Online Non-Lipschitz `L1` Value Recovery

Dramatically strengthens and generalizes `Rati.Values.BoundedReflectiveValues` along four
orthogonal theoretical axes — 100% `ℝ`-free in statements over arbitrary linearly ordered fields
`R` (§§1–3) and exact rationals `ℚ` (§§1.2, 4):

## Core Results

1. **§1 Comparative / Polyhedral Bid-Ask Cones (`DiffBounds`, `bidAskDiffCone`) & Persistent
   Normative Disagreement Threshold (`GapThreshold` Bridge):**
   * `DiffBounds X R`: generalizes `Rati.Bridge.Reflection.Bounds X` from `ℚ` to **arbitrary
     linearly ordered fields `R`** (`cap`, `diag`, `triangle`, `Allows`, `Retains`, `retains_iff`,
     `retains_comp`, `DiffBounds.upper`).
   * `bidAskDiffCone M t diff`: polyhedral pairwise-comparative value cone induced by a Bid-Ask
     Logical Inductor pricing difference claims `diff : X → X → Φ` — NOT restricted to axis-aligned
     outcome hypercubes!
   * `bidAskDiffCone_nonempty_of_triangle` & **`bidAskDiffCone_valConeLe_iff`**: exact
     nonemptiness and `↔` dominance characterization (`valConeLe ↔ cap y x ≤ 0`) over arbitrary
     `X : Type*`.
   * **`bidAskDiffCone_finite_cycle_pump_bound`**: finite-time comparative money-pump bound across
     arbitrary changing compute days `ts : ℕ → ℕ` (vanishing to `≤ 0` for exact Walley envelopes).
   * **`diffCone_strictly_resolves_boxCone_incomparability`**: proves strictly that comparative
     Bid-Ask cones resolve sharp relative choices between outcomes whose absolute utility intervals
     `[L, U]` (`L < U`) completely overlap (100% incomparable under `bidAskBoxCone`).
   * **`normative_disagreement_threshold_dichotomy`**: directly bridges `Rati.LogicalInduction.Gap`
     (`honest_close` + `gap_survives`), characterizing the exact unanswerable-question fraction
     `u ∈ (0, 1)` separating forced consensus (`e > u`) from unexploitable persistent normative
     disagreement (`g < u`).

2. **§2 Heterogeneous-Compute `N`-Player ROSE, Zero-Downside Cautious Contracts & Tradeoffs:**
   * **`roseVal_heterogeneous_lipschitz`** & **`impreciseRose_heterogeneous_lipschitz`**: exact
     per-player weighted sensitivity `|roseVal G₁ i - roseVal G₂ i| ≤ 2^n * ∑ j, ε j` (and
     identically for `weightedRoseVal`, `impreciseRoseLower`, `impreciseRoseUpper`) — replacing
     `n * max_j ε_j` by `∑ j, ε j`! Against `(n - 1)` infinitely smart agents (`ε j = 0`), a single
     bounded agent's distortion scales with `2^n * ε_h`, independent of `n` inside the sum.
   * **`bidAskCautious_deal_zero_downside_surprise`**: any TU transfer contract implementing
     day-`t` cautious Bid-Ask ROSE guarantees EVERY player true realized payoff `≥ roseVal G_bid i`
     in EVERY consistent game `G_true` (zero downside surprise!) while capping total surplus loss
     at `∑ j, ε j`.
   * **`twoPlayer_unilateral_midpoint_vs_cautious_tradeoff`**: exact `n = 2` tradeoff against an
     infinitely smart opponent — Midpoint tightens worst-case `rose2₂` distortion from `3/2 * ε`
     down to `1 * ε` (and `rose2₁` from `ε` down to `ε / 2`), at the cost of up to `ε / 2`
     downside surprise relative to Cautious's zero-downside floor.

3. **§3 Multi-Claim / Vector Performative Extrapolation, Exact Leontief Causal Insulation &
   Echo-Chamber Phase Transition (Bridged to `AgentRelativeCones`):**
   * **`resolventCoeff_pos_iff_carePath`**: exact `↔` support characterization of the algebraic
     Leontief resolvent (`0 < resolventCoeff Λ hΛ i j ↔ CarePath Λ i j`, equivalently
     `resolventCoeff Λ hΛ i j = 0 ↔ ¬ CarePath Λ i j`) over any ordered field `R`.
   * **`multiClaim_leontief_drift_bound`**: for ANY finite issue set `I` and strictly
     row-contractive nonnegative influence matrix `Λ`, ANY vector `ε`-performative equilibrium
     `p* : I → R` of `Y : (I → R) → (I → R)` anchored around `v_true` satisfies the exact
     per-issue componentwise Leontief bound
     `|p* i - v_true i| ≤ ∑ j, resolventCoeff Λ hΛ i j * (ε j + δ j)`!
   * **`multiClaim_causal_insulation_zero_drift`**: if every issue `j` reachable via
     `CarePath Λ i j` has zero bias and zero equilibrium error, then `p* i = v_true i` **EXACTLY**
     despite arbitrarily large bias on causally unlinked issues!
   * **`multiClaim_linf_drift_bound`** & **`echo_chamber_phase_transition`**: sharp phase
     transition at `rowSum Λ = 1` — mutual sycophancy (`Y (p₀, p₁) = (p₁, p₀)`) admits an entire
     continuum of exact `0`-error echo-chamber equilibria `(c, c)` with arbitrary unbounded drift,
     whereas ANY contraction `lam < 1` uniquely caps drift at `(max ε) / (1 - lam)`.

4. **§4 Online Multi-Group Non-Lipschitz Performative Value Extrapolation & Finite-Time `L1`
   Unsteered Recovery (`ℚ`-exact, Bridged to `PerformativeOmniprediction`):**
   * **`online_defensive_l1_recovers_unsteered_values`**: directly invokes
     `performative_defensive_multicalibration_rat` to prove that for EVERY finite subgroup family
     `g : ι → ℕ → ℚ`, EVERY grid `m`, EVERY horizon `T`, EVERY (possibly discontinuous /
     non-Lipschitz!) performative environment `Y : ℕ → ℚ → ℚ`, and EVERY subgroup `i` with
     coupling `α ≠ 1` (covering BOTH suggestible `0 ≤ α < 1` AND contrarian/anti-inductive
     `α < 0`!) and residual shocks `≤ δ` at the rounds it takes part in, the executable `ℚ`-exact
     forecaster `perfMultiCalForecast` achieves explicit finite-time `L1` unsteered recovery:
     `|1 - α| * ∑ t, g i t * |p_t - v_true| ≤ ratCeilSqrt ((m+2)*(2+|ι|)*T) + ...`!
   * **`online_defensive_recovers_and_omnipredicts`**: packages simultaneous finite-time `L1`
     unsteered value recovery together with `performative_omniprediction_rat` across all `[0, L]`
     downstream losses.
   * **`online_defensive_vs_greedy_contrarian_separation`**: concrete `ℚ`-exact separation on
     anti-inductive / contrarian reflection `antiInductiveMap p = 1 - p` (`α = -1`, `v_true = 1/2`),
     contrasting greedy ERM's exact linear `L1` error `T / 2` and linear 0-1 regret `T / 2` against
     defensive multicalibration's explicit sublinear finite-time `L1` recovery.
-/

namespace Rati.Values

open scoped BigOperators
open Rati.Learning Rati.Math Rati.Bargaining Rati.Irrationality
open Rati.LogicalInduction Rati.LogicalInduction.Imprecise
open Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.Omniprediction
open Rati.LogicalInduction.ContextualBanditLI
open Rati.LogicalInduction.BanditOmniprediction
open Rati.LogicalInduction.AdaptiveBanditOmniprediction
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.LogicalInduction.Gap Rati.LogicalInduction.Agreement

/-! ## §1. Comparative / Polyhedral Bid-Ask Cones & Normative Disagreement Threshold -/

section ComparativeBidAskCones

variable {Φ World X Y Z R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **General Ordered-Field Difference Bounds (`DiffBounds X R`)**:
Generalizes `Rati.Bridge.Reflection.Bounds X` from `ℚ` to any linearly ordered field `R`:
closed upper bounds `cap x y` on judgment changes `v y - v x ≤ cap x y` with no preset target. -/
structure DiffBounds (X R : Type*) [AddCommGroup R] [LinearOrder R] where
  cap : X → X → R
  diag : ∀ x, cap x x = 0
  triangle : ∀ x y z, cap x z ≤ cap x y + cap y z

namespace DiffBounds

/-- Judgment `v : X → R` is permitted by difference bounds `C` iff `v y - v x ≤ C.cap x y`. -/
def Allows (C : DiffBounds X R) (v : X → R) : Prop :=
  ∀ x y, v y - v x ≤ C.cap x y

/-- Every row `C.cap i` is tight and permitted by `C` (witnessing nonemptiness unconditionally). -/
theorem row_allows (C : DiffBounds X R) (i : X) : C.Allows (C.cap i) := fun x y => by
  have h := C.triangle i x y
  linarith

/-- Exact dominance characterization for `DiffBounds`: `v x ≤ v y` for ALL `v ∈ C.Allows` iff
`C.cap y x ≤ 0`! -/
theorem valConeLe_allows_iff (C : DiffBounds X R) (x y : X) :
    valConeLe {v : X → R | C.Allows v} x y ↔ C.cap y x ≤ 0 := by
  constructor
  · intro h
    have hle := h (C.cap y) (C.row_allows y)
    rw [C.diag y] at hle
    exact hle
  · intro h v hv
    have hv' := hv y x
    linarith

/-- Translating from `C : DiffBounds X R` to `D : DiffBounds Y R` along `e : X → Y` retains every
previously permitted judgment up to uniform tolerance `ε`. -/
def Retains (C : DiffBounds X R) (D : DiffBounds Y R) (e : X → Y) (ε : R) : Prop :=
  ∀ v, C.Allows v → ∃ w, D.Allows w ∧ ∀ x, |w (e x) - v x| ≤ ε

/-- Upper envelope of compatible extensions on `Y` for finite `X`. -/
def upper [Fintype X] [Nonempty X] (D : DiffBounds Y R) (e : X → Y) (v : X → R) (z : Y) : R :=
  finMin fun x => v x + D.cap (e x) z

theorem upper_allows [Fintype X] [Nonempty X] (D : DiffBounds Y R) (e : X → Y) (v : X → R) :
    D.Allows (upper D e v) := fun y z => by
  obtain ⟨x, hx⟩ := finMin_exists fun x => v x + D.cap (e x) y
  have hz := finMin_le (fun i => v i + D.cap (e i) z) x
  unfold upper
  rw [hx]
  linarith [D.triangle (e x) y z]

/-- **Exact Retention Criterion Over Any Linearly Ordered Field `R` (`DiffBounds.retains_iff`)**:
Generalizes `Reflection.Bounds.retains_iff` from `ℚ` to arbitrary `[Field R] [LinearOrder R]`! -/
theorem retains_iff [Finite X] [Nonempty X]
    (C : DiffBounds X R) (D : DiffBounds Y R) (e : X → Y) (ε : R) :
    C.Retains D e ε ↔ ∀ x y, C.cap x y ≤ D.cap (e x) (e y) + 2 * ε := by
  have : Fintype X := Fintype.ofFinite X
  constructor
  · intro h x y
    obtain ⟨w, hw, hclose⟩ := h (C.cap x) (C.row_allows x)
    have hx := abs_le.mp (hclose x)
    have hy := abs_le.mp (hclose y)
    have hD := hw (e x) (e y)
    rw [C.diag x] at hx
    linarith
  · intro h v hv
    let hi : X → R := fun x => v x + ε
    refine ⟨upper D e hi, upper_allows D e hi, fun y => abs_le.mpr ⟨?_, ?_⟩⟩
    · have hlo : v y - ε ≤ upper D e hi (e y) := by
        unfold upper
        rw [le_finMin_iff]
        intro x
        dsimp only [hi]
        linarith [hv x y, h x y]
      linarith
    · have hhi : upper D e hi (e y) ≤ hi y + D.cap (e y) (e y) :=
        finMin_le (fun x => hi x + D.cap (e x) (e y)) y
      rw [D.diag (e y)] at hhi
      dsimp only [hi] at hhi
      linarith

/-- Tolerance-additive composition along arbitrary vocabulary chains over any ordered field `R`. -/
theorem retains_comp {C : DiffBounds X R} {D : DiffBounds Y R} {F : DiffBounds Z R}
    {e : X → Y} {g : Y → Z} {ε δ : R}
    (h : C.Retains D e ε) (k : D.Retains F g δ) :
    C.Retains F (g ∘ e) (ε + δ) := fun v hv => by
  obtain ⟨w, hw, hwv⟩ := h v hv
  obtain ⟨u, hu, huw⟩ := k w hw
  refine ⟨u, hu, fun x => ?_⟩
  rw [Function.comp_apply, add_comm ε]
  exact (abs_sub_le (u (g (e x))) (w (e x)) (v x)).trans (add_le_add (huw (e x)) (hwv x))

/-- **General Ordered-Field Multi-Step `DiffBounds` Vocabulary Co-Evolution**:
Generalizes `reflectionBounds_chain_retains_sum` from `ℚ` to ANY linearly ordered field `R`! -/
theorem chain_retains_sum (X : ℕ → Type) (C : ∀ k, DiffBounds (X k) R)
    (e : ∀ k, X k → X (k + 1)) (ε : ℕ → R)
    (hstep : ∀ k, (C k).Retains (C (k + 1)) (e k) (ε k)) :
    ∀ T : ℕ, (C 0).Retains (C T) (vocabChainComp X e T) (∑ k ∈ Finset.range T, ε k) := by
  intro T
  induction T with
  | zero =>
    intro v hv
    refine ⟨v, hv, fun x => ?_⟩
    simp [vocabChainComp]
  | succ T ih =>
    rw [Finset.sum_range_succ]
    exact retains_comp ih (hstep T)

end DiffBounds

/-- Canonical embedding of `Rati.Bridge.Reflection.Bounds X` into `DiffBounds X ℚ`. -/
def reflectionBoundsToDiffBounds {X : Type} (C : Rati.Bridge.Reflection.Bounds X) :
    DiffBounds X ℚ where
  cap := C.cap
  diag := C.diag
  triangle := C.triangle

/-- Exact identification of `Reflection.Bounds.Retains` with `DiffBounds.Retains` over `ℚ`. -/
theorem reflectionBounds_toDiffBounds_retains_iff {X Y : Type}
    (C : Rati.Bridge.Reflection.Bounds X) (D : Rati.Bridge.Reflection.Bounds Y)
    (e : X → Y) (ε : ℚ) :
    C.Retains D e ε ↔ (reflectionBoundsToDiffBounds C).Retains
      (reflectionBoundsToDiffBounds D) e ε := Iff.rfl

/-! ### Bellman-Ford / Gallai-Roy Potential Theorem (`ℝ`-Free Over Any Ordered Field `R`) -/

/-- A pairwise cap matrix `c : X → X → R` has **no negative directed cycles** iff every closed
walk `xs : Fin (k + 1) → X` (`xs last = xs 0`) has nonnegative total weight
`0 ≤ ∑ r : Fin k, c (xs r.castSucc) (xs r.succ)`. -/
def HasNoNegCycle (c : X → X → R) : Prop :=
  ∀ (k : ℕ) (xs : Fin (k + 1) → X),
    xs ⟨k, Nat.lt_succ_self k⟩ = xs ⟨0, Nat.zero_lt_succ k⟩ →
    0 ≤ ∑ r : Fin k, c (xs r.castSucc) (xs r.succ)

/-- One Bellman-Ford relaxation step on finite `X`. -/
def bfStep [Fintype X] [Nonempty X] (c : X → X → R) (d : X → R) (y : X) : R :=
  min (d y) (finMin fun x => d x + c x y)

/-- `k`-step Bellman-Ford potential initialized at `0`. -/
def bfPot [Fintype X] [Nonempty X] (c : X → X → R) (k : ℕ) : X → R :=
  (bfStep c)^[k] (fun _ => 0)

omit [IsStrictOrderedRing R] in
private theorem bfPot_anti [Fintype X] [Nonempty X] (c : X → X → R) (k : ℕ) (y : X) :
    bfPot c (k + 1) y ≤ bfPot c k y := by
  unfold bfPot
  rw [Function.iterate_succ_apply']
  exact min_le_left _ _

omit [IsStrictOrderedRing R] in
private theorem bfPot_anti_le [Fintype X] [Nonempty X] (c : X → X → R) {a b : ℕ}
    (hab : a ≤ b) (y : X) : bfPot c b y ≤ bfPot c a y := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (bfPot_anti c _ y) ih

omit [IsStrictOrderedRing R] in
private theorem bfPot_step_le [Fintype X] [Nonempty X] (c : X → X → R) (k : ℕ) (x y : X) :
    bfPot c (k + 1) y ≤ bfPot c k x + c x y := by
  unfold bfPot
  rw [Function.iterate_succ_apply']
  exact le_trans (min_le_right _ _) (finMin_le (fun z => bfPot c k z + c z y) x)

private theorem walk_weight_ge_bfPot [Fintype X] [Nonempty X] (c : X → X → R) :
    ∀ (m : ℕ) (xs : Fin (m + 1) → X),
      bfPot c m (xs ⟨m, Nat.lt_succ_self m⟩) ≤ ∑ r : Fin m, c (xs r.castSucc) (xs r.succ)
  | 0, xs => by simp [bfPot]
  | m + 1, xs => by
    let xs' : Fin (m + 1) → X := fun r => xs r.castSucc
    have ih := walk_weight_ge_bfPot c m xs'
    have hstep := bfPot_step_le c m (xs' ⟨m, Nat.lt_succ_self m⟩)
      (xs ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
    rw [Fin.sum_univ_castSucc]
    have hlast : xs (Fin.last m).castSucc = xs' ⟨m, Nat.lt_succ_self m⟩ := rfl
    have hsucc : xs (Fin.last m).succ = xs ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    have hpre : ∑ r : Fin m, c (xs r.castSucc.castSucc) (xs r.castSucc.succ) =
        ∑ r : Fin m, c (xs' r.castSucc) (xs' r.succ) := by
      refine Finset.sum_congr rfl fun r _ => by
        dsimp only [xs']
        congr 2
    rw [hpre, hlast, hsucc]
    linarith [hstep, ih]

omit [IsStrictOrderedRing R] in
private theorem bfPot_eq_walk [Fintype X] [Nonempty X] (c : X → X → R) :
    ∀ (k : ℕ) (y : X), ∃ (m : ℕ) (_ : m ≤ k) (xs : Fin (m + 1) → X),
      xs ⟨m, Nat.lt_succ_self m⟩ = y ∧
      bfPot c k y = ∑ r : Fin m, c (xs r.castSucc) (xs r.succ)
  | 0, y => ⟨0, le_rfl, fun _ => y, rfl, by simp [bfPot]⟩
  | k + 1, y => by
    have hdef : bfPot c (k + 1) y = min (bfPot c k y) (finMin fun x => bfPot c k x + c x y) := by
      unfold bfPot; rw [Function.iterate_succ_apply']; rfl
    rcases le_total (bfPot c k y) (finMin fun x => bfPot c k x + c x y) with hle | hge
    · obtain ⟨m, hmk, xs, hend, hwt⟩ := bfPot_eq_walk c k y
      exact ⟨m, Nat.le_succ_of_le hmk, xs, hend, by rw [hdef, min_eq_left hle, hwt]⟩
    · obtain ⟨x, hx⟩ := finMin_exists (fun z => bfPot c k z + c z y)
      obtain ⟨m, hmk, xs, hend, hwt⟩ := bfPot_eq_walk c k x
      let xs' : Fin (m + 2) → X := fun r =>
        if h : r.val < m + 1 then xs ⟨r.val, h⟩ else y
      refine ⟨m + 1, Nat.succ_le_succ hmk, xs', ?_, ?_⟩
      · dsimp only [xs']; simp
      · rw [hdef, min_eq_right hge, hx, hwt, Fin.sum_univ_castSucc]
        have hpre : ∑ r : Fin m, c (xs' r.castSucc.castSucc) (xs' r.castSucc.succ) =
            ∑ r : Fin m, c (xs r.castSucc) (xs r.succ) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [xs']
          have h1 : r.val < m + 1 := Nat.lt_succ_of_lt r.isLt
          have h2 : r.val + 1 < m + 1 := Nat.succ_lt_succ r.isLt
          simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
          rfl
        have hlast : c (xs' (Fin.last m).castSucc) (xs' (Fin.last m).succ) = c x y := by
          dsimp only [xs']
          have h1 : m < m + 1 := Nat.lt_succ_self m
          have h2 : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
          simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, h1, h2, ↓reduceDIte, hend]
        rw [hpre, hlast]

private theorem shorten_walk_of_no_neg_cycle [Fintype X] (c : X → X → R)
    (hnc : HasNoNegCycle c) :
    ∀ (m : ℕ) (xs : Fin (m + 1) → X),
      ∃ (m' : ℕ) (_ : m' < Fintype.card X) (ys : Fin (m' + 1) → X),
        ys ⟨m', Nat.lt_succ_self m'⟩ = xs ⟨m, Nat.lt_succ_self m⟩ ∧
        ∑ r : Fin m', c (ys r.castSucc) (ys r.succ) ≤
          ∑ r : Fin m, c (xs r.castSucc) (xs r.succ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro xs
    by_cases hlt : m < Fintype.card X
    · exact ⟨m, hlt, xs, rfl, le_rfl⟩
    · have hcard : Fintype.card X < Fintype.card (Fin (m + 1)) := by
        rw [Fintype.card_fin]; omega
      obtain ⟨p, q, hpq, hxeq⟩ := Fintype.exists_ne_map_eq_of_card_lt xs hcard
      have hord : ∃ i j : Fin (m + 1), i.val < j.val ∧ xs i = xs j := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with h | h
        · exact ⟨p, q, h, hxeq⟩
        · exact ⟨q, p, h, hxeq.symm⟩
      obtain ⟨i, j, hij, hxsij⟩ := hord
      let d : ℕ := j.val - i.val
      have hd_pos : 0 < d := by omega
      have hm_sub : m - d < m := by omega
      -- Excise the cycle `i .. j` (length `d`) from `xs`, producing walk `zs` of length `m - d`
      let zs : Fin (m - d + 1) → X := fun r =>
        if h : r.val < i.val then xs ⟨r.val, by omega⟩
        else xs ⟨r.val + d, by omega⟩
      have hzend : zs ⟨m - d, Nat.lt_succ_self (m - d)⟩ = xs ⟨m, Nat.lt_succ_self m⟩ := by
        dsimp only [zs]
        have hnot : ¬ m - d < i.val := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      let cyc : Fin (d + 1) → X := fun r => xs ⟨i.val + r.val, by omega⟩
      have hcyc_close : cyc ⟨d, Nat.lt_succ_self d⟩ = cyc ⟨0, Nat.zero_lt_succ d⟩ := by
        dsimp only [cyc]
        have h1 : (⟨i.val + d, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp only; omega)
        have h2 : (⟨i.val + 0, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp only; omega)
        rw [h1, h2, hxsij]
      have hcyc_nn : 0 ≤ ∑ r : Fin d, c (cyc r.castSucc) (cyc r.succ) :=
        hnc d cyc hcyc_close
      -- Rewrite both walk sums via `Finset.range` so prefix + cycle + suffix splits cleanly
      have hsum_range : ∀ (k : ℕ) (f : Fin (k + 1) → X),
          ∑ r : Fin k, c (f r.castSucc) (f r.succ) =
          ∑ r ∈ Finset.range k,
            if h : r < k then c (f ⟨r, by omega⟩) (f ⟨r + 1, by omega⟩) else 0 := fun k f => by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [r.isLt, ↓reduceDIte]
        rfl
      have hsplit_orig :
          ∑ r : Fin m, c (xs r.castSucc) (xs r.succ) =
          (∑ r : Fin i.val, c (xs ⟨r.val, by omega⟩) (xs ⟨r.val + 1, by omega⟩)) +
          (∑ r : Fin d, c (cyc r.castSucc) (cyc r.succ)) +
          (∑ r : Fin (m - j.val),
            c (xs ⟨j.val + r.val, by omega⟩) (xs ⟨j.val + r.val + 1, by omega⟩)) := by
        rw [hsum_range m xs]
        have h1 : m = (i.val + d) + (m - j.val) := by omega
        have h2 : i.val + d = j.val := by omega
        rw [congrArg Finset.range h1, Finset.sum_range_add, Finset.sum_range_add]
        congr 1
        · congr 1
          · rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hr : r.val < m := by omega
            simp only [hr, ↓reduceDIte]
          · rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hr : i.val + r.val < m := by omega
            simp only [hr, ↓reduceDIte, cyc, Fin.val_castSucc, Fin.val_succ]
            congr 2
        · rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr : i.val + d + r.val < m := by omega
          simp only [hr, ↓reduceDIte]
          congr 2 <;> (apply Fin.ext; dsimp only; omega)
      have hsplit_new :
          ∑ r : Fin (m - d), c (zs r.castSucc) (zs r.succ) =
          (∑ r : Fin i.val, c (xs ⟨r.val, by omega⟩) (xs ⟨r.val + 1, by omega⟩)) +
          (∑ r : Fin (m - j.val),
            c (xs ⟨j.val + r.val, by omega⟩) (xs ⟨j.val + r.val + 1, by omega⟩)) := by
        rw [hsum_range (m - d) zs]
        have h1 : m - d = i.val + (m - j.val) := by omega
        rw [congrArg Finset.range h1, Finset.sum_range_add]
        congr 1
        · rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr : r.val < m - d := by omega
          simp only [hr, ↓reduceDIte, zs]
          have hlt1 : r.val < i.val := r.isLt
          simp only [hlt1, ↓reduceDIte]
          by_cases hlt2 : r.val + 1 < i.val
          · simp only [hlt2, ↓reduceDIte]
          · simp only [hlt2, ↓reduceDIte]
            have heq_idx : (⟨r.val + 1 + d, by omega⟩ : Fin (m + 1)) = j :=
              Fin.ext (by dsimp only; omega)
            have heq_i : (⟨r.val + 1, by omega⟩ : Fin (m + 1)) = i :=
              Fin.ext (by dsimp only; omega)
            rw [heq_idx, heq_i, hxsij]
        · rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr : i.val + r.val < m - d := by omega
          simp only [hr, ↓reduceDIte, zs]
          have hn1 : ¬ i.val + r.val < i.val := by omega
          have hn2 : ¬ i.val + r.val + 1 < i.val := by omega
          simp only [hn1, hn2, ↓reduceDIte]
          congr 2 <;> (apply Fin.ext; dsimp only; omega)
      have hwt_le :
          ∑ r : Fin (m - d), c (zs r.castSucc) (zs r.succ) ≤
          ∑ r : Fin m, c (xs r.castSucc) (xs r.succ) := by
        linarith [hsplit_orig, hsplit_new, hcyc_nn]
      obtain ⟨m', hm', ys, hyend, hywt⟩ := ih (m - d) hm_sub zs
      exact ⟨m', hm', ys, hyend.trans hzend, le_trans hywt hwt_le⟩

/-- **Bellman-Ford / Gallai-Roy Potential Theorem (`ℝ`-Free Over Any Linearly Ordered Field `R`)**:
For ANY finite nonempty outcome space `X` and ANY raw pairwise difference cap `c : X → X → R`
(NO diagonal or triangle-inequality assumption required!), there exists a consistent scalar utility
completion `u : X → R` satisfying `∀ x y, u y - u x ≤ c x y` **IF AND ONLY IF** `c` has no
negative directed cycles (`HasNoNegCycle c`)! -/
theorem exists_potential_iff_no_neg_cycle [Finite X] [Nonempty X] (c : X → X → R) :
    (∃ u : X → R, ∀ x y, u y - u x ≤ c x y) ↔ HasNoNegCycle c := by
  have : Fintype X := Fintype.ofFinite X
  constructor
  · rintro ⟨u, hu⟩ k xs hclose
    have htel : ∀ (r : ℕ) (f : Fin (r + 1) → X),
        ∑ t : Fin r, (u (f t.succ) - u (f t.castSucc)) =
          u (f ⟨r, Nat.lt_succ_self r⟩) - u (f ⟨0, Nat.zero_lt_succ r⟩) := by
      intro r
      induction r with
      | zero => intro f; simp
      | succ r ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have hpre : ∑ t : Fin r, (u (f t.castSucc.succ) - u (f t.castSucc.castSucc)) =
            ∑ t : Fin r, (u (f t.succ.castSucc) - u (f t.castSucc.castSucc)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hidx : t.castSucc.succ = t.succ.castSucc := Fin.ext rfl
          rw [hidx]
        rw [hpre, ih (fun t => f t.castSucc)]
        have h1 : f (Fin.last r).castSucc = f ⟨r, Nat.lt_succ_of_lt (Nat.lt_succ_self r)⟩ := rfl
        have h2 : f (Fin.last r).succ = f ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := rfl
        have hc1 : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).castSucc =
            ⟨r, Nat.lt_succ_of_lt (Nat.lt_succ_self r)⟩ := Fin.ext rfl
        have hc0 : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)).castSucc =
            ⟨0, Nat.zero_lt_succ (r + 1)⟩ := Fin.ext rfl
        rw [h1, h2, hc1, hc0]; ring
    have hle : ∑ t : Fin k, (u (xs t.succ) - u (xs t.castSucc)) ≤
        ∑ t : Fin k, c (xs t.castSucc) (xs t.succ) :=
      Finset.sum_le_sum fun t _ => hu (xs t.castSucc) (xs t.succ)
    rw [htel k xs, hclose, sub_self] at hle
    exact hle
  · intro hnc
    let N := Fintype.card X
    refine ⟨bfPot c N, fun x y => ?_⟩
    obtain ⟨m, _, xs, hend, hwt⟩ := bfPot_eq_walk c N x
    let xs' : Fin (m + 2) → X := fun r =>
      if h : r.val < m + 1 then xs ⟨r.val, h⟩ else y
    have hxs'_end : xs' ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = y := by
      dsimp only [xs']; simp
    have hxs'_wt : ∑ r : Fin (m + 1), c (xs' r.castSucc) (xs' r.succ) = bfPot c N x + c x y := by
      rw [Fin.sum_univ_castSucc, hwt]
      have hpre : ∑ r : Fin m, c (xs' r.castSucc.castSucc) (xs' r.castSucc.succ) =
          ∑ r : Fin m, c (xs r.castSucc) (xs r.succ) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [xs']
        have h1 : r.val < m + 1 := Nat.lt_succ_of_lt r.isLt
        have h2 : r.val + 1 < m + 1 := Nat.succ_lt_succ r.isLt
        simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]; rfl
      have hlast : c (xs' (Fin.last m).castSucc) (xs' (Fin.last m).succ) = c x y := by
        dsimp only [xs']
        have h1 : m < m + 1 := Nat.lt_succ_self m
        have h2 : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, h1, h2, ↓reduceDIte, hend]
      rw [hpre, hlast]
    obtain ⟨m', hm', ys, hyend, hywt⟩ := shorten_walk_of_no_neg_cycle c hnc (m + 1) xs'
    have hge := walk_weight_ge_bfPot c m' ys
    rw [hyend, hxs'_end] at hge
    have hanti := bfPot_anti_le c (le_of_lt hm') y
    linarith [hanti, hge, hywt, hxs'_wt]

/-- **Polyhedral Comparative Bid-Ask Value Cone (`bidAskDiffCone`)**:
All utilities `u : X → R` compatible with a Bid-Ask Logical Inductor pricing pairwise comparative
differences `diff : X → X → Φ`: `M.bid t (diff x y) ≤ u y - u x ≤ M.ask t (diff x y)`. -/
def bidAskDiffCone (M : BidAskMarket Φ R) (t : ℕ) (diff : X → X → Φ) : Set (X → R) :=
  {u : X → R | ∀ x y, M.bid t (diff x y) ≤ u y - u x ∧ u y - u x ≤ M.ask t (diff x y)}

/-- Tightened pairwise upper bound `min (M.ask t (diff x y)) (-M.bid t (diff y x))` combining
the forward `ask` on `diff x y` and the negated reverse `bid` on `diff y x`. -/
def bidAskPairCap (M : BidAskMarket Φ R) (t : ℕ) (diff : X → X → Φ) (x y : X) : R :=
  min (M.ask t (diff x y)) (-M.bid t (diff y x))

/-- Exact identification of `bidAskDiffCone` with `DiffBounds.Allows` under `bidAskPairCap`. -/
theorem mem_bidAskDiffCone_iff_pairCap (M : BidAskMarket Φ R) (t : ℕ) (diff : X → X → Φ)
    (u : X → R) :
    u ∈ bidAskDiffCone M t diff ↔ ∀ x y, u y - u x ≤ bidAskPairCap M t diff x y := by
  constructor
  · intro hu x y
    exact le_min (hu x y).2 (by linarith [(hu y x).1])
  · intro h x y
    have hxy := h x y
    have hyx := h y x
    have h1 : u y - u x ≤ M.ask t (diff x y) := le_trans hxy (min_le_left _ _)
    have h2 : u x - u y ≤ -M.bid t (diff x y) := le_trans hyx (min_le_right _ _)
    exact ⟨by linarith, h1⟩

/-- **Exact Consistency Equivalence for Raw Comparative Bid-Ask Markets (`↔`, No `diag`/`triangle`
Assumed!)**:
For ANY finite nonempty outcome space `X` and ANY raw Bid-Ask market `M` pricing pairwise
comparative claims `diff : X → X → Φ` on day `t`:
`bidAskDiffCone M t diff` is nonempty (day-`t`'s quotes are rationalizable by a scalar utility)
**IF AND ONLY IF** `bidAskPairCap M t diff` admits no negative money-pump cycle! -/
theorem bidAskDiffCone_nonempty_iff_no_neg_cycle [Finite X] [Nonempty X]
    (M : BidAskMarket Φ R) (t : ℕ) (diff : X → X → Φ) :
    (bidAskDiffCone M t diff).Nonempty ↔ HasNoNegCycle (bidAskPairCap M t diff) := by
  rw [← exists_potential_iff_no_neg_cycle (bidAskPairCap M t diff)]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, (mem_bidAskDiffCone_iff_pairCap M t diff u).mp hu⟩,
    fun ⟨u, hu⟩ => ⟨u, (mem_bidAskDiffCone_iff_pairCap M t diff u).mpr hu⟩⟩

/-- **Nonemptiness & Exact Dominance Characterization of Comparative Bid-Ask Cones**:
Whenever day-`t`'s tightened pairwise cap `c = bidAskPairCap M t diff` satisfies `diag` and
`triangle`, `bidAskDiffCone M t diff` is nonempty (for any nonempty `X`) AND unanimous dominance
holds **iff** `bidAskPairCap M t diff y x ≤ 0` (i.e. `M.ask t (diff y x) ≤ 0` or
`0 ≤ M.bid t (diff x y)`)! -/
theorem bidAskDiffCone_nonempty_and_valConeLe_iff [Nonempty X]
    (M : BidAskMarket Φ R) (t : ℕ) (diff : X → X → Φ)
    (hdiag : ∀ x, bidAskPairCap M t diff x x = 0)
    (htri : ∀ x y z,
      bidAskPairCap M t diff x z ≤ bidAskPairCap M t diff x y + bidAskPairCap M t diff y z) :
    (bidAskDiffCone M t diff).Nonempty ∧
    ∀ x y : X, valConeLe (bidAskDiffCone M t diff) x y ↔ bidAskPairCap M t diff y x ≤ 0 := by
  let C : DiffBounds X R :=
    { cap := bidAskPairCap M t diff, diag := hdiag, triangle := htri }
  have hset : bidAskDiffCone M t diff = {u : X → R | C.Allows u} := by
    ext u; exact mem_bidAskDiffCone_iff_pairCap M t diff u
  rw [hset]
  exact ⟨⟨C.cap (Classical.arbitrary X), C.row_allows _⟩, fun x y => C.valConeLe_allows_iff x y⟩

/-- **Finite-Time Comparative Money-Pump Cap Across Changing Compute Days**:
For ANY `m`-step swap cycle `xs : ℕ → X` (`xs m = xs 0`) evaluated across arbitrary changing
compute days `ts : ℕ → ℕ`, if step `k` pays fee `fee k ≤ M.bid (ts k) (diff (xs k) (xs (k + 1)))`
and relative to true completion `uStar : X → R` day-`t` lower-prevision violation is at most `η t`
(`M.bid t (diff x y) ≤ (uStar y - uStar x) + η t`), then total extractable cycle fees satisfy
`∑ k < m, fee k ≤ ∑ k < m, η (ts k)` (half the box-cone factor, and `≤ 0` when `η = 0`)! -/
theorem bidAskDiffCone_finite_cycle_pump_bound
    (M : BidAskMarket Φ R) (diff : X → X → Φ) (uStar : X → R) (η : ℕ → R)
    (hbid : ∀ t x y, M.bid t (diff x y) ≤ (uStar y - uStar x) + η t)
    (m : ℕ) (xs : ℕ → X) (hcyc : xs m = xs 0) (ts : ℕ → ℕ) (fee : ℕ → R)
    (hacc : ∀ k < m, fee k ≤ M.bid (ts k) (diff (xs k) (xs (k + 1)))) :
    ∑ k ∈ Finset.range m, fee k ≤ ∑ k ∈ Finset.range m, η (ts k) := by
  have hsum :
      ∑ k ∈ Finset.range m, fee k ≤
        ∑ k ∈ Finset.range m, ((uStar (xs (k + 1)) - uStar (xs k)) + η (ts k)) :=
    Finset.sum_le_sum fun k hk =>
      le_trans (hacc k (Finset.mem_range.mp hk)) (hbid (ts k) (xs k) (xs (k + 1)))
  have htel : ∀ r : ℕ, ∑ k ∈ Finset.range r, (uStar (xs (k + 1)) - uStar (xs k)) =
      uStar (xs r) - uStar (xs 0) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Finset.sum_add_distrib, htel m, hcyc, sub_self, zero_add] at hsum
  exact hsum

/-- **Strict Separation: Comparative Bid-Ask Cones Resolve Box-Cone Incomparability**:
For ANY absolute baseline ambiguity `[L, U]` (`L < U`) and ANY comparative edge `0 < δ ≤ U - L`,
there exists a single `BidAskMarket (Bool ⊕ (Bool × Bool)) R` simultaneously pricing absolute
utilities (`Sum.inl`) at `[L, U]` on BOTH `false` and `true` AND pairwise differences (`Sum.inr`)
with `bid (false, true) = δ` such that:
1. Under the axis-aligned **box cone** `bidAskBoxCone`, `false` and `true` are completely
   **incomparable**,
2. Under the **comparative cone** `bidAskDiffCone` (which is nonempty and contained in `[L, U]`),
   `true` **strictly dominates** `false` (`valConeLe false true ∧ ¬ valConeLe true false`)! -/
theorem diffCone_strictly_resolves_boxCone_incomparability
    {L U δ : R} (hLU : L < U) (hδ0 : 0 < δ) (hδU : δ ≤ U - L) :
    ∃ M : BidAskMarket (Bool ⊕ (Bool × Bool)) R,
      (¬ valConeLe (bidAskBoxCone M 0 Sum.inl) false true ∧
       ¬ valConeLe (bidAskBoxCone M 0 Sum.inl) true false) ∧
      (bidAskDiffCone M 0 (fun x y => Sum.inr (x, y))).Nonempty ∧
      (valConeLe (bidAskDiffCone M 0 (fun x y => Sum.inr (x, y))) false true ∧
       ¬ valConeLe (bidAskDiffCone M 0 (fun x y => Sum.inr (x, y))) true false) := by
  let M : BidAskMarket (Bool ⊕ (Bool × Bool)) R :=
    { bid := fun _ φ => match φ with
        | Sum.inl _ => L
        | Sum.inr (false, false) => 0
        | Sum.inr (true, true) => 0
        | Sum.inr (false, true) => δ
        | Sum.inr (true, false) => -(U - L)
      ask := fun _ φ => match φ with
        | Sum.inl _ => U
        | Sum.inr (false, false) => 0
        | Sum.inr (true, true) => 0
        | Sum.inr (false, true) => U - L
        | Sum.inr (true, false) => -δ
      bid_le_ask := fun _ φ => by
        rcases φ with b | ⟨a, b⟩
        · exact hLU.le
        · cases a <;> cases b <;> dsimp only <;> linarith }
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · rw [bidAskBox_incomp_iff_strict_overlap M 0 Sum.inl Bool.false_ne_true]
    exact ⟨hLU, hLU⟩
  · refine ⟨fun b => if b then L + δ else L, fun x y => ?_⟩
    cases x <;> cases y <;> simp only [M, ↓reduceIte, Bool.false_eq_true] <;>
      constructor <;> linarith
  · intro u hu
    have hft := (hu false true).1
    dsimp only [M] at hft
    linarith
  · intro hrev
    let u₀ : Bool → R := fun b => if b then L + δ else L
    have hu₀ : u₀ ∈ bidAskDiffCone M 0 (fun x y => Sum.inr (x, y)) := fun x y => by
      cases x <;> cases y <;> simp only [M, u₀, ↓reduceIte, Bool.false_eq_true] <;>
        constructor <;> linarith
    have hle := hrev u₀ hu₀
    simp only [u₀, ↓reduceIte, Bool.false_eq_true] at hle
    linarith

/-- **Persistent Normative Disagreement Threshold Dichotomy (`GapThreshold` Bridge)**:
Directly bridges `Rati.LogicalInduction.Gap.honest_close` and `gap_survives` into normative
reflection: when two watched reflective markets price a daily stream of normative claims with
asymptotic unanswerable share `u ∈ (0, 1)`:
1. **Above threshold (`u < e ≤ 1`):** two honest traders force disagreement `|gap P id n| < e`
   infinitely often on every course of events whose unanswerable share stays `≤ u`.
2. **Below threshold (`0 < g < u`):** for EVERY countable family of honest traders, there exists a
   normative history with exact asymptotic unanswerable share `u` on which two markets resist the
   entire family while maintaining persistent disagreement `g` on every new claim! -/
theorem normative_disagreement_threshold_dichotomy
    {u g e : ℚ} (hg : 0 < g) (hgu : g < u) (hue : u < e) (he : e ≤ 1) :
    (∃ L R : (ℕ → Fate) → ExprStrategy (ℕ ⊕ ℕ) ℚ, Honest L ∧ Honest R ∧
      ∀ ω P, Unit01 P → Resists (possible ω) (pair id) P (L ω) →
        Resists (possible ω) (pair id) P (R ω) →
        (∃ D : ℚ, ∀ N : ℕ,
          (((Finset.range N).filter (fun n => ω n = .never)).card : ℚ) ≤ u * N + D) →
        ∃ᶠ n in Filter.atTop, |gap P id n| < e) ∧
    (∀ (S : ℕ → (ℕ → Fate) → ExprStrategy (ℕ ⊕ ℕ) ℚ), (∀ i, Honest (S i)) →
      ∃ ω : ℕ → Fate,
        (∀ ε : ℚ, 0 < ε → ∃ C : ℚ, ∀ N : ℕ,
          |(((Finset.range N).filter (fun n => ω n = .never)).card : ℚ) - u * N| ≤
            ε * N + C) ∧
        Unit01 (rivals u g ω) ∧
        ∀ i, Resists (possible ω) (pair id) (rivals u g ω) (S i ω)) :=
  ⟨honest_close (le_of_lt (hg.trans hgu)) hue he,
   fun S hS => gap_survives hg hgu (lt_of_lt_of_le hue he) S hS⟩

end ComparativeBidAskCones

/-! ## §2. Heterogeneous-Compute `N`-Player ROSE & Zero-Downside Cautious Contracts -/

section HeterogeneousComputeROSE

variable {n : ℕ} {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Heterogeneous-Compute Contextual Value Lipschitz Bound (`ℝ`-free)**:
If each player `j : Fin n` has their own payoff approximation error `ε j ≥ 0`
(`|U₁ x j - U₂ x j| ≤ ε j`), then contextual value shifts by at most `2^r * ∑ j, ε j`
(replacing `n * max_j ε_j` by `∑ j, ε j`!). -/
theorem contextValAux_heterogeneous_lipschitz
    (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R)
    (σ : Equiv.Perm (Fin n)) (ε : Fin n → R) (hε : ∀ j, 0 ≤ ε j)
    (hdiff : ∀ (x : ∀ i, A i) (j : Fin n), |U₁ x j - U₂ x j| ≤ ε j) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ i, A i),
      |contextValAux ⟨A, U₁⟩ σ a r hr x - contextValAux ⟨A, U₂⟩ σ a r hr x| ≤
        (2 : R) ^ r * (∑ j : Fin n, ε j) := by
  intro r
  induction r with
  | zero =>
    intro hr a x
    unfold contextValAux
    refine abs_finMax_sub_le fun v => ?_
    rw [← Finset.sum_sub_distrib]
    have htri := Finset.abs_sum_le_sum_abs
      (fun k : Fin n =>
        U₁ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) -
        U₂ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k))
      (Finset.univ.filter (fun k : Fin n => a ≤ k.val))
    have hsub :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          |U₁ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) -
           U₂ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)| ≤
        ∑ k : Fin n, ε (σ k) := by
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), _
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), ε (σ k) :=
            Finset.sum_le_sum fun k _ => hdiff _ (σ k)
        _ ≤ ∑ k : Fin n, ε (σ k) :=
            Finset.sum_le_univ_sum_of_nonneg fun k => hε (σ k)
    have hperm : ∑ k : Fin n, ε (σ k) = ∑ j : Fin n, ε j :=
      Equiv.sum_comp σ ε
    rw [hperm] at hsub
    simpa [pow_zero, one_mul] using le_trans htri hsub
  | succ r ih =>
    intro hr a x
    unfold contextValAux
    refine abs_finMax_sub_le fun v => ?_
    set y := Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v
    have h1 := ih (by omega) a y
    have h2 := ih (by omega) (n - 1 - r) y
    have hrearr :
        (contextValAux ⟨A, U₁⟩ σ a r (by omega) y -
         contextValAux ⟨A, U₁⟩ σ (n - 1 - r) r (by omega) y) -
        (contextValAux ⟨A, U₂⟩ σ a r (by omega) y -
         contextValAux ⟨A, U₂⟩ σ (n - 1 - r) r (by omega) y) =
        (contextValAux ⟨A, U₁⟩ σ a r (by omega) y -
         contextValAux ⟨A, U₂⟩ σ a r (by omega) y) -
        (contextValAux ⟨A, U₁⟩ σ (n - 1 - r) r (by omega) y -
         contextValAux ⟨A, U₂⟩ σ (n - 1 - r) r (by omega) y) := by ring
    rw [hrearr]
    have htri := abs_sub
      (contextValAux ⟨A, U₁⟩ σ a r (by omega) y - contextValAux ⟨A, U₂⟩ σ a r (by omega) y)
      (contextValAux ⟨A, U₁⟩ σ (n - 1 - r) r (by omega) y -
       contextValAux ⟨A, U₂⟩ σ (n - 1 - r) r (by omega) y)
    calc |_ - _| ≤ (2 : R) ^ r * (∑ j : Fin n, ε j) + (2 : R) ^ r * (∑ j : Fin n, ε j) := by
            linarith
      _ = (2 : R) ^ (r + 1) * (∑ j : Fin n, ε j) := by rw [pow_succ]; ring

/-- **Heterogeneous-Compute Initiative Value Lipschitz Bound (`ℝ`-free)**: -/
theorem initVal_heterogeneous_lipschitz
    (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R)
    (σ : Equiv.Perm (Fin n)) (b : Fin n) (ε : Fin n → R) (hε : ∀ j, 0 ≤ ε j)
    (hdiff : ∀ (x : ∀ i, A i) (j : Fin n), |U₁ x j - U₂ x j| ≤ ε j) :
    |initVal ⟨A, U₁⟩ σ b - initVal ⟨A, U₂⟩ σ b| ≤ (2 : R) ^ n * (∑ j : Fin n, ε j) := by
  have hsum_nn : 0 ≤ ∑ j : Fin n, ε j := Finset.sum_nonneg fun j _ => hε j
  have hpm : ∀ k, |prefixMax ⟨A, U₁⟩ σ k - prefixMax ⟨A, U₂⟩ σ k| ≤
      (2 : R) ^ (n - 1) * (∑ j : Fin n, ε j) := by
    intro k
    unfold prefixMax
    split_ifs with hk
    · refine abs_finMax_sub_le fun x => ?_
      have h1 := contextValAux_heterogeneous_lipschitz A U₁ U₂ σ ε hε hdiff
        (n - 1 - (k - 1)) (by omega) 0 x
      have hpow : (2 : R) ^ (n - 1 - (k - 1)) ≤ (2 : R) ^ (n - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc
        |contextVal ⟨A, U₁⟩ σ 0 ⟨k - 1, by omega⟩ x -
          contextVal ⟨A, U₂⟩ σ 0 ⟨k - 1, by omega⟩ x|
            ≤ (2 : R) ^ (n - 1 - (k - 1)) * (∑ j : Fin n, ε j) := by unfold contextVal; exact h1
        _ ≤ (2 : R) ^ (n - 1) * (∑ j : Fin n, ε j) := mul_le_mul_of_nonneg_right hpow hsum_nn
    · simp only [sub_self, abs_zero]
      exact mul_nonneg (by positivity) hsum_nn
  unfold initVal
  have hrearr : (prefixMax ⟨A, U₁⟩ σ (b.val + 1) - prefixMax ⟨A, U₁⟩ σ b.val) -
      (prefixMax ⟨A, U₂⟩ σ (b.val + 1) - prefixMax ⟨A, U₂⟩ σ b.val) =
      (prefixMax ⟨A, U₁⟩ σ (b.val + 1) - prefixMax ⟨A, U₂⟩ σ (b.val + 1)) -
      (prefixMax ⟨A, U₁⟩ σ b.val - prefixMax ⟨A, U₂⟩ σ b.val) := by ring
  rw [hrearr]
  have htri := abs_sub (prefixMax ⟨A, U₁⟩ σ (b.val + 1) - prefixMax ⟨A, U₂⟩ σ (b.val + 1))
    (prefixMax ⟨A, U₁⟩ σ b.val - prefixMax ⟨A, U₂⟩ σ b.val)
  have h1 := hpm (b.val + 1)
  have h2 := hpm b.val
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hpow : (2 : R) ^ (n - 1) + (2 : R) ^ (n - 1) = (2 : R) ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  calc |_ - _| ≤ (2 : R) ^ (n - 1) * (∑ j : Fin n, ε j) +
          (2 : R) ^ (n - 1) * (∑ j : Fin n, ε j) := by linarith
    _ = ((2 : R) ^ (n - 1) + (2 : R) ^ (n - 1)) * (∑ j : Fin n, ε j) := by ring
    _ = (2 : R) ^ n * (∑ j : Fin n, ε j) := by rw [hpow]

/-- **Heterogeneous-Compute `N`-Player Weighted, Standard & Credal ROSE Sensitivity (`ℝ`-free)**:
For ANY `n` players with heterogeneous payoff error vector `ε : Fin n → R` (`0 ≤ ε j`),
`weightedRoseVal`, `roseVal`, `impreciseRoseLower`, and `impreciseRoseUpper` all shift by at most
`2^n * ∑ j, ε j`! In particular, if `(n - 1)` infinitely smart agents have `ε j = 0` and only one
human player `h` has spread `ε_h`, the error scales with `2^n * ε_h` (no extra `n` factor!). -/
theorem roseVal_heterogeneous_lipschitz
    {γ : Type*} [Fintype γ] [Nonempty γ]
    (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R)
    (ε : Fin n → R) (hε : ∀ j, 0 ≤ ε j)
    (hdiff : ∀ (x : ∀ i, A i) (j : Fin n), |U₁ x j - U₂ x j| ≤ ε j)
    (W : γ → Equiv.Perm (Fin n) → R) (hW : ∀ α, IsOrderDist (W α)) (i : Fin n) :
    (∀ w : Equiv.Perm (Fin n) → R, IsOrderDist w →
      |weightedRoseVal ⟨A, U₁⟩ w i - weightedRoseVal ⟨A, U₂⟩ w i| ≤
        (2 : R) ^ n * (∑ j : Fin n, ε j)) ∧
    |roseVal ⟨A, U₁⟩ i - roseVal ⟨A, U₂⟩ i| ≤ (2 : R) ^ n * (∑ j : Fin n, ε j) ∧
    |impreciseRoseLower ⟨A, U₁⟩ W i - impreciseRoseLower ⟨A, U₂⟩ W i| ≤
      (2 : R) ^ n * (∑ j : Fin n, ε j) ∧
    |impreciseRoseUpper ⟨A, U₁⟩ W i - impreciseRoseUpper ⟨A, U₂⟩ W i| ≤
      (2 : R) ^ n * (∑ j : Fin n, ε j) := by
  have hw : ∀ w : Equiv.Perm (Fin n) → R, IsOrderDist w →
      |weightedRoseVal ⟨A, U₁⟩ w i - weightedRoseVal ⟨A, U₂⟩ w i| ≤
        (2 : R) ^ n * (∑ j : Fin n, ε j) := fun w hdist => by
    unfold weightedRoseVal
    rw [← Finset.sum_sub_distrib]
    have htri := Finset.abs_sum_le_sum_abs
      (fun σ : Equiv.Perm (Fin n) =>
        w σ * initVal ⟨A, U₁⟩ σ (σ.symm i) - w σ * initVal ⟨A, U₂⟩ σ (σ.symm i)) Finset.univ
    have hsum :
        ∑ σ : Equiv.Perm (Fin n),
          |w σ * initVal ⟨A, U₁⟩ σ (σ.symm i) - w σ * initVal ⟨A, U₂⟩ σ (σ.symm i)| ≤
        ∑ σ : Equiv.Perm (Fin n), w σ * ((2 : R) ^ n * (∑ j : Fin n, ε j)) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hdist.1 σ)]
      exact mul_le_mul_of_nonneg_left
        (initVal_heterogeneous_lipschitz A U₁ U₂ σ (σ.symm i) ε hε hdiff) (hdist.1 σ)
    rw [← Finset.sum_mul, hdist.2, one_mul] at hsum
    exact le_trans htri hsum
  have hrose : |roseVal ⟨A, U₁⟩ i - roseVal ⟨A, U₂⟩ i| ≤ (2 : R) ^ n * (∑ j : Fin n, ε j) := by
    have hunif : IsOrderDist (fun _ : Equiv.Perm (Fin n) =>
        (1 : R) / ((n.factorial : ℕ) : R)) := by
      have hpos : (0 : R) < ((n.factorial : ℕ) : R) := by exact_mod_cast Nat.factorial_pos n
      refine ⟨fun _ => div_nonneg zero_le_one hpos.le, ?_⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hpos.ne']
    have heq : ∀ U : (∀ j, A j) → Fin n → R,
        roseVal ⟨A, U⟩ i = weightedRoseVal ⟨A, U⟩
          (fun _ : Equiv.Perm (Fin n) => (1 : R) / ((n.factorial : ℕ) : R)) i := fun U => by
      unfold roseVal weightedRoseVal
      rw [← Finset.mul_sum]; ring
    rw [heq U₁, heq U₂]
    exact hw _ hunif
  refine ⟨hw, hrose, ?_, ?_⟩
  · unfold impreciseRoseLower
    have hlow : |finMin (fun α => weightedRoseVal ⟨A, U₁⟩ (W α) i) -
        finMin (fun α => weightedRoseVal ⟨A, U₂⟩ (W α) i)| ≤ (2 : R) ^ n * (∑ j : Fin n, ε j) := by
      rw [abs_le]
      constructor
      · obtain ⟨α, hα⟩ := finMin_exists (fun α => weightedRoseVal ⟨A, U₁⟩ (W α) i)
        have hle := finMin_le (fun α => weightedRoseVal ⟨A, U₂⟩ (W α) i) α
        have hb := abs_le.mp (hw (W α) (hW α))
        linarith
      · obtain ⟨α, hα⟩ := finMin_exists (fun α => weightedRoseVal ⟨A, U₂⟩ (W α) i)
        have hle := finMin_le (fun α => weightedRoseVal ⟨A, U₁⟩ (W α) i) α
        have hb := abs_le.mp (hw (W α) (hW α))
        linarith
    exact hlow
  · unfold impreciseRoseUpper
    exact abs_finMax_sub_le fun α => hw (W α) (hW α)

/-- **Zero-Downside Cautious Contract Theorem (`bidAskCautious_deal_zero_downside_surprise`)**:
Suppose players settle a TU deal `(xStar, τ)` (`∑ i, τ i = 0`) implementing day-`t` cautious
Bid-Ask ROSE (`G_bid.U xStar i + τ i = roseVal G_bid i` for every player `i`).
Then for **EVERY** true game `G_true` enclosed in day-`t`'s Bid-Ask envelope with heterogeneous
spreads `ε : Fin n → R` (`M.bid t (pay x i) ≤ G_true.U x i ≤ M.bid t (pay x i) + ε i`):
1. **Zero Downside Surprise:** EVERY player's true realized payoff `G_true.U xStar i + τ i` is
   **at least** their quoted cautious ROSE payoff `roseVal G_bid i`, AND
2. **Bounded Social Surplus Gap:** Total surplus shortfall relative to `maxSurplus G_true` is
   strictly capped by `∑ j, ε j`! -/
theorem bidAskCautious_deal_zero_downside_surprise (hn : 0 < n)
    (G_true : NPlayerGame n R) (M : BidAskMarket Φ R)
    (pay : (∀ j, G_true.A j) → Fin n → Φ) (t : ℕ) (ε : Fin n → R)
    (henc : BidAskEncloses M pay t G_true.U)
    (hspr : ∀ x i, M.ask t (pay x i) - M.bid t (pay x i) ≤ ε i)
    (xStar : ∀ j, G_true.A j) (τ : Fin n → R) (hτ : ∑ i : Fin n, τ i = 0)
    (hdeal : ∀ i : Fin n,
      (bidAskCautiousGame G_true.A M pay t).U xStar i + τ i =
        roseVal (bidAskCautiousGame G_true.A M pay t) i) :
    (∀ i : Fin n, roseVal (bidAskCautiousGame G_true.A M pay t) i ≤ G_true.U xStar i + τ i) ∧
    finMax (fun x : ∀ j, G_true.A j => ∑ j : Fin n, G_true.U x j) -
      ∑ i : Fin n, (G_true.U xStar i + τ i) ≤ ∑ j : Fin n, ε j := by
  let G_bid := bidAskCautiousGame G_true.A M pay t
  have hge : ∀ i : Fin n, roseVal G_bid i ≤ G_true.U xStar i + τ i := fun i => by
    have h1 := (henc xStar i).1
    have h2 := hdeal i
    dsimp only [G_bid, bidAskCautiousGame] at h2 ⊢
    linarith
  refine ⟨hge, ?_⟩
  have hsum_ge : ∑ i : Fin n, roseVal G_bid i ≤ ∑ i : Fin n, (G_true.U xStar i + τ i) :=
    Finset.sum_le_sum fun i _ => hge i
  have hpareto : ∑ i : Fin n, roseVal G_bid i =
      finMax (fun x : ∀ j, G_true.A j => ∑ j : Fin n, G_bid.U x j) :=
    roseVal_pareto G_bid hn
  have hmax_le : finMax (fun x : ∀ j, G_true.A j => ∑ j : Fin n, G_true.U x j) ≤
      finMax (fun x : ∀ j, G_true.A j => ∑ j : Fin n, G_bid.U x j) + ∑ j : Fin n, ε j := by
    rw [← finMax_add_const]
    refine finMax_mono fun x => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have he := (henc x j).2
    have hs := hspr x j
    dsimp only [G_bid, bidAskCautiousGame]
    linarith
  have _ := hτ
  linarith

/-- **Exact `n = 2` Unilateral Cell-Wise Midpoint vs. Cautious Tradeoff**:
Against an infinitely smart Alice (`G_bid.u₁ = G_true.u₁ = G_ask.u₁`) with Slow Bob's cell-wise
Bid-Ask envelope `G_bid.u₂ a b ≤ G_true.u₂ a b ≤ G_ask.u₂ a b` and spread
`G_ask.u₂ a b - G_bid.u₂ a b ≤ ε`, define the cell-wise midpoint game
`G_mid.u₂ a b := (G_bid.u₂ a b + G_ask.u₂ a b) / 2`. Then:
1. **Midpoint cuts Bob's worst-case ROSE distortion** from `3/2 * ε` down to **`1 * ε`**
   (`|rose2₂ G_true - rose2₂ G_mid| ≤ ε`) while keeping `|rose2₁ G_true - rose2₁ G_mid| ≤ ε`,
2. **Cautious preserves zero downside surprise** (`G_bid.u₂ a b ≤ G_true.u₂ a b`), whereas
   **Midpoint** exposes Bob to up to `ε / 2` downside surprise (`G_mid.u₂ - G_true.u₂ ≤ ε / 2`)! -/
theorem twoPlayer_unilateral_midpoint_vs_cautious_tradeoff
    {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G_true G_bid G_ask : TwoPlayerGame A B R) {ε : R}
    (h1b : ∀ a b, G_bid.u₁ a b = G_true.u₁ a b)
    (h2lo : ∀ a b, G_bid.u₂ a b ≤ G_true.u₂ a b)
    (h2hi : ∀ a b, G_true.u₂ a b ≤ G_ask.u₂ a b)
    (hspr : ∀ a b, G_ask.u₂ a b - G_bid.u₂ a b ≤ ε) :
    let G_mid : TwoPlayerGame A B R :=
      { u₁ := G_bid.u₁, u₂ := fun a b => (G_bid.u₂ a b + G_ask.u₂ a b) / 2 }
    |rose2₂ G_true - rose2₂ G_mid| ≤ ε ∧
    |rose2₁ G_true - rose2₁ G_mid| ≤ ε ∧
    (∀ a b, G_bid.u₂ a b ≤ G_true.u₂ a b) ∧
    (∀ a b, G_mid.u₂ a b - G_true.u₂ a b ≤ ε / 2) := by
  intro G_mid
  have h2mid : ∀ a b, |G_true.u₂ a b - G_mid.u₂ a b| ≤ ε / 2 := fun a b => by
    rw [abs_le]
    dsimp only [G_mid]
    constructor <;> linarith [h2lo a b, h2hi a b, hspr a b]
  have hM : |maxSurplus G_true - maxSurplus G_mid| ≤ ε / 2 := by
    refine abs_finMax_sub_le fun p => ?_
    have h1p := h1b p.1 p.2
    have h2p := abs_le.mp (h2mid p.1 p.2)
    dsimp only [G_mid] at h2p ⊢
    rw [abs_le]; constructor <;> linarith
  have hI2 : |initROSE₂ G_true - initROSE₂ G_mid| ≤ ε / 2 := by
    refine abs_finMax_sub_le fun b => ?_
    unfold extractSurp₂
    have hA_eq : finMax (fun a => G_true.u₁ a b) = finMax (fun a => G_mid.u₁ a b) := by
      congr 1; funext a; exact (h1b a b).symm
    have hS : |finMax (fun a => G_true.u₁ a b + G_true.u₂ a b) -
        finMax (fun a => G_mid.u₁ a b + G_mid.u₂ a b)| ≤ ε / 2 := by
      refine abs_finMax_sub_le fun a => ?_
      have h1a := h1b a b
      have h2a := abs_le.mp (h2mid a b)
      dsimp only [G_mid] at h2a ⊢
      rw [abs_le]; constructor <;> linarith
    have hS' := abs_le.mp hS
    rw [abs_le]; constructor <;> linarith
  have hI1 : |initROSE₁ G_true - initROSE₁ G_mid| ≤ ε := by
    refine abs_finMax_sub_le fun a => ?_
    unfold extractSurp₁
    have hS : |finMax (fun b => G_true.u₁ a b + G_true.u₂ a b) -
        finMax (fun b => G_mid.u₁ a b + G_mid.u₂ a b)| ≤ ε / 2 := by
      refine abs_finMax_sub_le fun b => ?_
      have h1a := h1b a b
      have h2a := abs_le.mp (h2mid a b)
      dsimp only [G_mid] at h2a ⊢
      rw [abs_le]; constructor <;> linarith
    have hB : |finMax (fun b => G_true.u₂ a b) - finMax (fun b => G_mid.u₂ a b)| ≤ ε / 2 :=
      abs_finMax_sub_le fun b => h2mid a b
    have hS' := abs_le.mp hS
    have hB' := abs_le.mp hB
    rw [abs_le]; constructor <;> linarith
  have hMb := abs_le.mp hM
  have hI1b := abs_le.mp hI1
  have hI2b := abs_le.mp hI2
  have hcft := rose2_closed_form G_true
  have hcfm := rose2_closed_form G_mid
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, h2lo, fun a b => ?_⟩
  · linarith [hcft.2, hcfm.2]
  · linarith [hcft.2, hcfm.2]
  · linarith [hcft.1, hcfm.1]
  · linarith [hcft.1, hcfm.1]
  · dsimp only [G_mid]; linarith [h2lo a b, hspr a b]

/-- **Heterogeneous-Compute `N`-Player Bid-Ask Incomplete-Cone ROSE Sensitivity (`ℝ`-free)**:
Lifts `roseVal_heterogeneous_lipschitz` directly to `NPlayerConeGame n R`: when player `j`'s
Bid-Ask spread is at most `ε j ≥ 0` and `[bid_t, ask_t]` encloses EVERY completion `κ` of `G_cone`:
1. Day-`t` cautious ROSE tracks `cautiousRoseVal`, `coneRoseLower`, and `coneRoseUpper` within
   `2^n * ∑ j, ε j` (eliminating the factor `n` against `(n - 1)` infinitely smart opponents!),
2. Day-`t` midpoint ROSE sharpens the heterogeneous bound by an exact factor of `2`:
   `2^n * (∑ j, ε j / 2)`! -/
theorem bidAsk_heterogeneous_coneRose_lipschitz
    (G_cone : NPlayerConeGame n R) (M : BidAskMarket Φ R)
    (pay : (∀ j, G_cone.A j) → Fin n → Φ) (t : ℕ) (ε : Fin n → R) (hε : ∀ j, 0 ≤ ε j)
    (henc : ∀ (κ : ∀ j, G_cone.ι j), BidAskEncloses M pay t (G_cone.atCompletion κ).U)
    (hspr : ∀ x j, M.ask t (pay x j) - M.bid t (pay x j) ≤ ε j) (i : Fin n) :
    |roseVal (bidAskCautiousGame G_cone.A M pay t) i - cautiousRoseVal G_cone i| ≤
      (2 : R) ^ n * (∑ j : Fin n, ε j) ∧
    |roseVal (bidAskCautiousGame G_cone.A M pay t) i - coneRoseLower G_cone i| ≤
      (2 : R) ^ n * (∑ j : Fin n, ε j) ∧
    |roseVal (bidAskCautiousGame G_cone.A M pay t) i - coneRoseUpper G_cone i| ≤
      (2 : R) ^ n * (∑ j : Fin n, ε j) ∧
    |roseVal (bidAskMidGame G_cone.A M pay t) i - cautiousRoseVal G_cone i| ≤
      (2 : R) ^ n * (∑ j : Fin n, ε j / 2) ∧
    |roseVal (bidAskMidGame G_cone.A M pay t) i - coneRoseLower G_cone i| ≤
      (2 : R) ^ n * (∑ j : Fin n, ε j / 2) ∧
    |roseVal (bidAskMidGame G_cone.A M pay t) i - coneRoseUpper G_cone i| ≤
      (2 : R) ^ n * (∑ j : Fin n, ε j / 2) := by
  let W_triv : Unit → Equiv.Perm (Fin n) → R := fun _ _ => (1 : R) / ((n.factorial : ℕ) : R)
  have hW_triv : ∀ α : Unit, IsOrderDist (W_triv α) := fun _ => by
    have hpos : (0 : R) < ((n.factorial : ℕ) : R) := by exact_mod_cast Nat.factorial_pos n
    refine ⟨fun _ => div_nonneg zero_le_one hpos.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hpos.ne']
  have hcaut_enc : BidAskEncloses M pay t G_cone.cautiousGame.U := fun x j => by
    constructor
    · unfold NPlayerConeGame.cautiousGame
      rw [le_finMin_iff]
      intro r
      let κ : ∀ l, G_cone.ι l := fun l =>
        if h : l = j then h ▸ r else Classical.arbitrary (G_cone.ι l)
      simpa [NPlayerConeGame.atCompletion, κ] using (henc κ x j).1
    · unfold NPlayerConeGame.cautiousGame
      let κ : ∀ l, G_cone.ι l := fun l => Classical.arbitrary (G_cone.ι l)
      exact le_trans (finMin_le _ (κ j)) (henc κ x j).2
  have hcaut_diff : ∀ U : (∀ j, G_cone.A j) → Fin n → R, BidAskEncloses M pay t U →
      ∀ x j, |M.bid t (pay x j) - U x j| ≤ ε j := fun U hU x j => by
    rw [abs_le]; constructor <;> linarith [(hU x j).1, (hU x j).2, hspr x j]
  have hmid_diff : ∀ U : (∀ j, G_cone.A j) → Fin n → R, BidAskEncloses M pay t U →
      ∀ x j, |(M.bid t (pay x j) + M.ask t (pay x j)) / 2 - U x j| ≤ ε j / 2 := fun U hU x j => by
    rw [abs_le]; constructor <;> linarith [(hU x j).1, (hU x j).2, hspr x j]
  have hε2 : ∀ j, 0 ≤ ε j / 2 := fun j => by linarith [hε j]
  have hc_per : ∀ κ : ∀ j, G_cone.ι j,
      |roseVal (bidAskCautiousGame G_cone.A M pay t) i - roseVal (G_cone.atCompletion κ) i| ≤
        (2 : R) ^ n * (∑ j : Fin n, ε j) := fun κ =>
    (roseVal_heterogeneous_lipschitz G_cone.A _ (G_cone.atCompletion κ).U ε hε
      (hcaut_diff _ (henc κ)) W_triv hW_triv i).2.1
  have hm_per : ∀ κ : ∀ j, G_cone.ι j,
      |roseVal (bidAskMidGame G_cone.A M pay t) i - roseVal (G_cone.atCompletion κ) i| ≤
        (2 : R) ^ n * (∑ j : Fin n, ε j / 2) := fun κ =>
    (roseVal_heterogeneous_lipschitz G_cone.A _ (G_cone.atCompletion κ).U (fun j => ε j / 2) hε2
      (hmid_diff _ (henc κ)) W_triv hW_triv i).2.1
  refine ⟨(roseVal_heterogeneous_lipschitz G_cone.A _ G_cone.cautiousGame.U ε hε
      (hcaut_diff _ hcaut_enc) W_triv hW_triv i).2.1, ?_, ?_,
    (roseVal_heterogeneous_lipschitz G_cone.A _ G_cone.cautiousGame.U (fun j => ε j / 2) hε2
      (hmid_diff _ hcaut_enc) W_triv hW_triv i).2.1, ?_, ?_⟩
  · obtain ⟨κ₀, hκ₀⟩ := finMin_exists (fun κ : ∀ j, G_cone.ι j => roseVal (G_cone.atCompletion κ) i)
    unfold coneRoseLower; rw [hκ₀]; exact hc_per κ₀
  · obtain ⟨κ₀, hκ₀⟩ := finMax_exists (fun κ : ∀ j, G_cone.ι j => roseVal (G_cone.atCompletion κ) i)
    unfold coneRoseUpper; rw [hκ₀]; exact hc_per κ₀
  · obtain ⟨κ₀, hκ₀⟩ := finMin_exists (fun κ : ∀ j, G_cone.ι j => roseVal (G_cone.atCompletion κ) i)
    unfold coneRoseLower; rw [hκ₀]; exact hm_per κ₀
  · obtain ⟨κ₀, hκ₀⟩ := finMax_exists (fun κ : ∀ j, G_cone.ι j => roseVal (G_cone.atCompletion κ) i)
    unfold coneRoseUpper; rw [hκ₀]; exact hm_per κ₀

/-- **Simultaneous Sharpness Witness (`3/2` for Cautious AND `1` for Midpoint Are Both Exact!)**:
On the EXACT same 2×2 game for every `ε > 0` over any ordered field `R`, with
`G_ask.u₂ = G_bid.u₂ + ε` and midpoint `G_mid.u₂ = G_bid.u₂ + ε / 2`:
* Cautious attains exact **`rose2₂ G_true - rose2₂ G_bid = (3 / 2) * ε`**, AND
* Midpoint attains exact **`rose2₂ G_true - rose2₂ G_mid = 1 * ε`**! -/
theorem twoPlayer_unilateral_cautious_and_midpoint_simultaneous_sharp {ε : R} (hε : 0 < ε) :
    ∃ G_true G_bid : TwoPlayerGame Bool Bool R,
      let G_mid : TwoPlayerGame Bool Bool R :=
        { u₁ := G_bid.u₁, u₂ := fun a b => G_bid.u₂ a b + ε / 2 }
      (∀ a b, G_bid.u₁ a b = G_true.u₁ a b) ∧
      (∀ a b, G_bid.u₂ a b ≤ G_true.u₂ a b ∧ G_true.u₂ a b ≤ G_bid.u₂ a b + ε) ∧
      rose2₂ G_true - rose2₂ G_bid = (3 / 2) * ε ∧
      rose2₂ G_true - rose2₂ G_mid = ε := by
  obtain ⟨G_true, G_bid, h1, h2, ht, hb, hdiff⟩ := twoPlayer_unilateral_three_halves_sharp hε
  let G_mid : TwoPlayerGame Bool Bool R :=
    { u₁ := G_bid.u₁, u₂ := fun a b => G_bid.u₂ a b + ε / 2 }
  have hM : maxSurplus G_mid = maxSurplus G_bid + ε / 2 := by
    unfold maxSurplus
    have h : (fun p : Bool × Bool => G_mid.u₁ p.1 p.2 + G_mid.u₂ p.1 p.2) =
        (fun p : Bool × Bool => (G_bid.u₁ p.1 p.2 + G_bid.u₂ p.1 p.2) + ε / 2) := by
      funext p; dsimp only [G_mid]; ring
    rw [h, finMax_add_const]
  have hI2 : initROSE₂ G_mid = initROSE₂ G_bid + ε / 2 := by
    unfold initROSE₂
    have h : extractSurp₂ G_mid = fun b => extractSurp₂ G_bid b + ε / 2 := by
      funext b; unfold extractSurp₂
      have hs : (fun a => G_mid.u₁ a b + G_mid.u₂ a b) =
          (fun a => (G_bid.u₁ a b + G_bid.u₂ a b) + ε / 2) := by
        funext a; dsimp only [G_mid]; ring
      rw [hs, finMax_add_const]; dsimp only [G_mid]; ring
    rw [h, finMax_add_const]
  have hI1 : initROSE₁ G_mid = initROSE₁ G_bid := by
    unfold initROSE₁; congr 1; funext a; unfold extractSurp₁
    have hs : (fun b => G_mid.u₁ a b + G_mid.u₂ a b) =
        (fun b => (G_bid.u₁ a b + G_bid.u₂ a b) + ε / 2) := by
      funext b; dsimp only [G_mid]; ring
    rw [hs, finMax_add_const, finMax_add_const]; ring
  have hmid_val : rose2₂ G_mid = rose2₂ G_bid + ε / 2 := by
    rw [(rose2_closed_form G_mid).2, (rose2_closed_form G_bid).2, hM, hI2, hI1]; ring
  refine ⟨G_true, G_bid, h1, h2, hdiff, ?_⟩
  change rose2₂ G_true - rose2₂ G_mid = ε
  linarith [ht, hb, hmid_val]

end HeterogeneousComputeROSE

/-! ## §3. Multi-Claim Vector Performative Extrapolation & Leontief Causal Insulation -/

section VectorPerformativeLeontief

variable {I R : Type*} [Fintype I]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Exact Support Characterization of the Algebraic Leontief Resolvent
(`0 < R_{ij} ↔ CarePath`)**:
For any finite issue/agent set `I` and nonnegative strictly row-contractive coupling matrix
`Λ : I → I → R`, the resolvent entry `resolventCoeff Λ hΛ i j` is strictly positive **if and only
if** there is a directed positive-weight path `CarePath Λ i j` from `i` to `j` (and vanishes
identically whenever `¬ CarePath Λ i j`)! -/
theorem resolventCoeff_pos_iff_carePath [DecidableEq I] {Λ : I → I → R}
    (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : I, Λ i j < 1) (i j : I) :
    0 < resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j ↔ CarePath Λ i j := by
  have hΛ := isStrictRowContractive_of_nonneg hnn hsub
  constructor
  · intro hpos
    by_contra hno
    classical
    let T : Finset I := Finset.univ.filter (fun k => ¬ CarePath Λ k j)
    have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hno⟩
    have hTne : T.Nonempty := ⟨i, hiT⟩
    obtain ⟨k₀, hk₀T, hk₀max⟩ :=
      Finset.exists_max_image T (fun k => resolventCoeff Λ hΛ k j) hTne
    have hk₀_no : ¬ CarePath Λ k₀ j := (Finset.mem_filter.mp hk₀T).2
    have hk₀_ne : k₀ ≠ j := fun h => hk₀_no (h ▸ Relation.ReflTransGen.refl)
    have hk₀_eq : resolventCoeff Λ hΛ k₀ j =
        ∑ l : I, Λ k₀ l * resolventCoeff Λ hΛ l j := by
      have h := interdepSolve_eq hΛ (fun m => if m = j then (1 : R) else 0) k₀
      simp only [hk₀_ne, ↓reduceIte, zero_add] at h
      exact h
    have hzero_out : ∀ l : I, l ∉ T → Λ k₀ l = 0 := by
      intro l hl
      have hpath_l : CarePath Λ l j := by
        by_contra hnl
        exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hnl⟩)
      by_contra hne0
      have hpos_edge : 0 < Λ k₀ l := lt_of_le_of_ne (hnn k₀ l) (Ne.symm hne0)
      exact hk₀_no (Relation.ReflTransGen.head hpos_edge hpath_l)
    have hsum_le : ∑ l : I, Λ k₀ l * resolventCoeff Λ hΛ l j ≤
        (∑ l : I, Λ k₀ l) * resolventCoeff Λ hΛ k₀ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hlT : l ∈ T
      · exact mul_le_mul_of_nonneg_left (hk₀max l hlT) (hnn k₀ l)
      · rw [hzero_out l hlT, zero_mul, zero_mul]
    have hM_pos : 0 < resolventCoeff Λ hΛ k₀ j := lt_of_lt_of_le hpos (hk₀max i hiT)
    have hlt : (∑ l : I, Λ k₀ l) * resolventCoeff Λ hΛ k₀ j < resolventCoeff Λ hΛ k₀ j := by
      have h1 : 0 < (1 - ∑ l : I, Λ k₀ l) * resolventCoeff Λ hΛ k₀ j :=
        mul_pos (sub_pos.mpr (hsub k₀)) hM_pos
      linarith
    linarith
  · exact resolventCoeff_pos_of_carePath hnn hsub

/-- Converse form: `resolventCoeff Λ hΛ i j = 0 ↔ ¬ CarePath Λ i j`. -/
theorem resolventCoeff_eq_zero_iff_not_carePath [DecidableEq I] {Λ : I → I → R}
    (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : I, Λ i j < 1) (i j : I) :
    resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j = 0 ↔ ¬ CarePath Λ i j := by
  have hge := resolventCoeff_nonneg hnn hsub i j
  rw [← resolventCoeff_pos_iff_carePath hnn hsub i j]
  constructor
  · intro h0; linarith
  · intro hnp; exact le_antisymm (not_lt.mp hnp) hge

/-- **Multi-Claim Vector Performative Equilibrium**: `|Y pStar i - pStar i| ≤ ε i` for every
normative issue `i : I`. -/
def IsVectorEpsPerfEquilibrium (Y : (I → R) → (I → R)) (ε pStar : I → R) : Prop :=
  ∀ i : I, |Y pStar i - pStar i| ≤ ε i

/-- **Master Algebraic Leontief Subsolution Principle (`leontief_subsolution_le`, `ℝ`-free)**:
For ANY finite index set `I`, ANY nonnegative strictly row-contractive matrix `Λ : I → I → R`,
and ANY vectors `e, b : I → R` satisfying the linear inequality `∀ i, e i ≤ b i + ∑ j, Λ i j * e j`,
every coordinate is bounded by the exact Leontief resolvent sum:
`∀ i, e i ≤ ∑ j, resolventCoeff Λ hΛ i j * b j`! -/
theorem leontief_subsolution_le [DecidableEq I]
    {Λ : I → I → R} (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : I, Λ i j < 1)
    {e b : I → R} (hle : ∀ i : I, e i ≤ b i + ∑ j : I, Λ i j * e j) (i : I) :
    e i ≤ ∑ j : I, resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * b j := by
  have hΛ := isStrictRowContractive_of_nonneg hnn hsub
  let u : I → R := interdepSolve Λ hΛ b
  let slack : I → R := fun k => b k - (e k - ∑ j : I, Λ k j * e j)
  have hslack_nn : ∀ k : I, 0 ≤ slack k := fun k => by dsimp only [slack]; linarith [hle k]
  have hdiff_eq : ∀ k : I, (u k - e k) = slack k + ∑ j : I, Λ k j * (u j - e j) := fun k => by
    have hu := interdepSolve_eq hΛ b k
    dsimp only [u, slack]
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hdiff_nn := interdep_nonneg_of_nonneg hnn hsub hslack_nn hdiff_eq i
  have hsum : u i = ∑ j : I, resolventCoeff Λ hΛ i j * b j := interdepSolve_eq_sum_resolvent hΛ b i
  linarith

/-- **Dual Algebraic Leontief Supersolution Principle (`leontief_supersolution_ge`, `ℝ`-free)**:
If `∀ i, b i + ∑ j, Λ i j * e j ≤ e i`, then `∀ i, ∑ j, resolventCoeff Λ hΛ i j * b j ≤ e i`. -/
theorem leontief_supersolution_ge [DecidableEq I]
    {Λ : I → I → R} (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : I, Λ i j < 1)
    {e b : I → R} (hge : ∀ i : I, b i + ∑ j : I, Λ i j * e j ≤ e i) (i : I) :
    ∑ j : I, resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * b j ≤ e i := by
  have h := leontief_subsolution_le hnn hsub (e := fun k => -e k) (b := fun k => -b k)
    (fun k => by
      have hk := hge k
      have hneg : ∑ j : I, Λ k j * -e j = -(∑ j : I, Λ k j * e j) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      linarith) i
  have hneg_sum : ∑ j : I,
      resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * -b j =
      -(∑ j : I, resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * b j) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- **Master `1`-Lipschitz Lyapunov Leontief Performative Drift Theorem (`ℝ`-free)**:
Unifies sharp-target drift, interval-cone drift, and one-sided safety-floor preservation into ONE
general theorem! For **ANY** family of `1`-Lipschitz per-issue discrepancy functionals
`φ : I → R → R` (`∀ i x y, φ i x ≤ φ i y + |x - y|`), ANY nonnegative strictly row-contractive
spillover matrix `Λ`, and ANY vector `ε`-performative equilibrium `pStar` satisfying
`∀ i, φ i (Y pStar i) ≤ ∑ j, Λ i j * φ j (pStar j) + δ i`:
`φ i (pStar i) ≤ ∑ j, resolventCoeff Λ hΛ i j * (ε j + δ j)`! -/
theorem multiClaim_lyapunov_leontief_drift_bound [DecidableEq I]
    {Λ : I → I → R} (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : I, Λ i j < 1)
    {Y : (I → R) → (I → R)} (φ : I → R → R)
    (hφ_lip : ∀ i x y, φ i x ≤ φ i y + |x - y|)
    {δ ε pStar : I → R}
    (hanch : ∀ i : I, φ i (Y pStar i) ≤ ∑ j : I, Λ i j * φ j (pStar j) + δ i)
    (heq : IsVectorEpsPerfEquilibrium Y ε pStar) (i : I) :
    φ i (pStar i) ≤
      ∑ j : I, resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * (ε j + δ j) :=
  leontief_subsolution_le hnn hsub (e := fun k => φ k (pStar k)) (b := fun k => ε k + δ k)
    (fun k => by
      have hlip := hφ_lip k (pStar k) (Y pStar k)
      rw [abs_sub_comm] at hlip
      linarith [heq k, hanch k]) i

/-- **Master Lyapunov Causal Insulation Theorem (`ℝ`-free)**:
For ANY nonnegative `1`-Lipschitz discrepancy family `φ : I → R → R`, if every issue `j` reachable
from `i` via `CarePath Λ i j` has `ε j = 0 ∧ δ j = 0`, then `φ i (pStar i) = 0` IDENTICALLY! -/
theorem multiClaim_lyapunov_causal_insulation
    {Λ : I → I → R} (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : I, Λ i j < 1)
    {Y : (I → R) → (I → R)} (φ : I → R → R)
    (hφ_nn : ∀ i x, 0 ≤ φ i x) (hφ_lip : ∀ i x y, φ i x ≤ φ i y + |x - y|)
    {δ ε pStar : I → R}
    (hanch : ∀ k : I, φ k (Y pStar k) ≤ ∑ j : I, Λ k j * φ j (pStar j) + δ k)
    (heq : IsVectorEpsPerfEquilibrium Y ε pStar) (i : I)
    (hins : ∀ j : I, CarePath Λ i j → ε j = 0 ∧ δ j = 0) :
    φ i (pStar i) = 0 := by
  classical
  have hle := multiClaim_lyapunov_leontief_drift_bound hnn hsub φ hφ_lip hanch heq i
  have hzero :
      ∑ j : I, resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * (ε j + δ j) =
        0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hp : CarePath Λ i j
    · obtain ⟨h1, h2⟩ := hins j hp
      rw [h1, h2, add_zero, mul_zero]
    · rw [(resolventCoeff_eq_zero_iff_not_carePath hnn hsub i j).mpr hp, zero_mul]
  rw [hzero] at hle
  exact le_antisymm hle (hφ_nn i (pStar i))

/-- **Multi-Claim Leontief Performative Drift Bound (`ℝ`-free, Componentwise Exact!)**:
Sharp-target specialization of `multiClaim_lyapunov_leontief_drift_bound`
(`φ i x = |x - v_true i|`). -/
theorem multiClaim_leontief_drift_bound [DecidableEq I]
    {Λ : I → I → R} (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : I, Λ i j < 1)
    {Y : (I → R) → (I → R)} {v_true δ ε pStar : I → R}
    (hanch : ∀ i : I, |Y pStar i - v_true i| ≤ ∑ j : I, Λ i j * |pStar j - v_true j| + δ i)
    (heq : IsVectorEpsPerfEquilibrium Y ε pStar) (i : I) :
    |pStar i - v_true i| ≤
      ∑ j : I, resolventCoeff Λ (isStrictRowContractive_of_nonneg hnn hsub) i j * (ε j + δ j) :=
  multiClaim_lyapunov_leontief_drift_bound hnn hsub (fun k x => |x - v_true k|)
    (fun k x y => by
      have h : x - v_true k = (x - y) + (y - v_true k) := by ring
      rw [h]; linarith [abs_add_le (x - y) (y - v_true k)])
    hanch heq i

/-- **Exact Causal Insulation Corollary (`multiClaim_causal_insulation_zero_drift`)**:
Sharp-target specialization of `multiClaim_lyapunov_causal_insulation`. -/
theorem multiClaim_causal_insulation_zero_drift
    {Λ : I → I → R} (hnn : ∀ i j, 0 ≤ Λ i j) (hsub : ∀ i, ∑ j : I, Λ i j < 1)
    {Y : (I → R) → (I → R)} {v_true δ ε pStar : I → R}
    (hanch : ∀ k : I, |Y pStar k - v_true k| ≤ ∑ j : I, Λ k j * |pStar j - v_true j| + δ k)
    (heq : IsVectorEpsPerfEquilibrium Y ε pStar) (i : I)
    (hins : ∀ j : I, CarePath Λ i j → ε j = 0 ∧ δ j = 0) :
    pStar i = v_true i := by
  have h0 := multiClaim_lyapunov_causal_insulation hnn hsub (fun k x => |x - v_true k|)
    (fun _ _ => abs_nonneg _)
    (fun k x y => by
      have h : x - v_true k = (x - y) + (y - v_true k) := by ring
      rw [h]; linarith [abs_add_le (x - y) (y - v_true k)])
    hanch heq i hins
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- **Uniform `ℓ_∞` Multi-Claim Drift Bound**:
Whenever every row sum of `Λ` satisfies `∑ j, Λ i j ≤ lam < 1`, every issue `i` satisfies
`|pStar i - v_true i| ≤ M / (1 - lam)` for any upper bound `M` on `ε j + δ j` (`0 ≤ M`). -/
theorem multiClaim_linf_drift_bound [Nonempty I]
    {Λ : I → I → R} (hnn : ∀ i j, 0 ≤ Λ i j) {lam M : R}
    (hlam1 : lam < 1) (hrow : ∀ i, ∑ j : I, Λ i j ≤ lam)
    {Y : (I → R) → (I → R)} {v_true δ ε pStar : I → R}
    (hanch : ∀ k : I, |Y pStar k - v_true k| ≤ ∑ j : I, Λ k j * |pStar j - v_true j| + δ k)
    (heq : IsVectorEpsPerfEquilibrium Y ε pStar)
    (hM : ∀ j : I, ε j + δ j ≤ M) (i : I) :
    |pStar i - v_true i| ≤ M / (1 - lam) := by
  let e : I → R := fun k => |pStar k - v_true k|
  obtain ⟨k₀, hk₀⟩ := finMax_exists e
  have htri : e k₀ ≤ (ε k₀ + δ k₀) + ∑ j : I, Λ k₀ j * e j := by
    have h1 : |pStar k₀ - v_true k₀| ≤ |Y pStar k₀ - pStar k₀| + |Y pStar k₀ - v_true k₀| := by
      have hrew : pStar k₀ - v_true k₀ =
          -(Y pStar k₀ - pStar k₀) + (Y pStar k₀ - v_true k₀) := by ring
      rw [hrew]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith [heq k₀, hanch k₀]
  have hsum : ∑ j : I, Λ k₀ j * e j ≤ lam * e k₀ := by
    calc ∑ j : I, Λ k₀ j * e j
        ≤ ∑ j : I, Λ k₀ j * e k₀ :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hk₀ ▸ finMax_le_iff.mp le_rfl j) (hnn k₀ j)
      _ = (∑ j : I, Λ k₀ j) * e k₀ := (Finset.sum_mul ..).symm
      _ ≤ lam * e k₀ := mul_le_mul_of_nonneg_right (hrow k₀) (abs_nonneg _)
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hk₀_le : e k₀ ≤ M / (1 - lam) := by
    rw [le_div_iff₀ h1lam]
    nlinarith [hM k₀]
  exact le_trans (hk₀ ▸ le_finMax e i) hk₀_le

/-- **Echo-Chamber Phase Transition (`rowSum Λ = 1` vs. `rowSum Λ = lam < 1`)**:
On a 2-issue (`Bool`) reflective system with arbitrary unsteered truth `v_true : Bool → R`:
1. **At the boundary `rowSum Λ = 1` (`Y_echo p i := v_true i + (p (!i) - v_true (!i))`, reducing
   to mutual sycophancy `p (!i)` when `v_true` is constant):**
   EVERY uniformly shifted profile `fun i => v_true i + c` (`c : R` completely arbitrary!) is an
   exact `0`-error vector performative equilibrium — producing unbounded echo-chamber drift `|c|`!
2. **Below the boundary (`0 ≤ lam < 1`, `Y_anch p i := v_true i + lam * (p (!i) - v_true (!i))`):**
   EVERY `ε`-equilibrium `pStar` is uniquely pulled to `v_true` within `M / (1 - lam)` (and
   collapses identically to `pStar = v_true` when `ε = 0`)! -/
theorem echo_chamber_phase_transition (v_true : Bool → R) :
    (let Y_echo : (Bool → R) → (Bool → R) := fun p i => v_true i + (p (!i) - v_true (!i))
     ∀ c : R, IsVectorEpsPerfEquilibrium Y_echo (fun _ => 0) (fun i => v_true i + c)) ∧
    (∀ {lam M : R}, 0 ≤ lam → lam < 1 →
      let Y_anch : (Bool → R) → (Bool → R) :=
        fun p i => v_true i + lam * (p (!i) - v_true (!i))
      ∀ (ε pStar : Bool → R),
        IsVectorEpsPerfEquilibrium Y_anch ε pStar →
        (∀ j, ε j ≤ M) →
        ∀ i : Bool, |pStar i - v_true i| ≤ M / (1 - lam)) := by
  constructor
  · intro Y_echo c i
    dsimp only [Y_echo]
    have h : v_true i + (v_true (!i) + c - v_true (!i)) - (v_true i + c) = 0 := by ring
    rw [h, abs_zero]
  · intro lam M hlam0 hlam1 Y_anch ε pStar heq hM i
    let Λ : Bool → Bool → R := fun a b => if b = !a then lam else 0
    have hnn : ∀ a b, 0 ≤ Λ a b := fun a b => by
      dsimp only [Λ]; split_ifs <;> linarith
    have hrow : ∀ a, ∑ b : Bool, Λ a b ≤ lam := fun a => by
      cases a <;> simp [Λ]
    have hanch : ∀ k : Bool, |Y_anch pStar k - v_true k| ≤
        ∑ j : Bool, Λ k j * |pStar j - v_true j| + 0 := fun k => by
      have hrew : Y_anch pStar k - v_true k = lam * (pStar (!k) - v_true (!k)) := by
        dsimp only [Y_anch]; ring
      rw [hrew, abs_mul, abs_of_nonneg hlam0, add_zero]
      cases k <;> simp [Λ]
    exact multiClaim_linf_drift_bound hnn hlam1 hrow hanch heq
      (fun j => by simpa using hM j) i

end VectorPerformativeLeontief

/-! ## §4. Online Multi-Group Non-Lipschitz Performative `L1` Unsteered Value Recovery (`ℚ`) -/

section OnlinePerformativeRecovery

/-- **FLAGSHIP ONLINE NON-LIPSCHITZ `L1` UNSTEERED VALUE RECOVERY (`ℚ`-exact)**:
Directly invokes `PerformativeOmniprediction.performative_defensive_multicalibration_rat`:
For **EVERY** finite subgroup family `g : ι → ℕ → ℚ` (`0 ≤ g i t ≤ 1`), **EVERY** tent grid
size `m : ℕ`, **EVERY** finite horizon `T : ℕ`, **EVERY** performative environment
`Y : ℕ → ℚ → ℚ` mapping `[0, 1] → [0, 1]` (**ZERO Lipschitz or continuity assumption on `Y`!**),
and **EVERY** subgroup `i : ι` whose performative feedback obeys coupling `α` (`α ≠ 1`, covering
BOTH **suggestible** `0 ≤ α < 1` AND **contrarian / anti-inductive** `α < 0`!) around unsteered
value `v_true` with arbitrary time-varying/discontinuous residual shocks bounded by `δ ≥ 0`,
at the rounds the subgroup takes part in:
`∀ t < T, g i t ≠ 0 → ∀ p ∈ [0, 1], |Y t p - ((1 - α) * v_true + α * p)| ≤ δ`,
the executable `ℚ`-exact defensive forecaster `p := perfMultiCalForecast g m Y` achieves the
explicit finite-time subgroup-weighted `L1` recovery bound:
1. `|1 - α| * (∑ t : Fin T, g i t.1 * |p t.1 - v_true|) ≤`
   `  ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + |ι|) * T) + (2 * |1 - α| / (m + 1) + δ) * ∑ t, g i t`,
2. When `α ≠ 1` (so `|1 - α| > 0`), dividing through yields exact `L1` unsteered error
   `∑ t : Fin T, g i t.1 * |p t.1 - v_true| ≤`
   `  (ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + |ι|) * T) + δ * ∑ t, g i t) / |1 - α|`
   `  + (2 / (m + 1)) * ∑ t, g i t`! -/
theorem online_defensive_l1_recovers_unsteered_values {ι : Type*} [Fintype ι]
    {g : ι → ℕ → ℚ} (hg : ∀ j t, 0 ≤ g j t ∧ g j t ≤ 1) (m : ℕ)
    {Y : ℕ → ℚ → ℚ} (hY : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1) (T : ℕ)
    (i : ι) {v_true α δ : ℚ}
    (hshock : ∀ t : Fin T, g i t.1 ≠ 0 → ∀ p, 0 ≤ p → p ≤ 1 →
      |Y t.1 p - ((1 - α) * v_true + α * p)| ≤ δ) :
    let p := perfMultiCalForecast g m Y
    let G_sum : ℚ := ∑ t : Fin T, g i t.1
    |1 - α| * (∑ t : Fin T, g i t.1 * |p t.1 - v_true|) ≤
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ)) +
        (2 * |1 - α| / (m + 1 : ℚ) + δ) * G_sum ∧
    (α ≠ 1 →
      ∑ t : Fin T, g i t.1 * |p t.1 - v_true| ≤
        (ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ)) + δ * G_sum) /
          |1 - α| + (2 / (m + 1 : ℚ)) * G_sum) := by
  intro p G_sum
  have hm_pos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  have hcal := (performative_defensive_multicalibration_rat hg m hY T).2.2 i
  -- Step 1: Per-bin algebraic identity & triangle inequality
  have hbin : ∀ k : Fin (m + 2),
      |1 - α| * (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k|) ≤
        |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)| +
        (|1 - α| / (m + 1 : ℚ) + δ) * (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1)) := by
    intro k
    have hfactor :
        |1 - α| * (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k|) =
        |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * ((1 - α) * (v_true - gridPt m k))| := by
      have hnn_sum : 0 ≤ ∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) :=
        Finset.sum_nonneg fun t _ => mul_nonneg (hg i t.1).1 (tentWeight_nonneg m k (p t.1))
      rw [← Finset.sum_mul, ← Finset.sum_mul, abs_mul, abs_mul, abs_of_nonneg hnn_sum]
      ring
    rw [hfactor]
    have hid : ∀ t : Fin T,
        g i t.1 * tentWeight m k (p t.1) * ((1 - α) * (v_true - gridPt m k)) =
        g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1) +
        g i t.1 * tentWeight m k (p t.1) * ((1 - α) * (p t.1 - gridPt m k)) -
        g i t.1 * tentWeight m k (p t.1) *
          (Y t.1 (p t.1) - ((1 - α) * v_true + α * p t.1)) := fun t => by ring
    simp_rw [hid]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have htri1 :
        |(∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)) +
         (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * ((1 - α) * (p t.1 - gridPt m k))) -
         (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) *
           (Y t.1 (p t.1) - ((1 - α) * v_true + α * p t.1)))| ≤
        |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)| +
        |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * ((1 - α) * (p t.1 - gridPt m k))| +
        |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) *
          (Y t.1 (p t.1) - ((1 - α) * v_true + α * p t.1))| := by
      have h1 := abs_sub
        ((∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)) +
         (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * ((1 - α) * (p t.1 - gridPt m k))))
        (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) *
          (Y t.1 (p t.1) - ((1 - α) * v_true + α * p t.1)))
      have h2 := abs_add_le
        (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1))
        (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * ((1 - α) * (p t.1 - gridPt m k)))
      linarith
    have hterm2 :
        |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * ((1 - α) * (p t.1 - gridPt m k))| ≤
        (|1 - α| / (m + 1 : ℚ)) * (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1)) := by
      calc |∑ t : Fin T, _|
          ≤ ∑ t : Fin T, |g i t.1 * tentWeight m k (p t.1) * ((1 - α) * (p t.1 - gridPt m k))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin T, (|1 - α| / (m + 1 : ℚ)) * (g i t.1 * tentWeight m k (p t.1)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hgnn := (hg i t.1).1
            have htnn := tentWeight_nonneg m k (p t.1)
            have hw := tentWeight_mul_abs_sub_gridPt_le m k (p t.1)
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hgnn, abs_of_nonneg htnn]
            have h1 : g i t.1 * tentWeight m k (p t.1) * (|1 - α| * |p t.1 - gridPt m k|) =
                g i t.1 * |1 - α| * (tentWeight m k (p t.1) * |p t.1 - gridPt m k|) := by ring
            rw [h1]
            have h2 := mul_le_mul_of_nonneg_left hw (mul_nonneg hgnn (abs_nonneg (1 - α)))
            linarith [show g i t.1 * |1 - α| * (tentWeight m k (p t.1) / (m + 1 : ℚ)) =
                (|1 - α| / (m + 1 : ℚ)) * (g i t.1 * tentWeight m k (p t.1)) by ring]
        _ = (|1 - α| / (m + 1 : ℚ)) * (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1)) :=
            (Finset.mul_sum ..).symm
    have hterm3 :
        |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) *
          (Y t.1 (p t.1) - ((1 - α) * v_true + α * p t.1))| ≤
        δ * (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1)) := by
      calc |∑ t : Fin T, _|
          ≤ ∑ t : Fin T, |g i t.1 * tentWeight m k (p t.1) *
              (Y t.1 (p t.1) - ((1 - α) * v_true + α * p t.1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin T, δ * (g i t.1 * tentWeight m k (p t.1)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rcases eq_or_ne (g i t.1) 0 with h0 | h0
            · simp [h0]
            have hgnn := (hg i t.1).1
            have htnn := tentWeight_nonneg m k (p t.1)
            have hpu := perfMultiCalForecast_in_unit g m Y t.1
            have hsh := hshock t h0 (p t.1) hpu.1 hpu.2
            rw [abs_mul, abs_mul, abs_of_nonneg hgnn, abs_of_nonneg htnn]
            have h2 := mul_le_mul_of_nonneg_left hsh (mul_nonneg hgnn htnn)
            linarith
        _ = δ * (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1)) := (Finset.mul_sum ..).symm
    linarith [htri1, hterm2, hterm3]
  -- Step 2: Partition of unity relates `|p_t - v_true|` to bin centers `gridPt m k`
  have hpart_t : ∀ t : Fin T,
      g i t.1 * |p t.1 - v_true| ≤
        g i t.1 / (m + 1 : ℚ) +
        ∑ k : Fin (m + 2), g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k| := fun t => by
    have hpu := perfMultiCalForecast_in_unit g m Y t.1
    have hsum1 : ∑ k : Fin (m + 2), tentWeight m k (p t.1) = 1 := tentWeight_sum_one m hpu.1 hpu.2
    have hgnn := (hg i t.1).1
    have hrew : g i t.1 * |p t.1 - v_true| =
        ∑ k : Fin (m + 2), g i t.1 * tentWeight m k (p t.1) * |p t.1 - v_true| := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one]
    rw [hrew]
    have hle :
        ∑ k : Fin (m + 2), g i t.1 * tentWeight m k (p t.1) * |p t.1 - v_true| ≤
        ∑ k : Fin (m + 2),
          (g i t.1 * (tentWeight m k (p t.1) / (m + 1 : ℚ)) +
           g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k|) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have htri : |p t.1 - v_true| ≤ |p t.1 - gridPt m k| + |v_true - gridPt m k| := by
        have h : p t.1 - v_true = (p t.1 - gridPt m k) + (-(v_true - gridPt m k)) := by ring
        rw [h]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      have htnn := tentWeight_nonneg m k (p t.1)
      have hw := tentWeight_mul_abs_sub_gridPt_le m k (p t.1)
      have h1 := mul_le_mul_of_nonneg_left htri (mul_nonneg hgnn htnn)
      have h2 := mul_le_mul_of_nonneg_left hw hgnn
      linarith
    rw [Finset.sum_add_distrib] at hle
    have hsum_div : ∑ k : Fin (m + 2), g i t.1 * (tentWeight m k (p t.1) / (m + 1 : ℚ)) =
        g i t.1 / (m + 1 : ℚ) := by
      have hrew2 : ∀ k : Fin (m + 2),
          g i t.1 * (tentWeight m k (p t.1) / (m + 1 : ℚ)) =
          (g i t.1 / (m + 1 : ℚ)) * tentWeight m k (p t.1) := fun k => by ring
      simp_rw [hrew2]
      rw [← Finset.mul_sum, hsum1, mul_one]
    linarith
  -- Step 3: Sum over `t : Fin T` and swap `∑ t, ∑ k`
  have hsum_wt :
      ∑ k : Fin (m + 2), ∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) = G_sum := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hpu := perfMultiCalForecast_in_unit g m Y t.1
    rw [← Finset.mul_sum, tentWeight_sum_one m hpu.1 hpu.2, mul_one]
  have hmain :
      |1 - α| * (∑ t : Fin T, g i t.1 * |p t.1 - v_true|) ≤
        ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ)) +
          (2 * |1 - α| / (m + 1 : ℚ) + δ) * G_sum := by
    have h1 :
        ∑ t : Fin T, g i t.1 * |p t.1 - v_true| ≤
        G_sum / (m + 1 : ℚ) +
        ∑ k : Fin (m + 2), ∑ t : Fin T,
          g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k| := by
      calc ∑ t : Fin T, g i t.1 * |p t.1 - v_true|
          ≤ ∑ t : Fin T,
              (g i t.1 / (m + 1 : ℚ) +
               ∑ k : Fin (m + 2), g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k|) :=
            Finset.sum_le_sum fun t _ => hpart_t t
        _ = (∑ t : Fin T, g i t.1 / (m + 1 : ℚ)) +
            ∑ t : Fin T, ∑ k : Fin (m + 2),
              g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k| := Finset.sum_add_distrib
        _ = G_sum / (m + 1 : ℚ) +
            ∑ k : Fin (m + 2), ∑ t : Fin T,
              g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k| := by
            rw [← Finset.sum_div, Finset.sum_comm]
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (1 - α))
    rw [mul_add] at h2
    have h2_rhs :
        |1 - α| *
          (∑ k : Fin (m + 2), ∑ t : Fin T,
            g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k|) =
        ∑ k : Fin (m + 2),
          |1 - α| * (∑ t : Fin T,
            g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k|) :=
      Finset.mul_sum ..
    rw [h2_rhs] at h2
    have h3 :
        ∑ k : Fin (m + 2),
          |1 - α| * (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * |v_true - gridPt m k|) ≤
        (∑ k : Fin (m + 2),
          |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|) +
        (|1 - α| / (m + 1 : ℚ) + δ) * G_sum := by
      calc ∑ k : Fin (m + 2), _
          ≤ ∑ k : Fin (m + 2),
              (|∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)| +
               (|1 - α| / (m + 1 : ℚ) + δ) * (∑ t : Fin T, g i t.1 * tentWeight m k (p t.1))) :=
            Finset.sum_le_sum fun k _ => hbin k
        _ = (∑ k : Fin (m + 2),
              |∑ t : Fin T, g i t.1 * tentWeight m k (p t.1) * (Y t.1 (p t.1) - p t.1)|) +
            (|1 - α| / (m + 1 : ℚ) + δ) *
              (∑ k : Fin (m + 2), ∑ t : Fin T, g i t.1 * tentWeight m k (p t.1)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = _ := by rw [hsum_wt]
    have hring :
        |1 - α| * (G_sum / (m + 1 : ℚ)) + (|1 - α| / (m + 1 : ℚ) + δ) * G_sum =
        (2 * |1 - α| / (m + 1 : ℚ) + δ) * G_sum := by ring
    linarith [h2, h3, hcal, hring]
  refine ⟨hmain, fun hne => ?_⟩
  have hpos : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  rw [show (ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ)) + δ * G_sum) /
        |1 - α| + (2 / (m + 1 : ℚ)) * G_sum =
      (ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ)) +
        (2 * |1 - α| / (m + 1 : ℚ) + δ) * G_sum) / |1 - α| by field_simp [hpos.ne']; ring]
  rw [le_div_iff₀ hpos, mul_comm]
  exact hmain

/-- **Simultaneous Online `L1` Unsteered Recovery + Performative Omniprediction (`ℚ`-exact)**:
Packages `online_defensive_l1_recovers_unsteered_values` together with
`PerformativeOmniprediction.performative_omniprediction_rat`: a single executable forecaster
`p := perfMultiCalForecast g m Y` simultaneously (1) recovers unsteered values `v_true i` in `L1`
for every non-sycophantic subgroup `i` (`α i ≠ 1`), AND (2) guarantees vanishing average decision
regret across EVERY finite action set `A` and EVERY `[0, L]`-bounded downstream loss `ℓ`! -/
theorem online_defensive_recovers_and_omnipredicts
    {ι A : Type*} [Fintype ι] [Finite A]
    {g : ι → ℕ → ℚ} (hg : ∀ j t, 0 ≤ g j t ∧ g j t ≤ 1) (m : ℕ)
    {Y : ℕ → ℚ → ℚ} (hY : ∀ t p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t p ∧ Y t p ≤ 1) (T : ℕ)
    (i : ι) {v_true α δ : ℚ} (hα : α ≠ 1)
    (hshock : ∀ t : Fin T, g i t.1 ≠ 0 → ∀ p, 0 ≤ p → p ≤ 1 →
      |Y t.1 p - ((1 - α) * v_true + α * p)| ≤ δ)
    (ℓ : A → Bool → ℚ) {L : ℚ} (hL : ∀ a b, 0 ≤ ℓ a b ∧ ℓ a b ≤ L)
    (br : ℚ → A) (hbr : ∀ k : Fin (m + 2), IsBayesAct ℓ (gridPt m k) (br (gridPt m k))) :
    let p := perfMultiCalForecast g m Y
    let R := ratCeilSqrt (((m + 2 : ℕ) : ℚ) * (2 + (Fintype.card ι : ℚ)) * (T : ℚ))
    let G_sum : ℚ := ∑ t : Fin T, g i t.1
    ∑ t : Fin T, g i t.1 * |p t.1 - v_true| ≤
      (R + δ * G_sum) / |1 - α| + (2 / (m + 1 : ℚ)) * G_sum ∧
    ∀ a : A,
      ∑ t : Fin T,
          g i t.1 * (tentBayesLoss m ℓ br (p t.1) (Y t.1 (p t.1)) - affLoss ℓ a (Y t.1 (p t.1))) ≤
        (2 * L / (m + 1 : ℚ)) * (T : ℚ) + 2 * L * R := by
  classical
  have : Fintype A := Fintype.ofFinite A
  exact ⟨(online_defensive_l1_recovers_unsteered_values hg m hY T i hshock).2 hα,
    fun a => (performative_omniprediction_rat hg m hY T ℓ hL br hbr).1 i a⟩

/-- **Concrete `ℚ`-Exact Separation: Online Defensive `L1` Recovery vs. Greedy ERM on Contrarian /
Anti-Inductive Reflection (`antiInductiveMap p = 1 - p`)**:
With `α = -1`, `v_true = 1/2`, `δ = 0`, and constant unit group `g () t = 1`:
1. **Greedy ERM (`greedyPerfPred`)** oscillates `0, 1, 0, 1, ...`, suffering **exact linear `L1`
   distance `T / 2`** from `v_true = 1 / 2` AND **exact linear 0-1 decision regret `T / 2`**!
2. **Defensive Multicalibration (`perfMultiCalForecast`)** achieves explicit finite-time `L1`
   unsteered recovery
   `∑ t : Fin T, |p t.1 - 1 / 2| ≤ ratCeilSqrt (((m + 2 : ℕ) : ℚ) * 3 * T) / 2 + (2 / (m + 1)) * T`
   (e.g., for `m = 19, T = 10000`, average `L1` distance to `1 / 2` is `< 0.14`, whereas greedy
   ERM stays locked at `0.50` forever!). -/
theorem online_defensive_vs_greedy_contrarian_separation (m T : ℕ) :
    let Y_anti : ℕ → ℚ → ℚ := fun _ p => antiInductiveMap p
    let g_all : Unit → ℕ → ℚ := fun _ _ => 1
    let p_greedy := greedyPerfPred antiInductiveMap
    let p_def := perfMultiCalForecast g_all m Y_anti
    (∑ t : Fin T, |p_greedy t.1 - 1 / 2| = (T : ℚ) / 2 ∧
     ∑ t : Fin T,
       (affLoss zeroOneLoss (zeroOneBR (p_greedy t.1)) (antiInductiveMap (p_greedy t.1)) -
        affLoss zeroOneLoss (zeroOneBR (1 / 2)) (antiInductiveMap (1 / 2))) = (T : ℚ) / 2) ∧
    (∑ t : Fin T, |p_def t.1 - 1 / 2| ≤
      ratCeilSqrt (((m + 2 : ℕ) : ℚ) * 3 * (T : ℚ)) / 2 + (2 / (m + 1 : ℚ)) * (T : ℚ)) := by
  dsimp only
  refine ⟨⟨?_, (greedy_erm_fails_performative_linear_regret T).2.2.2.2.2.1⟩, ?_⟩
  · have hterm : ∀ t : Fin T,
        |greedyPerfPred antiInductiveMap t.1 - 1 / 2| = (1 / 2 : ℚ) := fun t => by
      rw [greedyPerfPred_antiInductive t.1]
      split_ifs <;> norm_num
    simp_rw [hterm]
    simp [div_eq_mul_inv]
  · have hg : ∀ (_ : Unit) (_ : ℕ), 0 ≤ (1 : ℚ) ∧ (1 : ℚ) ≤ 1 := fun _ _ => ⟨by norm_num, le_rfl⟩
    have hY : ∀ (_ : ℕ) (p : ℚ), 0 ≤ p → p ≤ 1 →
        0 ≤ antiInductiveMap p ∧ antiInductiveMap p ≤ 1 :=
      fun _ _ hp0 hp1 => antiInductiveMap_in_unit hp0 hp1
    have hshock : ∀ (_ : Fin T) (p : ℚ), 0 ≤ p → p ≤ 1 →
        |antiInductiveMap p - ((1 - (-1 : ℚ)) * (1 / 2) + (-1 : ℚ) * p)| ≤ 0 := fun _ p _ _ => by
      unfold antiInductiveMap
      have h : (1 - p) - ((1 - (-1 : ℚ)) * (1 / 2) + (-1 : ℚ) * p) = 0 := by ring
      rw [h, abs_zero]
    have hrec := (online_defensive_l1_recovers_unsteered_values (g := fun (_ : Unit) _ => (1 : ℚ))
      hg m hY T () (v_true := 1 / 2) (α := -1) (δ := 0) fun t _ => hshock t).2 (by norm_num)
    have hcard : (Fintype.card Unit : ℚ) = 1 := by norm_num
    have hsum : (∑ _t : Fin T, (1 : ℚ)) = (T : ℚ) := by simp
    have h12 : |(1 : ℚ) - (-1 : ℚ)| = 2 := by norm_num
    have hlhs : (∑ t : Fin T, (1 : ℚ) * |perfMultiCalForecast (fun (_ : Unit) _ => 1) m
        (fun _ => antiInductiveMap) t.1 - 1 / 2|) =
        ∑ t : Fin T, |perfMultiCalForecast (fun (_ : Unit) _ => 1) m
          (fun _ => antiInductiveMap) t.1 - 1 / 2| := by
      refine Finset.sum_congr rfl fun t _ => one_mul _
    rw [hlhs, hcard, hsum, h12] at hrec
    simpa [show (2 : ℚ) + 1 = 3 by norm_num] using hrec

end OnlinePerformativeRecovery

end Rati.Values

