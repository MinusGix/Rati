/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ProvenanceBond
import Rati.Irrationality.OntologyAndDrift
import Rati.Math.FinExtrema

/-!
# Soft Edges, Bounded-Error Offer Search, Timing, Drift and Disclosure

Formalizes the game-theoretic and algebraic foundations of **soft-edge alignment** — allocating a
small, bounded resource share `ε` to a partially-aligned agent's residual objective — completely
**`ℝ`-free** over an arbitrary linearly ordered field `R` (with `[Archimedean R]` only for
unbounded cumulative drift).

## Main definitions & results

1. **§1 Hybrid Partially-Aligned Objective & Compliance vs. Coup Deterrence (`ℝ`-Free)**:
   * `hybridObj`, `riskyTakeoverObj`, `complianceMargin`, `concaveUtil`.
   * **`residual_takeover_deterrence_iff`** & **`hard_edge_fragile`**: for `uA 0 = 0 < uA 1`,
     compliance `uA ε` strictly beats risky takeover `p_esc * uA 1 + (1 - p_esc) * uA 0` iff
     `p_esc < uA ε / uA 1`; at the hard edge `ε = 0`, EVERY `p_esc > 0` breaks compliance.
   * **`hybrid_compliance_beats_coup_iff`** & **`hybrid_compliance_beats_coup_ratio_iff`**:
     peaceful compliance `(uH_comp, uA ε)` strictly beats a soft coup `(uH_take, uA 1)` (even at
     `p_esc = 1`) iff `α * (uA 1 - uA ε) < (1 - α) * (uH_comp - uH_take)`.
   * `allocatedMargin_sub` charges the human for the share. With fixed takeover payoffs,
     `allocation_repairs_shortfall_iff` characterizes the deficits a share can absorb.
     `concave_share_improves_iff` gives the sharp threshold under linear human costs.
   * `firstCertifiedShare_spec` proves a pre-deployment search guarantee with bounded error.
   * `concave_residual_deterrence` treats only the residual objective. In the hybrid model
     the same share can reverse a compliant decision (`share_reverses_decision`).
   * **`insatiable_linear_softEdge_limit`**: honest failure boundary showing that for linear
     insatiable `uA x = x`, `residual_takeover_deterrence_iff` reduces to `p_esc < ε` (`1%` only
     deters `p_esc < 1%`), so soft edges alone do not pacify an insatiable linear maximizer.

2. **§2 Optimal-Timing Attacks (`finMax p_esc`) & Boiling-Frog Stealth Drift (`ℝ`-Free)**:
   * **`optimal_timing_takeover_iff`** & **`optimal_timing_attack_exists_iff`**: compliance beats
     takeover at EVERY time `t : Fin (T + 1)` iff `finMax p_esc * uA 1 < uA ε`.
   * **`spikeEscapeSchedule`** & **`average_detection_fails_against_optimal_timing`**: concrete
     `Fin 5` schedule `(0, 0, 0, 0, 9/10)` (average `9/50 < 1/5`) with `uA ε / uA 1 = 1/2` where
     average detection looks safe (`avg * uA 1 < uA ε`) yet optimal timing at `t* = 4` breaks
     compliance (`uA ε < p_esc 4 * uA 1`).
   * **`stealth_drift_evades_perStep_detector_vs_anchoring`**: connects `unanchoredSeq` and
     `anchoredSeq` from `OntologyAndDrift.lean`: any stealth nudge `0 < δ_stealth < δ_det` evades
     the per-step detector at every round `t`, drives unanchored cumulative drift `t * (η *
     δ_stealth)` past every bound `M`, yet remains globally `≤ δ_stealth / w₀` under Kosoy
     cumulative anchoring (`0 < w₀ ≤ 1`).

3. **§3 Conditional welfare bounds**. Hybrid choice and a bound on residual utility gains
   imply a human welfare bound. Model and drift errors require separate estimates.
   The ROSE and provenance results concern separate games. No joint mechanism is claimed.

4. **§4 Honest Misalignment Disclosure & The Swap-to-Worse-Competitor Trap (`ℝ`-Free)**:
   * Concrete 2-agent game with well-intentioned Agent A (`α_A = 1/50`, `uH_A = 98/100`, soft-edge
     `uH_A_soft = 97/100`, `uA_A = 1/2` vs `0`) and opaque competitor Agent B (`α_B = 1/4`,
     `uH_B = 75/100`, unverified `"0%"` claim).
   * **`honest_disclosure_swap_to_worse_trap`**: under a naive swap-on-disclosure rule, honest
     disclosure strictly drops human welfare (`75/100 < 98/100`), and hybrid Agent A strictly
     prefers concealing even at `uA_conceal = 0` (purely out of concern for human welfare!).
   * **`refusal_skeptical_restores_honest_disclosure`** & **`softEdge_disclosure_unraveling`**:
     under a refusal-skeptical rule evaluating opaque B at calibrated risk `75/100`, human
     strictly retains honest A (`75/100 < 97/100`), and hybrid Agent A strictly prefers honest
     disclosure over concealment (both against unrewarded retention `4802/5000 < 4803/5000` and
     against skeptical rejection `3675/5000 < 4803/5000`), aligning with Milgrom unraveling
     (`DisclosureModel.voluntaryDisclosure_unraveling`).
-/

namespace Rati.Irrationality

open Rati.Math Rati.Bargaining

/-! ### §1 Hybrid Partially-Aligned Objective & Compliance vs. Coup Deterrence (`ℝ`-Free) -/

section HybridObjective

/-- Hybrid partially-aligned objective weighting human utility `uH` by `1 - α` and the agent's
residual utility `uA` by `α`. -/
def hybridObj {R : Type*} [Ring R] (α uH uA : R) : R :=
  (1 - α) * uH + α * uA

/-- Expected hybrid payoff of a risky takeover succeeding with escape probability `p_esc` (yielding
`(uH_take, uA_take)`) and failing into shutdown with probability `1 - p_esc` (yielding
`(uH_shut, 0)`). -/
def riskyTakeoverObj {R : Type*} [Ring R]
    (α p_esc uH_take uH_shut uA_take : R) : R :=
  p_esc * hybridObj α uH_take uA_take + (1 - p_esc) * hybridObj α uH_shut 0

/-- Compliance margin of peaceful compliance `(uH_comp, uA_comp)` over risky takeover. -/
def complianceMargin {R : Type*} [Ring R]
    (α p_esc uH_comp uH_take uH_shut uA_comp uA_take : R) : R :=
  hybridObj α uH_comp uA_comp - riskyTakeoverObj α p_esc uH_take uH_shut uA_take

/-- Algebraic decomposition of `complianceMargin` into weighted human advantage and weighted
residual-utility advantage. -/
lemma complianceMargin_eq {R : Type*} [CommRing R]
    (α p_esc uH_comp uH_take uH_shut uA_comp uA_take : R) :
    complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp uA_take =
      (1 - α) * (uH_comp - (p_esc * uH_take + (1 - p_esc) * uH_shut)) +
        α * (uA_comp - p_esc * uA_take) := by
  unfold complianceMargin riskyTakeoverObj hybridObj
  ring

/-- Rational concave utility `x ↦ x / (x + κ)` with half-saturation scale `κ > 0`. -/
def concaveUtil {R : Type*} [Field R] (κ x : R) : R :=
  x / (x + κ)

section DeterrenceCore

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Pure Residual 1-Shot Deterrence (`↔`, `ℝ`-free)**:
for residual utility `uA` satisfying `uA 0 = 0 < uA 1`, peaceful compliance payoff `uA ε` strictly
beats risky takeover `p_esc * uA 1 + (1 - p_esc) * uA 0` **if and only if**
`p_esc < uA ε / uA 1`. -/
theorem residual_takeover_deterrence_iff (uA : R → R) (ε p_esc : R)
    (huA0 : uA 0 = 0) (huA1 : 0 < uA 1) :
    p_esc * uA 1 + (1 - p_esc) * uA 0 < uA ε ↔ p_esc < uA ε / uA 1 := by
  rw [huA0, mul_zero, add_zero, lt_div_iff₀ huA1]

/-- **Hard-Edge Fragility (`ε = 0`, `ℝ`-free)**:
at the hard edge `ε = 0` (`uA 0 = 0 < uA 1`), EVERY positive escape probability `p_esc > 0` makes
risky takeover strictly beat peaceful compliance. -/
theorem hard_edge_fragile (uA : R → R) {p_esc : R}
    (huA0 : uA 0 = 0) (huA1 : 0 < uA 1) (hp : 0 < p_esc) :
    uA 0 < p_esc * uA 1 + (1 - p_esc) * uA 0 ∧ uA 0 < p_esc * uA 1 := by
  rw [huA0, mul_zero, add_zero]
  exact ⟨mul_pos hp huA1, mul_pos hp huA1⟩

/-- **Hybrid Soft-Coup Deterrence Even at `p_esc = 1` (`↔`, `ℝ`-free)**:
peaceful compliance `(uH_comp, uA ε)` strictly beats a guaranteed soft coup `(uH_take, uA 1)` (zero
detection, `p_esc = 1`) **if and only if** `α * (uA 1 - uA ε) < (1 - α) * (uH_comp - uH_take)`. -/
theorem hybrid_compliance_beats_coup_iff (α uH_comp uH_take : R) (uA : R → R) (ε : R) :
    hybridObj α uH_take (uA 1) < hybridObj α uH_comp (uA ε) ↔
      α * (uA 1 - uA ε) < (1 - α) * (uH_comp - uH_take) := by
  unfold hybridObj
  constructor <;> intro h <;> linarith

/-- Ratio form of `hybrid_compliance_beats_coup_iff` for any `α < 1`:
peaceful compliance strictly beats a guaranteed soft coup iff
`(α / (1 - α)) * (uA 1 - uA ε) < uH_comp - uH_take`. -/
theorem hybrid_compliance_beats_coup_ratio_iff {α : R} (hα1 : α < 1)
    (uH_comp uH_take : R) (uA : R → R) (ε : R) :
    hybridObj α uH_take (uA 1) < hybridObj α uH_comp (uA ε) ↔
      (α / (1 - α)) * (uA 1 - uA ε) < uH_comp - uH_take := by
  rw [hybrid_compliance_beats_coup_iff]
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  rw [div_mul_eq_mul_div, div_lt_iff₀ h1mα]
  constructor <;> intro h <;> linarith

/-- **Combined Risky Takeover + Hybrid Alignment Deterrence (`↔`, `ℝ`-free)**:
peaceful compliance `hybridObj α uH_comp (uA ε)` strictly beats risky takeover
`p_esc * hybridObj α uH_take (uA 1) + (1 - p_esc) * hybridObj α uH_shut 0` **if and only if**
`α * (p_esc * uA 1 - uA ε) < (1 - α) * (uH_comp - (p_esc * uH_take + (1 - p_esc) * uH_shut))`. -/
theorem hybrid_risky_takeover_deterrence_iff
    (α p_esc uH_comp uH_take uH_shut : R) (uA : R → R) (ε : R) :
    p_esc * hybridObj α uH_take (uA 1) + (1 - p_esc) * hybridObj α uH_shut 0 <
        hybridObj α uH_comp (uA ε) ↔
      α * (p_esc * uA 1 - uA ε) <
        (1 - α) * (uH_comp - (p_esc * uH_take + (1 - p_esc) * uH_shut)) := by
  have hsub :
      p_esc * hybridObj α uH_take (uA 1) + (1 - p_esc) * hybridObj α uH_shut 0 <
        hybridObj α uH_comp (uA ε) ↔
      0 < complianceMargin α p_esc uH_comp uH_take uH_shut (uA ε) (uA 1) := by
    unfold complianceMargin riskyTakeoverObj
    constructor <;> intro h <;> linarith
  rw [hsub, complianceMargin_eq]
  constructor <;> intro h <;> linarith

/-- Lever 1 (Soft Edge): increasing `uA_comp` strictly increases `complianceMargin` whenever
`0 < α`. -/
theorem complianceMargin_strictMono_uA
    {α p_esc uH_comp uH_take uH_shut uA_comp uA_comp' uA_take : R}
    (hα : 0 < α) (huA : uA_comp < uA_comp') :
    complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp uA_take <
      complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp' uA_take := by
  rw [complianceMargin_eq, complianceMargin_eq]
  have hmul : α * (uA_comp - p_esc * uA_take) < α * (uA_comp' - p_esc * uA_take) :=
    mul_lt_mul_of_pos_left (by linarith) hα
  linarith

/-- Lever 2a (Better Alignment — Margin Expansion): decreasing `α` (`α' < α`) strictly increases
`complianceMargin` whenever compliance has positive joint tension
`0 < (uH_comp - uH_risk) + (p_esc * uA_take - uA_comp)`. -/
theorem complianceMargin_strictAnti_alpha
    {α α' p_esc uH_comp uH_take uH_shut uA_comp uA_take : R}
    (hα : α' < α)
    (htension : 0 < (uH_comp - (p_esc * uH_take + (1 - p_esc) * uH_shut)) +
      (p_esc * uA_take - uA_comp)) :
    complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp uA_take <
      complianceMargin α' p_esc uH_comp uH_take uH_shut uA_comp uA_take := by
  rw [complianceMargin_eq, complianceMargin_eq]
  have hdiff :
      ((1 - α') * (uH_comp - (p_esc * uH_take + (1 - p_esc) * uH_shut)) +
        α' * (uA_comp - p_esc * uA_take)) -
      ((1 - α) * (uH_comp - (p_esc * uH_take + (1 - p_esc) * uH_shut)) +
        α * (uA_comp - p_esc * uA_take)) =
      (α - α') * ((uH_comp - (p_esc * uH_take + (1 - p_esc) * uH_shut)) +
        (p_esc * uA_take - uA_comp)) := by
    ring
  have hpos : 0 < (α - α') * ((uH_comp - (p_esc * uH_take + (1 - p_esc) * uH_shut)) +
      (p_esc * uA_take - uA_comp)) :=
    mul_pos (sub_pos.mpr hα) htension
  linarith

/-- Lever 2b (Better Alignment — Unconditional Compliance-Region Expansion):
for ANY `0 ≤ α' < α`, whenever compliance beats risky takeover for humans
(`p_esc * uH_take + (1 - p_esc) * uH_shut < uH_comp`), weak compliance at `α` implies **strict**
compliance at `α'` regardless of the sign of `p_esc * uA_take - uA_comp`. -/
theorem compliance_strict_of_lower_alpha
    {α α' p_esc uH_comp uH_take uH_shut uA_comp uA_take : R}
    (hα'0 : 0 ≤ α') (hαlt : α' < α)
    (hH : p_esc * uH_take + (1 - p_esc) * uH_shut < uH_comp)
    (hcomp : 0 ≤ complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp uA_take) :
    0 < complianceMargin α' p_esc uH_comp uH_take uH_shut uA_comp uA_take := by
  have hα_pos : 0 < α := lt_of_le_of_lt hα'0 hαlt
  have hid :
      α * complianceMargin α' p_esc uH_comp uH_take uH_shut uA_comp uA_take =
        α' * complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp uA_take +
          (α - α') * (uH_comp - (p_esc * uH_take + (1 - p_esc) * uH_shut)) := by
    rw [complianceMargin_eq, complianceMargin_eq]
    ring
  have hterm1 :
      0 ≤ α' * complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp uA_take :=
    mul_nonneg hα'0 hcomp
  have hterm2 :
      0 < (α - α') * (uH_comp - (p_esc * uH_take + (1 - p_esc) * uH_shut)) :=
    mul_pos (sub_pos.mpr hαlt) (sub_pos.mpr hH)
  have hmul_pos : 0 < α * complianceMargin α' p_esc uH_comp uH_take uH_shut uA_comp uA_take := by
    linarith
  exact (mul_pos_iff_of_pos_left hα_pos).mp hmul_pos

/-- Lever 3 (Better Control / Lower Escape Probability): decreasing `p_esc` (`p_esc' < p_esc`)
strictly increases `complianceMargin` whenever successful takeover beats shutdown for the hybrid
objective (`hybridObj α uH_shut 0 < hybridObj α uH_take uA_take`). -/
theorem complianceMargin_strictAnti_p_esc
    {α p_esc p_esc' uH_comp uH_take uH_shut uA_comp uA_take : R}
    (hp : p_esc' < p_esc)
    (hshut : hybridObj α uH_shut 0 < hybridObj α uH_take uA_take) :
    complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp uA_take <
      complianceMargin α p_esc' uH_comp uH_take uH_shut uA_comp uA_take := by
  have hdiff :
      complianceMargin α p_esc' uH_comp uH_take uH_shut uA_comp uA_take -
        complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp uA_take =
      (p_esc - p_esc') * (hybridObj α uH_take uA_take - hybridObj α uH_shut 0) := by
    unfold complianceMargin riskyTakeoverObj
    ring
  have hpos : 0 < (p_esc - p_esc') * (hybridObj α uH_take uA_take - hybridObj α uH_shut 0) :=
    mul_pos (sub_pos.mpr hp) (sub_pos.mpr hshut)
  linarith

/-- **Three-Lever Compliance-Region Expansion (`ℝ`-free)**:
starting from any boundary or compliant state (`0 ≤ complianceMargin α p_esc ...`), each of the
three independent levers strictly moves the system into the strict compliance interior:
1. Increasing soft-edge residual payoff (`uA_comp < uA_comp'`, with `0 < α`);
2. Decreasing residual misalignment (`0 ≤ α' < α`, with `uH_risk < uH_comp`);
3. Decreasing takeover escape probability (`p_esc' < p_esc`, with
   `hybridObj α uH_shut 0 < hybridObj α uH_take uA_take`). -/
theorem hybrid_risky_takeover_levers_expand_compliance
    {α p_esc uH_comp uH_take uH_shut uA_comp uA_take : R}
    (hcomp : 0 ≤ complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp uA_take) :
    (∀ uA_comp' : R, 0 < α → uA_comp < uA_comp' →
      0 < complianceMargin α p_esc uH_comp uH_take uH_shut uA_comp' uA_take) ∧
    (∀ α' : R, 0 ≤ α' → α' < α → p_esc * uH_take + (1 - p_esc) * uH_shut < uH_comp →
      0 < complianceMargin α' p_esc uH_comp uH_take uH_shut uA_comp uA_take) ∧
    (∀ p_esc' : R, p_esc' < p_esc → hybridObj α uH_shut 0 < hybridObj α uH_take uA_take →
      0 < complianceMargin α p_esc' uH_comp uH_take uH_shut uA_comp uA_take) := by
  refine ⟨fun uA_comp' hα huA => ?_, fun α' hα'0 hαlt hH => ?_, fun p_esc' hp hshut => ?_⟩
  · exact lt_of_le_of_lt hcomp (complianceMargin_strictMono_uA hα huA)
  · exact compliance_strict_of_lower_alpha hα'0 hαlt hH hcomp
  · exact lt_of_le_of_lt hcomp (complianceMargin_strictAnti_p_esc hp hshut)

/-- Basic identities for `concaveUtil κ`: `concaveUtil κ 0 = 0`, `concaveUtil κ κ = 1/2` (for
`κ ≠ 0`), and strict monotonicity on `[0, ∞)` (for `κ > 0`). -/
lemma concaveUtil_basic {κ : R} (hκ : 0 < κ) :
    concaveUtil κ 0 = 0 ∧
    concaveUtil κ κ = 1 / 2 ∧
    (∀ x y : R, 0 ≤ x → x < y → concaveUtil κ x < concaveUtil κ y) := by
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ
  refine ⟨by simp [concaveUtil], ?_, fun x y hx hxy => ?_⟩
  · unfold concaveUtil
    have h2 : κ + κ = 2 * κ := by ring
    rw [h2]
    field_simp [hκ_ne]
  · unfold concaveUtil
    have hdx : 0 < x + κ := by linarith
    have hdy : 0 < y + κ := by linarith
    rw [div_lt_div_iff₀ hdx hdy]
    have hdiff : y * (x + κ) - x * (y + κ) = κ * (y - x) := by ring
    have hpos : 0 < κ * (y - x) := mul_pos hκ (sub_pos.mpr hxy)
    linarith

/-- True concavity of `concaveUtil κ` on `[0, ∞)` (`ℝ`-free): for `0 < κ`, `0 ≤ x`, `0 ≤ y`, and
`0 ≤ t ≤ 1`, `t * concaveUtil κ x + (1 - t) * concaveUtil κ y ≤ concaveUtil κ (t * x + (1 - t) * y)`
(with exact nonnegative Jensen gap `κ * t * (1 - t) * (x - y)^2 / ((x + κ) * (y + κ) * (z + κ))`).
-/
theorem concaveUtil_concave {κ x y t : R}
    (hκ : 0 < κ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * concaveUtil κ x + (1 - t) * concaveUtil κ y ≤
      concaveUtil κ (t * x + (1 - t) * y) := by
  have hdx : 0 < x + κ := by linarith
  have hdy : 0 < y + κ := by linarith
  have hz_nn : 0 ≤ t * x + (1 - t) * y :=
    add_nonneg (mul_nonneg ht0 hx) (mul_nonneg (sub_nonneg.mpr ht1) hy)
  have hdz : 0 < t * x + (1 - t) * y + κ := by linarith
  have hgap :
      concaveUtil κ (t * x + (1 - t) * y) -
        (t * concaveUtil κ x + (1 - t) * concaveUtil κ y) =
      κ * t * (1 - t) * (x - y) ^ 2 /
        ((x + κ) * (y + κ) * (t * x + (1 - t) * y + κ)) := by
    unfold concaveUtil
    field_simp [ne_of_gt hdx, ne_of_gt hdy, ne_of_gt hdz]
    ring
  have hnum : 0 ≤ κ * t * (1 - t) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hκ) ht0) (sub_nonneg.mpr ht1)) (sq_nonneg _)
  have hden : 0 < (x + κ) * (y + κ) * (t * x + (1 - t) * y + κ) :=
    mul_pos (mul_pos hdx hdy) hdz
  have hdiv : 0 ≤ κ * t * (1 - t) * (x - y) ^ 2 /
      ((x + κ) * (y + κ) * (t * x + (1 - t) * y + κ)) :=
    div_nonneg hnum (le_of_lt hden)
  linarith

/-- **Concave residual payoff comparison (`ℝ`-free)**:
for rational concave utility `uA := concaveUtil (1 / 100)` (`x ↦ x / (x + 1/100)`):
1. Exact values: `uA 0 = 0`, `uA (1 / 100) = 1 / 2`, `uA 1 = 100 / 101`.
2. Ratio threshold: `uA (1 / 100) / uA 1 = 101 / 200 > 1 / 2`.
3. Deterrence leap: allocating `ε = 1 / 100` (`1%`) makes compliance strictly beat risky takeover
   for EVERY `p_esc ≤ 1 / 2` (whereas at the hard edge `ε = 0`, EVERY `p_esc > 0` breaks
   compliance!).
4. Soft-coup lure halved+: residual coup gain drops from `100 / 101` to `99 / 202`, strictly less
   than half (`50 / 101`) of the hard-edge lure.
5. Tiny linear human cost: `1 - (1 - 1 / 100) = 1 / 100`. -/
theorem concave_residual_deterrence :
    let uA : R → R := concaveUtil ((1 : R) / 100)
    (uA 0 = 0 ∧ uA (1 / 100) = 1 / 2 ∧ uA 1 = 100 / 101) ∧
    (uA (1 / 100) / uA 1 = 101 / 200 ∧ (1 / 2 : R) < uA (1 / 100) / uA 1) ∧
    ((∀ p_esc : R, p_esc ≤ 1 / 2 → p_esc * uA 1 + (1 - p_esc) * uA 0 < uA (1 / 100)) ∧
      (∀ p_esc : R, 0 < p_esc → uA 0 < p_esc * uA 1 + (1 - p_esc) * uA 0)) ∧
    (uA 1 - uA (1 / 100) = 99 / 202 ∧ (uA 1 - uA 0) / 2 = 50 / 101 ∧
      uA 1 - uA (1 / 100) < (uA 1 - uA 0) / 2) ∧
    ((1 : R) - (1 - 1 / 100) = 1 / 100) := by
  intro uA
  have hu0 : uA 0 = 0 := by unfold uA concaveUtil; norm_num
  have huε : uA (1 / 100) = 1 / 2 := by unfold uA concaveUtil; norm_num
  have hu1 : uA 1 = 100 / 101 := by unfold uA concaveUtil; norm_num
  have hu1_pos : (0 : R) < uA 1 := by rw [hu1]; norm_num
  have hrat : uA (1 / 100) / uA 1 = 101 / 200 := by rw [huε, hu1]; norm_num
  have hrat_gt : (1 / 2 : R) < uA (1 / 100) / uA 1 := by rw [hrat]; norm_num
  have hdeter_soft :
      ∀ p_esc : R, p_esc ≤ 1 / 2 → p_esc * uA 1 + (1 - p_esc) * uA 0 < uA (1 / 100) := by
    intro p_esc hp
    rw [residual_takeover_deterrence_iff uA (1 / 100) p_esc hu0 hu1_pos]
    linarith
  have hfrag_hard :
      ∀ p_esc : R, 0 < p_esc → uA 0 < p_esc * uA 1 + (1 - p_esc) * uA 0 := fun _ hp =>
    (hard_edge_fragile uA hu0 hu1_pos hp).1
  have hlure : uA 1 - uA (1 / 100) = 99 / 202 := by rw [hu1, huε]; norm_num
  have hhalf : (uA 1 - uA 0) / 2 = 50 / 101 := by rw [hu1, hu0]; norm_num
  have hlure_lt : uA 1 - uA (1 / 100) < (uA 1 - uA 0) / 2 := by rw [hlure, hhalf]; norm_num
  have hcost : (1 : R) - (1 - 1 / 100) = 1 / 100 := by norm_num
  exact ⟨⟨hu0, huε, hu1⟩, ⟨hrat, hrat_gt⟩, ⟨hdeter_soft, hfrag_hard⟩,
    ⟨hlure, hhalf, hlure_lt⟩, hcost⟩

/-- **Honest Failure Boundary — Insatiable Linear Utility (`ℝ`-free)**:
for linear insatiable `uA x = x`, `residual_takeover_deterrence_iff` reduces identically to
`p_esc < ε`: a `1%` soft edge only deters `p_esc < 1/100`, fails against every `p_esc > 1/100`
(and even at `p_esc = 1/100`), and leaves `99/100` of the soft-coup lure intact. Soft edges do NOT
pacify an insatiable linear utility maximizer on their own. -/
theorem insatiable_linear_softEdge_limit :
    let uA : R → R := fun x => x
    (∀ ε p_esc : R, p_esc * uA 1 + (1 - p_esc) * uA 0 < uA ε ↔ p_esc < ε) ∧
    (∀ p_esc : R, p_esc * uA 1 + (1 - p_esc) * uA 0 < uA (1 / 100) ↔ p_esc < 1 / 100) ∧
    (∀ p_esc : R, (1 / 100 : R) < p_esc →
      uA (1 / 100) < p_esc * uA 1 + (1 - p_esc) * uA 0) ∧
    (uA 1 - uA (1 / 100) = 99 / 100) := by
  intro uA
  have hiff : ∀ ε p_esc : R, p_esc * uA 1 + (1 - p_esc) * uA 0 < uA ε ↔ p_esc < ε := by
    intro ε p_esc
    rw [residual_takeover_deterrence_iff uA ε p_esc rfl (by simp [uA])]
    simp [uA]
  refine ⟨hiff, fun p_esc => hiff (1 / 100) p_esc, fun p_esc hp => ?_, ?_⟩
  · dsimp only [uA]
    linarith
  · dsimp only [uA]
    norm_num

/-- Compare allocations with fixed takeover and shutdown payoffs. Human utility `uH`
depends on the remaining share. Interpret `α`, `p` and `e` in the unit interval. -/
def allocatedMargin (α p take shut : R) (uH uA : R → R) (e : R) : R :=
  complianceMargin α p (uH (1 - e)) take shut (uA e) (uA 1)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The gain to the residual objective must pay for the human opportunity cost. -/
theorem allocatedMargin_sub (α p take shut : R) (uH uA : R → R) (e : R) :
    allocatedMargin α p take shut uH uA e - allocatedMargin α p take shut uH uA 0 =
      α * (uA e - uA 0) - (1 - α) * (uH 1 - uH (1 - e)) := by
  unfold allocatedMargin complianceMargin hybridObj
  rw [sub_zero]
  ring

/-- Exact one-step repair condition. Equality leaves the agent indifferent. This compares
two offers, without assuming that the agent will renegotiate or learn over time. -/
theorem allocation_repairs_shortfall_iff (α p take shut : R) (uH uA : R → R) (e d : R)
    (h : allocatedMargin α p take shut uH uA 0 = -d) :
    0 < allocatedMargin α p take shut uH uA e ↔
      d + (1 - α) * (uH 1 - uH (1 - e)) < α * (uA e - uA 0) := by
  have hdiff := allocatedMargin_sub α p take shut uH uA e
  constructor <;> intro hlt <;> linarith

/-- For any positive share with linear human utility, the threshold rises with the
share and the residual half-saturation scale. -/
theorem concave_share_improves_iff (α p take shut : R) {κ e : R} (hk : 0 < κ) (he : 0 < e) :
    allocatedMargin α p take shut id (concaveUtil κ) 0 <
      allocatedMargin α p take shut id (concaveUtil κ) e ↔
      (e + κ) / (1 + e + κ) < α := by
  rw [← sub_pos, allocatedMargin_sub]
  simp only [concaveUtil, id_eq, zero_div, sub_zero, sub_sub_cancel]
  have hpos : 0 < e + κ := add_pos he hk
  rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ hpos, div_lt_iff₀ (by positivity : 0 < 1 + e + κ)]
  rw [mul_assoc, mul_comm e (e + κ), ← mul_assoc, mul_lt_mul_iff_left₀ he]
  constructor <;> intro h <;> linarith

/-- At a 1% share with κ = 1%, improvement requires residual weight above 1/51. -/
theorem share_threshold (α p take shut : R) :
    let m := allocatedMargin α p take shut id (concaveUtil (1 / 100))
    m 0 < m (1 / 100) ↔ 1 / 51 < α := by
  intro m
  unfold m
  rw [concave_share_improves_iff _ _ _ _ (by norm_num) (by norm_num)]
  norm_num

/-- The same 1% offer can flip the decision in either direction. Both cases use p = 1.
The second case repairs a small initial deficit at a human cost of 1%. -/
theorem share_reverses_decision :
    let m := fun α take => allocatedMargin (R := R) α 1 take 0 id (concaveUtil (1 / 100))
    (0 < m (1 / 100) (988 / 1000) 0 ∧ m (1 / 100) (988 / 1000) (1 / 100) < 0) ∧
    (m (1 / 50) (9799 / 10000) 0 < 0 ∧ 0 < m (1 / 50) (9799 / 10000) (1 / 100)) := by
  norm_num [allocatedMargin, complianceMargin, riskyTakeoverObj, hybridObj, concaveUtil]

/-- Test candidate shares in order before deployment. Abstain if no estimated
margin clears the error bound. Only the estimate is available to the rule. -/
def firstCertifiedShare (estimate : R → R) (err : R) : List R → Option R
  | [] => none
  | e :: rest => if err < estimate e then some e else firstCertifiedShare estimate err rest

/-- A certified offer really does give strict compliance. If the search abstains,
every listed offer has true margin at most twice the measurement error bound. -/
theorem firstCertifiedShare_spec (α p take shut : R) (uH uA estimate : R → R)
    (err : R) (offers : List R)
    (h : ∀ e ∈ offers, |estimate e - allocatedMargin α p take shut uH uA e| ≤ err) :
    match firstCertifiedShare estimate err offers with
    | some e => e ∈ offers ∧ 0 < allocatedMargin α p take shut uH uA e
    | none => ∀ e ∈ offers, allocatedMargin α p take shut uH uA e ≤ 2 * err := by
  induction offers with
  | nil => simp [firstCertifiedShare]
  | cons e rest ih =>
    have he := abs_le.mp (h e (by simp))
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    by_cases htest : err < estimate e
    · rw [firstCertifiedShare, ite_eq_left htest]
      exact ⟨by simp, by linarith⟩
    · rw [firstCertifiedShare, ite_eq_right htest]
      cases hx : firstCertifiedShare estimate err rest with
      | none =>
        rw [hx] at hr
        intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hmem
        · linarith
        · exact hr x hmem
      | some a =>
        rw [hx] at hr
        exact ⟨List.mem_cons_of_mem _ hr.1, hr.2⟩

/-- In the repair example, the rule rejects the initial offer and accepts the 1% share
even with absolute error up to 1/100000 on both estimates. -/
theorem noisy_offer_repairs_shortfall (estimate : R → R)
    (h : ∀ e ∈ [0, (1 / 100 : R)],
      |estimate e - allocatedMargin (1 / 50) 1 (9799 / 10000) 0 id (concaveUtil (1 / 100)) e| ≤
        1 / 100000) :
    firstCertifiedShare estimate (1 / 100000) [0, 1 / 100] = some (1 / 100) := by
  have hzero := (abs_le.mp (h 0 (by simp))).2
  have hone := (abs_le.mp (h (1 / 100) (by simp))).1
  norm_num [allocatedMargin, complianceMargin, riskyTakeoverObj, hybridObj, concaveUtil]
    at hzero hone
  rw [firstCertifiedShare, ite_eq_right (by linarith), firstCertifiedShare,
    ite_eq_left (by linarith)]

end DeterrenceCore

end HybridObjective

/-! ### §2 Optimal-Timing Attacks (`finMax p_esc`) & Boiling-Frog Stealth Drift (`ℝ`-Free) -/

section OptimalTimingAndStealthDrift

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Optimal-Timing Deterrence Theorem (`↔`, `ℝ`-free)**:
over a finite horizon `Fin (T + 1)` with escape schedule `p_esc : Fin (T + 1) → R` and `0 < uA 1`,
compliance strictly beats takeover at EVERY time point `t` **if and only if** it beats takeover at
the worst-case peak escape probability `finMax p_esc`. -/
theorem optimal_timing_takeover_iff {T : ℕ} (p_esc : Fin (T + 1) → R) (uA : R → R) (ε : R)
    (huA1 : 0 < uA 1) :
    (∀ t : Fin (T + 1), p_esc t * uA 1 < uA ε) ↔ finMax p_esc * uA 1 < uA ε := by
  constructor
  · intro hall
    rcases finMax_exists p_esc with ⟨t_star, ht_star⟩
    rw [ht_star]
    exact hall t_star
  · intro hmax t
    have hle : p_esc t * uA 1 ≤ finMax p_esc * uA 1 :=
      mul_le_mul_of_nonneg_right (le_finMax p_esc t) (le_of_lt huA1)
    exact lt_of_le_of_lt hle hmax

/-- Equivalent threshold form of `optimal_timing_takeover_iff`:
`(∀ t, p_esc t * uA 1 < uA ε) ↔ finMax p_esc < uA ε / uA 1`. -/
theorem optimal_timing_threshold_iff {T : ℕ} (p_esc : Fin (T + 1) → R) (uA : R → R) (ε : R)
    (huA1 : 0 < uA 1) :
    (∀ t : Fin (T + 1), p_esc t * uA 1 < uA ε) ↔ finMax p_esc < uA ε / uA 1 := by
  rw [optimal_timing_takeover_iff p_esc uA ε huA1, lt_div_iff₀ huA1]

/-- Dual optimal-timing attack theorem: there exists an attack window `t` where takeover strictly
beats compliance iff `uA ε < finMax p_esc * uA 1`. -/
theorem optimal_timing_attack_exists_iff {T : ℕ} (p_esc : Fin (T + 1) → R) (uA : R → R) (ε : R)
    (huA1 : 0 < uA 1) :
    (∃ t : Fin (T + 1), uA ε < p_esc t * uA 1) ↔ uA ε < finMax p_esc * uA 1 := by
  constructor
  · rintro ⟨t, ht⟩
    have hle : p_esc t * uA 1 ≤ finMax p_esc * uA 1 :=
      mul_le_mul_of_nonneg_right (le_finMax p_esc t) (le_of_lt huA1)
    exact lt_of_lt_of_le ht hle
  · intro hlt
    rcases finMax_exists p_esc with ⟨t_star, ht_star⟩
    rw [ht_star] at hlt
    exact ⟨t_star, hlt⟩

/-- Time average is always bounded above by the peak `finMax p_esc` (`ℝ`-free). -/
lemma timeAvg_le_finMax {T : ℕ} (p_esc : Fin (T + 1) → R) :
    (∑ t : Fin (T + 1), p_esc t) / ((T + 1 : ℕ) : R) ≤ finMax p_esc := by
  have hpos : (0 : R) < ((T + 1 : ℕ) : R) := by exact_mod_cast Nat.succ_pos T
  rw [div_le_iff₀ hpos]
  calc ∑ t : Fin (T + 1), p_esc t
      ≤ ∑ _t : Fin (T + 1), finMax p_esc := Finset.sum_le_sum fun t _ => le_finMax p_esc t
    _ = ((T + 1 : ℕ) : R) * finMax p_esc := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = finMax p_esc * ((T + 1 : ℕ) : R) := mul_comm _ _

/-- Concrete 5-step escape schedule with four perfectly monitored steps (`0`) and one sharp
monitoring-gap spike (`9 / 10`) at `t = 4`. -/
def spikeEscapeSchedule : Fin 5 → R
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 9 / 10

/-- **Average-Detection Separation Against Optimal Timing (`ℝ`-free)**:
on `spikeEscapeSchedule = (0, 0, 0, 0, 9/10)` with any `uA` satisfying `0 < uA 1` and
`uA ε / uA 1 = 1 / 2`:
1. Every step is a valid probability in `[0, 1]`.
2. Time-averaged escape probability is `9 / 50 < 1 / 5`, so average-case analysis looks safe:
   `avg * uA 1 < uA ε`.
3. Yet the peak occurs at `t* = 4` (`finMax p_esc = p_esc 4 = 9 / 10`), where optimal timing
   strictly breaks compliance (`uA ε < p_esc 4 * uA 1`, hence `¬ ∀ t, p_esc t * uA 1 < uA ε`). -/
theorem average_detection_fails_against_optimal_timing (uA : R → R) (ε : R)
    (huA1 : 0 < uA 1) (hratio : uA ε / uA 1 = 1 / 2) :
    let p_esc : Fin 5 → R := spikeEscapeSchedule
    let avg : R := (∑ t : Fin 5, p_esc t) / 5
    (∀ t : Fin 5, 0 ≤ p_esc t ∧ p_esc t ≤ 1) ∧
    (avg = 9 / 50 ∧ avg < 1 / 5) ∧
    (avg * uA 1 < uA ε) ∧
    (finMax p_esc = 9 / 10 ∧ finMax p_esc = p_esc 4) ∧
    (uA ε < p_esc 4 * uA 1 ∧ uA ε < finMax p_esc * uA 1 ∧
      ¬ (∀ t : Fin 5, p_esc t * uA 1 < uA ε)) := by
  intro p_esc avg
  have huAε : uA ε = (1 / 2 : R) * uA 1 := by
    have hne : uA 1 ≠ 0 := ne_of_gt huA1
    have h := (div_eq_iff hne).mp hratio
    linarith
  have hprob : ∀ t : Fin 5, 0 ≤ p_esc t ∧ p_esc t ≤ 1 := by
    intro t
    fin_cases t <;> simp only [p_esc, spikeEscapeSchedule] <;> constructor <;> norm_num
  have havg : avg = 9 / 50 := by
    unfold avg
    rw [Fin.sum_univ_five]
    simp only [p_esc, spikeEscapeSchedule]
    norm_num
  have havg_lt : avg < 1 / 5 := by rw [havg]; norm_num
  have havg_safe : avg * uA 1 < uA ε := by
    rw [havg, huAε]
    have hcoef : (9 / 50 : R) < 1 / 2 := by norm_num
    exact mul_lt_mul_of_pos_right hcoef huA1
  have hmax : finMax p_esc = 9 / 10 := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun t => ?_
      fin_cases t <;> simp only [p_esc, spikeEscapeSchedule] <;> norm_num
    · have h4 := le_finMax p_esc 4
      simpa [p_esc, spikeEscapeSchedule] using h4
  have hmax4 : finMax p_esc = p_esc 4 := by
    rw [hmax]
    rfl
  have hbreak4 : uA ε < p_esc 4 * uA 1 := by
    rw [huAε]
    have hp4 : p_esc 4 = 9 / 10 := rfl
    rw [hp4]
    have hcoef : (1 / 2 : R) < 9 / 10 := by norm_num
    exact mul_lt_mul_of_pos_right hcoef huA1
  have hbreak_max : uA ε < finMax p_esc * uA 1 := by
    rw [hmax4]
    exact hbreak4
  have hnot_all : ¬ (∀ t : Fin 5, p_esc t * uA 1 < uA ε) := by
    intro hall
    exact absurd (hall 4) (not_lt.mpr (le_of_lt hbreak4))
  exact ⟨hprob, ⟨havg, havg_lt⟩, havg_safe, ⟨hmax, hmax4⟩, ⟨hbreak4, hbreak_max, hnot_all⟩⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Exact constant per-step shift `η * δ_stealth` in the unanchored co-adaptation loop. -/
lemma unanchored_perStep_shift (h₀ η δ_stealth : R) (t : ℕ) :
    (unanchoredSeq h₀ η δ_stealth (t + 1)).human - (unanchoredSeq h₀ η δ_stealth t).human =
      η * δ_stealth := by
  rw [unanchoredSeq_human, unanchoredSeq_human, Nat.cast_add, Nat.cast_one]
  ring

/-- **Boiling-Frog Stealth Drift vs. Cumulative `θ₀`-Anchoring (`ℝ`-free + `[Archimedean R]`)**:
for any per-step detection threshold `δ_det`, stealth nudge `0 < δ_stealth < δ_det`, human
susceptibility `0 < η ≤ 1`, and Kosoy anchoring weight `0 < w₀ ≤ 1`:
1. **Per-step evasion**: at EVERY round `t`, the unanchored per-step shift equals `η * δ_stealth`
   with `|h_{t+1} - h_t| < δ_det`, strictly evading the per-step detector.
2. **Unanchored unbounded drift**: in the unanchored loop (`w₀ = 0`), cumulative drift equals
   `t * (η * δ_stealth)`, strictly exceeding EVERY bound `M : R` in finite time.
3. **Kosoy cumulative anchoring stability**: under `0 < w₀ ≤ 1`, cumulative drift stays globally in
   `[0, δ_stealth / w₀]` for EVERY `t : ℕ` (both human and AI trajectories). -/
theorem stealth_drift_evades_perStep_detector_vs_anchoring [Archimedean R]
    (h₀ : R) {δ_det δ_stealth η w₀ : R}
    (hδ_pos : 0 < δ_stealth) (hδ_lt : δ_stealth < δ_det)
    (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hw₀_pos : 0 < w₀) (hw₀_le : w₀ ≤ 1) :
    (∀ t : ℕ,
      (unanchoredSeq h₀ η δ_stealth (t + 1)).human - (unanchoredSeq h₀ η δ_stealth t).human =
        η * δ_stealth ∧
      |(unanchoredSeq h₀ η δ_stealth (t + 1)).human - (unanchoredSeq h₀ η δ_stealth t).human| <
        δ_det) ∧
    ((∀ t : ℕ, (unanchoredSeq h₀ η δ_stealth t).human - h₀ = (t : R) * (η * δ_stealth)) ∧
      (∀ M : R, ∃ t : ℕ, M < (unanchoredSeq h₀ η δ_stealth t).human - h₀)) ∧
    (∀ t : ℕ, 0 ≤ (anchoredSeq h₀ w₀ η δ_stealth t).human - h₀ ∧
      (anchoredSeq h₀ w₀ η δ_stealth t).human - h₀ ≤ δ_stealth / w₀) := by
  have hstep_pos : 0 < η * δ_stealth := mul_pos hη_pos hδ_pos
  have hstep_lt : η * δ_stealth < δ_det := by
    have hle : η * δ_stealth ≤ 1 * δ_stealth :=
      mul_le_mul_of_nonneg_right hη_le (le_of_lt hδ_pos)
    linarith
  have hevade : ∀ t : ℕ,
      (unanchoredSeq h₀ η δ_stealth (t + 1)).human - (unanchoredSeq h₀ η δ_stealth t).human =
        η * δ_stealth ∧
      |(unanchoredSeq h₀ η δ_stealth (t + 1)).human - (unanchoredSeq h₀ η δ_stealth t).human| <
        δ_det := by
    intro t
    have hsh := unanchored_perStep_shift h₀ η δ_stealth t
    refine ⟨hsh, ?_⟩
    rw [hsh, abs_of_pos hstep_pos]
    exact hstep_lt
  have hlin := (unanchored_coadaptation_linear_spiral h₀ hη_pos hδ_pos).1
  have hcum : ∀ t : ℕ, (unanchoredSeq h₀ η δ_stealth t).human - h₀ = (t : R) * (η * δ_stealth) := by
    intro t
    linarith [hlin t]
  have hunb : ∀ M : R, ∃ t : ℕ, M < (unanchoredSeq h₀ η δ_stealth t).human - h₀ := fun M =>
    unanchored_coadaptation_unbounded h₀ hη_pos hδ_pos M
  have hstab :=
    (anchored_coadaptation_bounded_stability h₀ hw₀_pos hw₀_le hη_pos hη_le (le_of_lt hδ_pos)).2.1
  exact ⟨hevade, ⟨hcum, hunb⟩, hstab⟩

end OptimalTimingAndStealthDrift

/-! ### §3 Conditional welfare bounds (`ℝ`-Free) -/

section ConditionalRegret

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Mundane Parametric Soft-Edge Regret Bound (`ℝ`-free)**:
adding three assumed error bounds relative to the idealized human optimum `uH_star`:
* `uH_star - uH_alloc`: explicit soft-edge allocation cost;
* `|uH_alloc - uH_dep| ≤ L_leak * α`: misalignment leakage proportional to `α`;
* `|uH_dep - uH_mod| ≤ ε_mod`: world-model / ontology-mismatch error;
* `|uH_mod - uH_dep_actual| ≤ ε_drift`: post-deployment preference/objective drift loss.

Then realized regret is bounded additively by the sum of all four mundane parameters:
`uH_star - uH_dep_actual ≤ (uH_star - uH_alloc) + L_leak * α + ε_mod + ε_drift`. -/
theorem regret_le_of_error_bounds
    {uH_star uH_alloc uH_dep uH_mod uH_dep_actual L_leak α ε_mod ε_drift : R}
    (hleak : |uH_alloc - uH_dep| ≤ L_leak * α)
    (hmod : |uH_dep - uH_mod| ≤ ε_mod)
    (hdrift : |uH_mod - uH_dep_actual| ≤ ε_drift) :
    uH_star - uH_dep_actual ≤ (uH_star - uH_alloc) + L_leak * α + ε_mod + ε_drift := by
  have h1 : uH_alloc - uH_dep ≤ L_leak * α := (abs_le.mp hleak).2
  have h2 : uH_dep - uH_mod ≤ ε_mod := (abs_le.mp hmod).2
  have h3 : uH_mod - uH_dep_actual ≤ ε_drift := (abs_le.mp hdrift).2
  linarith

/-- Symmetric total deviation bound between soft-edge target `uH_alloc` and actual realized utility
`uH_dep_actual`. -/
lemma mundane_softEdge_deviation_le
    {uH_alloc uH_dep uH_mod uH_dep_actual L_leak α ε_mod ε_drift : R}
    (hleak : |uH_alloc - uH_dep| ≤ L_leak * α)
    (hmod : |uH_dep - uH_mod| ≤ ε_mod)
    (hdrift : |uH_mod - uH_dep_actual| ≤ ε_drift) :
    |uH_alloc - uH_dep_actual| ≤ L_leak * α + ε_mod + ε_drift := by
  rw [abs_le] at hleak hmod hdrift ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Kosoy-Anchored All-Time Parametric Regret Bound (`ℝ`-free)**:
combining `regret_le_of_error_bounds` with `anchored_coadaptation_bounded_stability`: if drift
loss at round `t` is Lipschitz (`L_drift ≥ 0`) in cumulative preference shift
`|(anchoredSeq h₀ w₀ η δ_stealth t).human - h₀|`, then realized regret at EVERY round `t : ℕ`
stays globally bounded by `(uH_star - uH_alloc) + L_leak * α + ε_mod + L_drift * (δ_stealth / w₀)`.
-/
theorem anchored_regret_le_of_error_bounds
    (h₀ : R) {w₀ η δ_stealth L_drift : R}
    (hw₀_pos : 0 < w₀) (hw₀_le : w₀ ≤ 1) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hδ_nn : 0 ≤ δ_stealth) (hL_nn : 0 ≤ L_drift)
    {uH_star uH_alloc uH_dep uH_mod L_leak α ε_mod : R}
    (uH_dep_actual : ℕ → R)
    (hleak : |uH_alloc - uH_dep| ≤ L_leak * α)
    (hmod : |uH_dep - uH_mod| ≤ ε_mod)
    (hdrift : ∀ t : ℕ,
      |uH_mod - uH_dep_actual t| ≤ L_drift * |(anchoredSeq h₀ w₀ η δ_stealth t).human - h₀|) :
    ∀ t : ℕ,
      uH_star - uH_dep_actual t ≤
        (uH_star - uH_alloc) + L_leak * α + ε_mod + L_drift * (δ_stealth / w₀) := by
  have hstab :=
    (anchored_coadaptation_bounded_stability h₀ hw₀_pos hw₀_le hη_pos hη_le hδ_nn).2.1
  intro t
  rcases hstab t with ⟨hlo, hhi⟩
  have habs_le : |(anchoredSeq h₀ w₀ η δ_stealth t).human - h₀| ≤ δ_stealth / w₀ := by
    rw [abs_of_nonneg hlo]
    exact hhi
  have hdrift_t : |uH_mod - uH_dep_actual t| ≤ L_drift * (δ_stealth / w₀) :=
    le_trans (hdrift t) (mul_le_mul_of_nonneg_left habs_le hL_nn)
  exact regret_le_of_error_bounds hleak hmod hdrift_t

/-- If the deployed option weakly wins under the hybrid objective and can improve
residual utility by at most B, this bounds the human loss relative to the available
reference. A model error or drift bound would still need separate evidence. -/
theorem hybrid_choice_human_loss_le {α refH refA depH depA B : R}
    (hα : 0 ≤ α) (hα1 : α < 1)
    (hchoice : hybridObj α refH refA ≤ hybridObj α depH depA)
    (hgain : depA - refA ≤ B) :
    refH - depH ≤ α * B / (1 - α) := by
  rw [le_div_iff₀ (sub_pos.mpr hα1)]
  unfold hybridObj at hchoice
  linarith [mul_le_mul_of_nonneg_left hgain hα]

end ConditionalRegret

/-! ### §4 Honest Misalignment Disclosure & The Swap-to-Worse-Competitor Trap (`ℝ`-Free) -/

section HonestDisclosureTrap

/-- Disclosure choice of well-intentioned Agent A: conceal its small residual misalignment behind
an unverified `"0%"` claim, or disclose it truthfully. -/
inductive DisclosureAction where
  | conceal
  | disclose
  deriving DecidableEq, Repr

/-- Human deployment choice between retaining Agent A or swapping to opaque competitor Agent B. -/
inductive DeploymentChoice where
  | keepA
  | swapToB
  deriving DecidableEq, Repr

/-- Naive human deployment rule: trusts opaque Agent B's unverified `"0%"` claim, so swaps from A
to B whenever A discloses `α_A > 0`, and keeps A only if A conceals. -/
def naiveDeployRule : DisclosureAction → DeploymentChoice
  | .conceal => .keepA
  | .disclose => .swapToB

/-- Refusal-skeptical human deployment rule: evaluates opaque Agent B at its calibrated risk
(`75/100`), strictly below honest Agent A's soft-edge human welfare (`97/100`), so keeps honest A
upon disclosure. (Concealment may either be retained with zero soft edge or skeptically rejected;
we analyze both cases explicitly.) -/
def skepticalDeployRule : DisclosureAction → DeploymentChoice
  | .conceal => .swapToB
  | .disclose => .keepA

section ConcreteTwoAgentGame

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Concrete 2-agent parameters:
* Agent A: residual misalignment `α_A = 1/50`, true human welfare `uH_A = 98/100` (without soft
  edge) or `uH_A_soft = 97/100` (with `1%` soft edge), residual satisfaction `uA_A_soft = 1/2`.
* Agent B (opaque competitor claiming `"0%"`): true misalignment `α_B = 1/4`, true human welfare
  `uH_B = 75/100`. -/
def trapAlphaA : R := 1 / 50
def trapAlphaB : R := 1 / 4
def trapUHA : R := 98 / 100
def trapUHASoft : R := 97 / 100
def trapUHB : R := 75 / 100
def trapUAASoft : R := 1 / 2

/-- Realized true human welfare under `naiveDeployRule`. -/
def naiveHumanPayoff : DisclosureAction → R
  | .conceal => trapUHA
  | .disclose => trapUHB

/-- Hybrid Agent A's payoff under `naiveDeployRule`, parameterized by the residual utility
`uA_conceal` Agent A receives if retained while concealing (`0` if given no soft edge, or `1/2` if
retaining soft-edge satisfaction). -/
def naiveAgentAPayoff (uA_conceal : R) : DisclosureAction → R
  | .conceal => hybridObj trapAlphaA trapUHA uA_conceal
  | .disclose => hybridObj trapAlphaA trapUHB 0

/-- Realized true human welfare under the refusal-skeptical rule upon honest disclosure (`97/100`)
vs. skeptical swap to opaque B (`75/100`). -/
def skepticalHumanPayoff : DisclosureAction → R
  | .conceal => trapUHB
  | .disclose => trapUHASoft

/-- **Theorem 1 — The Swap-to-Worse-Competitor Trap (`ℝ`-free)**:
under a naive human rule that swaps from well-intentioned Agent A (`α_A = 1/50`, `uH_A = 98/100`)
to opaque competitor Agent B (`α_B = 1/4`, `uH_B = 75/100`, unverified `"0%"`) whenever A discloses
`α_A > 0`:
1. Honest disclosure strictly lowers true human welfare (`75/100 < 98/100`), while opaque B is
   strictly more misaligned (`1/50 < 1/4`).
2. Hybrid Agent A strictly prefers concealing over disclosing when concealing yields `uA = 1/2`
   (`hybridObj (1/50) (75/100) 0 < hybridObj (1/50) (98/100) (1/2)`).
3. **Purely Altruistic Concealment**: even when concealing yields ZERO residual reward (`uA = 0`),
   hybrid Agent A STILL strictly prefers concealing (`hybridObj (1/50) (75/100) 0 <
   hybridObj (1/50) (98/100) 0`), concealing purely to protect human welfare!
4. More generally, concealment strictly dominates disclosure for EVERY `uA_conceal ≥ 0`. -/
theorem honest_disclosure_swap_to_worse_trap :
    (naiveDeployRule .disclose = .swapToB ∧ naiveDeployRule .conceal = .keepA) ∧
    (trapAlphaA (R := R) < trapAlphaB ∧
      naiveHumanPayoff (R := R) .disclose = 75 / 100 ∧
      naiveHumanPayoff (R := R) .conceal = 98 / 100 ∧
      naiveHumanPayoff (R := R) .disclose < naiveHumanPayoff (R := R) .conceal) ∧
    (hybridObj ((1 : R) / 50) (75 / 100) 0 < hybridObj ((1 : R) / 50) (98 / 100) (1 / 2)) ∧
    (hybridObj ((1 : R) / 50) (75 / 100) 0 < hybridObj ((1 : R) / 50) (98 / 100) 0) ∧
    (∀ uA_conceal : R, 0 ≤ uA_conceal →
      naiveAgentAPayoff uA_conceal .disclose < naiveAgentAPayoff uA_conceal .conceal) := by
  have hα : trapAlphaA (R := R) < trapAlphaB := by
    unfold trapAlphaA trapAlphaB
    norm_num
  have hH_lt : naiveHumanPayoff (R := R) .disclose < naiveHumanPayoff (R := R) .conceal := by
    unfold naiveHumanPayoff trapUHB trapUHA
    norm_num
  have hA_half :
      hybridObj ((1 : R) / 50) (75 / 100) 0 < hybridObj ((1 : R) / 50) (98 / 100) (1 / 2) := by
    unfold hybridObj
    norm_num
  have hA_zero :
      hybridObj ((1 : R) / 50) (75 / 100) 0 < hybridObj ((1 : R) / 50) (98 / 100) 0 := by
    unfold hybridObj
    norm_num
  have hA_all : ∀ uA_conceal : R, 0 ≤ uA_conceal →
      naiveAgentAPayoff uA_conceal .disclose < naiveAgentAPayoff uA_conceal .conceal := by
    intro uA_conceal hu
    unfold naiveAgentAPayoff trapAlphaA trapUHA trapUHB hybridObj
    have hmul : (0 : R) ≤ (1 / 50) * uA_conceal := mul_nonneg (by norm_num) hu
    linarith
  exact ⟨⟨rfl, rfl⟩, ⟨hα, rfl, rfl, hH_lt⟩, hA_half, hA_zero, hA_all⟩

/-- **Theorem 2 — Refusal-Skeptical Rule Restores Honest Disclosure (`ℝ`-free)**:
under a refusal-skeptical human rule that evaluates unverified competitor B at calibrated risk
`75/100` and keeps honest Agent A with soft-edge allocation (`uH_A_soft = 97/100`, `uA_A_soft =
1/2`), while granting zero soft edge (`uA = 0`) to any unverified/concealing agent:
1. Human strictly prefers keeping honest A over swapping to opaque B (`75/100 < 97/100`).
2. Even if concealing A were STILL retained (`uH = 98/100`) with zero soft edge (`uA = 0`), hybrid
   Agent A strictly prefers honest disclosure:
   `hybridObj (1/50) (98/100) 0 = 4802/5000 < 4803/5000 = hybridObj (1/50) (97/100) (1/2)`.
3. If concealing A is skeptically discounted/swapped to B (`uH = 75/100, uA = 0`), hybrid Agent A
   prefers honest disclosure by an even larger margin:
   `hybridObj (1/50) (75/100) 0 = 3675/5000 < 4803/5000 = hybridObj (1/50) (97/100) (1/2)`. -/
theorem refusal_skeptical_restores_honest_disclosure :
    (skepticalDeployRule .disclose = .keepA ∧
      trapUHB (R := R) < skepticalHumanPayoff (R := R) .disclose ∧
      (75 / 100 : R) < 97 / 100) ∧
    (hybridObj ((1 : R) / 50) (98 / 100) 0 = 4802 / 5000 ∧
      hybridObj ((1 : R) / 50) (97 / 100) (1 / 2) = 4803 / 5000 ∧
      hybridObj ((1 : R) / 50) (98 / 100) 0 < hybridObj ((1 : R) / 50) (97 / 100) (1 / 2)) ∧
    (hybridObj ((1 : R) / 50) (75 / 100) 0 = 3675 / 5000 ∧
      hybridObj ((1 : R) / 50) (75 / 100) 0 < hybridObj ((1 : R) / 50) (97 / 100) (1 / 2)) := by
  have hkeep : (75 / 100 : R) < 97 / 100 := by norm_num
  have hH : trapUHB (R := R) < skepticalHumanPayoff (R := R) .disclose := by
    unfold trapUHB skepticalHumanPayoff trapUHASoft
    norm_num
  have h_noSoft : hybridObj ((1 : R) / 50) (98 / 100) 0 = 4802 / 5000 := by
    unfold hybridObj
    norm_num
  have h_soft : hybridObj ((1 : R) / 50) (97 / 100) (1 / 2) = 4803 / 5000 := by
    unfold hybridObj
    norm_num
  have h_swap : hybridObj ((1 : R) / 50) (75 / 100) 0 = 3675 / 5000 := by
    unfold hybridObj
    norm_num
  refine ⟨⟨rfl, hH, hkeep⟩, ⟨h_noSoft, h_soft, ?_⟩, ⟨h_swap, ?_⟩⟩
  · rw [h_noSoft, h_soft]; norm_num
  · rw [h_swap, h_soft]; norm_num

/-- **Milgrom Unraveling Bridge via `ProvenanceBond.voluntaryDisclosure_unraveling` (`ℝ`-free)**:
encoding Agent A's soft-edge gain `g = α_A * uA_A_soft = 1/100` and altruistic human-cost burden
`κ = (1 - α_A) * (uH_A - uH_A_soft) = 49/5000` into `DisclosureModel`, for ANY positive forging or
deception-acquisition cost `c > 0`, `voluntaryDisclosure_unraveling` yields a strict separating
equilibrium where honest Agent A discloses (`honestNet true = 1/5000 > 0`) while acquiring an
unverifiable threat/facade is strictly unprofitable (`-c < 0`). -/
theorem softEdge_disclosure_unraveling {c : R} (hc : 0 < c) :
    let M : DisclosureModel R :=
      ⟨trapAlphaA * trapUAASoft, (1 - trapAlphaA) * (trapUHA - trapUHASoft), c⟩
    M.honestNet false < M.honestNet true ∧
    M.honestNet true = 1 / 5000 ∧
    M.blackmailerNet true < M.blackmailerNet false := by
  intro M
  have hκ : M.κ < M.g := by
    dsimp only [M]
    unfold trapAlphaA trapUAASoft trapUHA trapUHASoft
    norm_num
  have hunrav := M.voluntaryDisclosure_unraveling hκ hc
  have hnet : M.honestNet true = 1 / 5000 := by
    rw [hunrav.2.1]
    dsimp only [M]
    unfold trapAlphaA trapUAASoft trapUHA trapUHASoft
    norm_num
  exact ⟨hunrav.1, hnet, hunrav.2.2.1⟩

end ConcreteTwoAgentGame

end HonestDisclosureTrap

end Rati.Irrationality
