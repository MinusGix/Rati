/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Biases
import Rati.Learning.Extraction
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases

/-!
# Corrigibility Under Human Irrationality and Strategic Counter-Manipulation

Formalizes two game-theoretic interactions between an AI assistant and an irrational or strategic
human overseer:

## Main definitions & results

1. **The Off-Switch / Corrigibility Game with an Irrational Human** (Hadfield-Menell et al. 2017):
   * `ℝ`-free core over any linearly ordered field `R`: `actAloneVal`, `shutdownVal`, `deferVal`,
     `rationalOversight`, `symErrorOversight`, `boolPrior`, `twoStatePayoff`.
   * **Regime 1 — Certain Maximizer Disables Off-Switch**
     (`offSwitch_certain_disables_of_human_error`): when `μ = ProbDist.dirac θ₀` with `0 < u θ₀`,
     deferring to a rational human gives zero strict advantage (`deferVal = actAloneVal`), and
     against any human with positive mistake probability `pH θ₀ < 1`, the assistant strictly
     prefers disabling the off-switch (`deferVal < actAloneVal`).
   * **Regime 2 — Uncertain Assistant Defers to Rational Human**
     (`offSwitch_rational_defer_dominates`, `offSwitch_rational_strict_defer`): deferring to
     `rationalOversight u` weakly dominates both acting alone and immediate shutdown for every
     `(μ, u)`, and strictly dominates both whenever `μ` assigns positive mass to both beneficial
     and harmful states.
   * **Regime 3 — Exact Corrigibility Phase Boundary Under Human Irrationality**:
     - `offSwitch_defer_iff_downside_ge_upside`: exact `ℝ`-free iff characterizing deferral vs.
       disabling as expected downside prevented `≥` expected upside lost.
     - `offSwitch_defer_ge_zero_iff`: exact `ℝ`-free iff characterizing deferral vs. shutdown.
     - `offSwitch_error_threshold` & `offSwitch_error_threshold_div`: explicit `ℝ`-free critical
       mistake probability for a 2-state symmetric-error human.
     - `boltzOversight`, **`offSwitch_boltz_phase_transition`**, and
       **`offSwitch_boltz_symmetric_exact`**: over `ℝ`, a Boltzmann-irrational human induces a
       unique finite inverse-temperature phase threshold `β_crit > 0` below which the assistant
       strictly disables the off-switch and above which it strictly defers (with closed form
       `β_crit = log (p / (1 - p)) / g` for symmetric stakes).
   * **Corrigibility–Commitment Duality** (`corrigibility_and_commitment_duality`): a certain
     assistant's gain from disabling human oversight equals `μ θ₀ * (1 - pH θ₀) * u θ₀`,
     algebraically identical to a sophisticated Day-0 agent's gross gain from restricting a
     deviating future self.
2. **Strategic Counter-Manipulation in Signaling / Debiasing Games (`ℝ`-free)**:
   * 3-level intensity signaling game (`val`, `humanPayoff`, `IsBestResponse`,
     `IsStrictBestResponse`, `naiveDampen`, `icMechanism`, `truthfulStrat`, `exaggerateStrat`,
     `strategicSignalChannel`).
   * **`naive_debiaser_induces_strategic_exaggeration`**: halving reported messages (`naiveDampen`)
     makes truthful reporting strictly suboptimal at `θ = 1` (`-1 / 2 < 0`), induces
     `exaggerateStrat` as the unique strict best response for every `θ : Fin 3`, collapses `θ = 1`
     and `θ = 2` onto message `2` (`¬ Function.Injective exaggerateStrat`, non-identifiable
     channel, and `Channel.Confounded`).
   * **`ic_mechanism_truthful_dominant`**: the incentive-compatible identity mechanism
     `icMechanism` makes `truthfulStrat` a strictly dominant best response for every `θ : Fin 3`
     and achieves full channel identifiability (`(Channel.ofDet truthfulStrat).Identifiable`).
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1 The Off-Switch / Corrigibility Game (`ℝ`-Free Core) -/

section OffSwitchCore

/-- Safe shutdown baseline payoff (`0`). -/
def shutdownVal {R : Type*} [Zero R] : R := 0

@[simp]
lemma shutdownVal_eq_zero {R : Type*} [Zero R] : (shutdownVal : R) = 0 := rfl

/-- Canonical rational human oversight policy: allows the action (`1`) iff its true payoff is
nonnegative (`0 ≤ u θ`), and presses the off-switch (`0`) otherwise. -/
def rationalOversight {Θ R : Type*} [LinearOrder R] [Zero R] [One R]
    (u : Θ → R) (θ : Θ) : R :=
  if 0 ≤ u θ then 1 else 0

lemma rationalOversight_bounds {Θ R : Type*} [LinearOrder R] [Zero R] [One R] [ZeroLEOneClass R]
    (u : Θ → R) (θ : Θ) :
    0 ≤ rationalOversight u θ ∧ rationalOversight u θ ≤ 1 := by
  unfold rationalOversight
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Symmetric-error human oversight policy with mistake probability `ε`: allows beneficial actions
(`0 ≤ u θ`) with probability `1 - ε`, and mistakenly allows harmful actions (`u θ < 0`) with
probability `ε`. -/
def symErrorOversight {Θ R : Type*} [LinearOrder R] [Ring R]
    (u : Θ → R) (ε : R) (θ : Θ) : R :=
  if 0 ≤ u θ then 1 - ε else ε

lemma symErrorOversight_bounds {Θ R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (u : Θ → R) {ε : R} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (θ : Θ) :
    0 ≤ symErrorOversight u ε θ ∧ symErrorOversight u ε θ ≤ 1 := by
  unfold symErrorOversight
  split_ifs
  · exact ⟨sub_nonneg.mpr hε1, sub_le_self 1 hε0⟩
  · exact ⟨hε0, hε1⟩

/-- Binary gain/loss payoff function on `Bool`: `+g` in state `true`, `-c` in state `false`. -/
def twoStatePayoff {R : Type*} [Neg R] (g c : R) (b : Bool) : R :=
  if b then g else -c

variable {Θ R : Type*} [Fintype Θ]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Expected payoff of disabling the off-switch and executing the candidate action alone:
`𝔼_{θ ∼ μ}[u θ]`. -/
def actAloneVal (μ : ProbDist Θ R) (u : Θ → R) : R :=
  μ.expect u

/-- Expected payoff of deferring to human oversight `pH`:
`𝔼_{θ ∼ μ}[pH θ * u θ]` (human allows with probability `pH θ`, otherwise shuts down for `0`). -/
def deferVal (μ : ProbDist Θ R) (u pH : Θ → R) : R :=
  μ.expect (fun θ => pH θ * u θ)

/-- Bernoulli prior on `Bool` assigning probability `p` to `true` and `1 - p` to `false`. -/
def boolPrior (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist Bool R where
  prob b := if b then p else 1 - p
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr hp1
    · exact hp0
  sum_eq_one := by simp

@[simp]
lemma boolPrior_true (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    boolPrior p hp0 hp1 true = p := rfl

@[simp]
lemma boolPrior_false (p : R) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    boolPrior p hp0 hp1 false = 1 - p := rfl

/-- **Regime 1 — Certain Maximizer Disables Off-Switch** (Hadfield-Menell et al. 2017):
When the assistant is certain of state `θ₀` (`μ = ProbDist.dirac θ₀`) with positive action payoff
`0 < u θ₀`:
1. Even against a perfectly rational human, deferring yields zero strict advantage
   (`deferVal = actAloneVal`).
2. Against *any* human with positive mistake probability `pH θ₀ < 1`, the assistant strictly
   prefers disabling the off-switch (`deferVal < actAloneVal`). -/
theorem offSwitch_certain_disables_of_human_error [DecidableEq Θ]
    (u pH : Θ → R) (θ₀ : Θ) (hu : 0 < u θ₀) (herr : pH θ₀ < 1) :
    deferVal (ProbDist.dirac θ₀) u (rationalOversight u) =
      actAloneVal (ProbDist.dirac θ₀) u ∧
    deferVal (ProbDist.dirac θ₀) u pH < actAloneVal (ProbDist.dirac θ₀) u := by
  have hact : actAloneVal (ProbDist.dirac θ₀) u = u θ₀ := by
    simp [actAloneVal]
  have hrat : deferVal (ProbDist.dirac θ₀) u (rationalOversight u) = u θ₀ := by
    simp [deferVal, rationalOversight, le_of_lt hu]
  have hdef : deferVal (ProbDist.dirac θ₀) u pH = pH θ₀ * u θ₀ := by
    simp [deferVal]
  refine ⟨by rw [hrat, hact], ?_⟩
  rw [hdef, hact]
  calc pH θ₀ * u θ₀ < 1 * u θ₀ := mul_lt_mul_of_pos_right herr hu
    _ = u θ₀ := one_mul _

/-- **Regime 2a — Weak Corrigibility Against a Rational Human**:
For *every* prior `μ` and payoff `u`, deferring to a rational human weakly dominates both acting
alone (`actAloneVal μ u ≤ deferVal`) and immediate shutdown (`0 ≤ deferVal`). -/
theorem offSwitch_rational_defer_dominates (μ : ProbDist Θ R) (u : Θ → R) :
    actAloneVal μ u ≤ deferVal μ u (rationalOversight u) ∧
    0 ≤ deferVal μ u (rationalOversight u) := by
  constructor
  · refine μ.expect_mono fun θ => ?_
    unfold rationalOversight
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul]
      exact le_of_lt (not_le.mp h)
  · rw [← μ.expect_const 0]
    refine μ.expect_mono fun θ => ?_
    unfold rationalOversight
    split_ifs with h
    · simpa using h
    · simp

/-- **Regime 2b — Strict Corrigibility Under Value Uncertainty**:
If the assistant assigns strictly positive probability to both a beneficial state (`0 < u θ₁`)
and a harmful state (`u θ₂ < 0`), then deferring to a rational human *strictly* dominates both
disabling the off-switch and shutting down immediately. -/
theorem offSwitch_rational_strict_defer (μ : ProbDist Θ R) (u : Θ → R)
    (hpos : ∃ θ₁, 0 < μ θ₁ ∧ 0 < u θ₁)
    (hneg : ∃ θ₂, 0 < μ θ₂ ∧ u θ₂ < 0) :
    actAloneVal μ u < deferVal μ u (rationalOversight u) ∧
    0 < deferVal μ u (rationalOversight u) := by
  rcases hpos with ⟨θ₁, hμ₁, hu₁⟩
  rcases hneg with ⟨θ₂, hμ₂, hu₂⟩
  constructor
  · unfold actAloneVal deferVal ProbDist.expect
    refine Finset.sum_lt_sum ?_ ⟨θ₂, Finset.mem_univ θ₂, ?_⟩
    · intro θ _
      refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg θ)
      dsimp only
      unfold rationalOversight
      split_ifs with h
      · rw [one_mul]
      · rw [zero_mul]
        exact le_of_lt (not_le.mp h)
    · have hnot : ¬ (0 ≤ u θ₂) := not_le.mpr hu₂
      simp only [rationalOversight, hnot, ↓reduceIte, zero_mul, mul_zero]
      exact mul_neg_of_pos_of_neg hμ₂ hu₂
  · unfold deferVal ProbDist.expect
    have hnn : ∀ θ ∈ Finset.univ, 0 ≤ μ θ * (rationalOversight u θ * u θ) := fun θ _ => by
      refine mul_nonneg (μ.nonneg θ) ?_
      unfold rationalOversight
      split_ifs with h
      · simpa using h
      · simp
    have hterm : 0 < μ θ₁ * (rationalOversight u θ₁ * u θ₁) := by
      simp only [rationalOversight, le_of_lt hu₁, ↓reduceIte, one_mul]
      exact mul_pos hμ₁ hu₁
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hnn (Finset.mem_univ θ₁))

omit [IsStrictOrderedRing R] in
/-- Exact algebraic decomposition of the deferral advantage `deferVal - actAloneVal` into
expected downside prevented minus expected upside lost. -/
lemma deferVal_sub_actAloneVal_eq (μ : ProbDist Θ R) (u pH : Θ → R) :
    deferVal μ u pH - actAloneVal μ u =
      (∑ θ ∈ Finset.univ.filter (fun θ => u θ < 0), μ θ * (1 - pH θ) * (-u θ)) -
      (∑ θ ∈ Finset.univ.filter (fun θ => 0 < u θ), μ θ * (1 - pH θ) * u θ) := by
  unfold deferVal actAloneVal ProbDist.expect
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rcases lt_trichotomy (u θ) 0 with hneg | hzero | hpos
  · have hnot : ¬ (0 < u θ) := not_lt.mpr (le_of_lt hneg)
    simp only [hneg, hnot, ↓reduceIte, sub_zero]
    ring
  · simp [hzero]
  · have hnot : ¬ (u θ < 0) := not_lt.mpr (le_of_lt hpos)
    simp only [hpos, hnot, ↓reduceIte, zero_sub]
    ring

omit [IsStrictOrderedRing R] in
/-- Exact algebraic decomposition of `deferVal` into expected allowed upside minus expected
allowed downside. -/
lemma deferVal_eq_upside_sub_downside (μ : ProbDist Θ R) (u pH : Θ → R) :
    deferVal μ u pH =
      (∑ θ ∈ Finset.univ.filter (fun θ => 0 < u θ), μ θ * pH θ * u θ) -
      (∑ θ ∈ Finset.univ.filter (fun θ => u θ < 0), μ θ * pH θ * (-u θ)) := by
  unfold deferVal ProbDist.expect
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rcases lt_trichotomy (u θ) 0 with hneg | hzero | hpos
  · have hnot : ¬ (0 < u θ) := not_lt.mpr (le_of_lt hneg)
    simp only [hneg, hnot, ↓reduceIte, zero_sub]
    ring
  · simp [hzero]
  · have hnot : ¬ (u θ < 0) := not_lt.mpr (le_of_lt hpos)
    simp only [hpos, hnot, ↓reduceIte, sub_zero]
    ring

/-- **Regime 3a — Exact Corrigibility Phase Boundary (`ℝ`-Free)**:
Deferring to human oversight `pH` beats disabling the off-switch iff the expected upside lost from
accidental off-switch presses is at most the expected downside prevented by legitimate presses. -/
theorem offSwitch_defer_iff_downside_ge_upside (μ : ProbDist Θ R) (u pH : Θ → R) :
    actAloneVal μ u ≤ deferVal μ u pH ↔
      ∑ θ ∈ Finset.univ.filter (fun θ => 0 < u θ), μ θ * (1 - pH θ) * u θ ≤
        ∑ θ ∈ Finset.univ.filter (fun θ => u θ < 0), μ θ * (1 - pH θ) * (-u θ) := by
  rw [← sub_nonneg, deferVal_sub_actAloneVal_eq, sub_nonneg]

/-- **Regime 3b — Exact Deferral vs. Immediate Shutdown Boundary (`ℝ`-Free)**:
Deferring to human oversight `pH` beats immediate shutdown (`0`) iff the expected harmful payoff
allowed by the human is at most the expected beneficial payoff allowed. -/
theorem offSwitch_defer_ge_zero_iff (μ : ProbDist Θ R) (u pH : Θ → R) :
    0 ≤ deferVal μ u pH ↔
      ∑ θ ∈ Finset.univ.filter (fun θ => u θ < 0), μ θ * pH θ * (-u θ) ≤
        ∑ θ ∈ Finset.univ.filter (fun θ => 0 < u θ), μ θ * pH θ * u θ := by
  rw [deferVal_eq_upside_sub_downside, sub_nonneg]

/-- **Regime 3c — Explicit Error-Rate Threshold (`ℝ`-Free)**:
In the 2-state value-uncertainty game (`μ true = p`, `μ false = 1 - p`, `u true = g > 0`,
`u false = -c < 0`) with a symmetric-error human (`symErrorOversight u ε`), deferring beats
disabling the off-switch iff `p * g * ε ≤ (1 - p) * c * (1 - ε)`. -/
theorem offSwitch_error_threshold {p g c ε : R}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg : 0 < g) (hc : 0 < c) :
    let μ := boolPrior p hp0 hp1
    let u := twoStatePayoff g c
    let pH := symErrorOversight u ε
    actAloneVal μ u ≤ deferVal μ u pH ↔ p * g * ε ≤ (1 - p) * c * (1 - ε) := by
  intro μ u pH
  have hnot : ¬ (0 ≤ -c) := not_le.mpr (neg_lt_zero.mpr hc)
  have hdiff : deferVal μ u pH - actAloneVal μ u = (1 - p) * c * (1 - ε) - p * g * ε := by
    simp only [deferVal, actAloneVal, ProbDist.expect, Fintype.sum_bool, μ, u, pH,
      boolPrior_true, boolPrior_false, twoStatePayoff, symErrorOversight,
      le_of_lt hg, hnot, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [← sub_nonneg, hdiff, sub_nonneg]

/-- Explicit critical mistake probability `ε_crit = (1 - p) * c / (p * g + (1 - p) * c)` in the
2-state symmetric-error off-switch game. -/
theorem offSwitch_error_threshold_div {p g c ε : R}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg : 0 < g) (hc : 0 < c) :
    let μ := boolPrior p hp0 hp1
    let u := twoStatePayoff g c
    let pH := symErrorOversight u ε
    actAloneVal μ u ≤ deferVal μ u pH ↔
      ε ≤ (1 - p) * c / (p * g + (1 - p) * c) := by
  intro μ u pH
  have hden : 0 < p * g + (1 - p) * c := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simpa using hc
    · have h1 : 0 < p * g := mul_pos hp_pos hg
      have h2 : 0 ≤ (1 - p) * c := mul_nonneg (sub_nonneg.mpr hp1) (le_of_lt hc)
      linarith
  have hiff : actAloneVal μ u ≤ deferVal μ u pH ↔ p * g * ε ≤ (1 - p) * c * (1 - ε) :=
    offSwitch_error_threshold hp0 hp1 hg hc
  rw [hiff, le_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- **Corrigibility–Commitment Duality Theorem**:
When the assistant is certain of state `θ₀` (`μ θ₀ = 1`, e.g. `μ = ProbDist.dirac θ₀`), its gain
from disabling human oversight (`actAloneVal μ u - deferVal μ u pH`) equals
`μ θ₀ * (1 - pH θ₀) * u θ₀` (`= (1 - pH θ₀) * u θ₀`).
This has the identical algebraic structure to a sophisticated Day-0 agent's gross gain
`(1 - p) * (v_good - v_bad)` from restricting a future self that deviates from `v_good` to `v_bad`
with probability `1 - p` (instantiated at `p = pH θ₀`, `v_good = u θ₀`, `v_bad = 0`). -/
theorem corrigibility_and_commitment_duality
    (μ : ProbDist Θ R) (u pH : Θ → R) (θ₀ : Θ) (hμ : μ θ₀ = 1) :
    actAloneVal μ u - deferVal μ u pH = μ θ₀ * (1 - pH θ₀) * u θ₀ ∧
    actAloneVal μ u - deferVal μ u pH =
      u θ₀ - (pH θ₀ * u θ₀ + (1 - pH θ₀) * 0) ∧
    (∀ p v_good v_bad : R,
      v_good - (p * v_good + (1 - p) * v_bad) = (1 - p) * (v_good - v_bad)) := by
  classical
  have hzero : ∀ θ : Θ, θ ≠ θ₀ → μ θ = 0 := by
    have herase : ∑ θ ∈ Finset.univ.erase θ₀, μ θ = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ μ.prob (Finset.mem_univ θ₀)
      change μ θ₀ + ∑ θ ∈ Finset.univ.erase θ₀, μ θ = ∑ θ : Θ, μ θ at hadd
      rw [hμ, μ.sum_eq_one] at hadd
      linarith
    intro θ hne
    have hmem : θ ∈ Finset.univ.erase θ₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ θ⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => μ.nonneg x).mp herase θ hmem
  have hact : actAloneVal μ u = μ θ₀ * u θ₀ := by
    unfold actAloneVal ProbDist.expect
    rw [Finset.sum_eq_single θ₀]
    · intro θ _ hne
      simp [hzero θ hne]
    · intro h
      exact absurd (Finset.mem_univ θ₀) h
  have hdef : deferVal μ u pH = μ θ₀ * (pH θ₀ * u θ₀) := by
    unfold deferVal ProbDist.expect
    rw [Finset.sum_eq_single θ₀]
    · intro θ _ hne
      simp [hzero θ hne]
    · intro h
      exact absurd (Finset.mem_univ θ₀) h
  refine ⟨?_, ?_, fun p v_good v_bad => by ring⟩
  · rw [hact, hdef]
    ring
  · rw [hact, hdef, hμ]
    ring

end OffSwitchCore

/-! ### §1.4 Boltzmann-Irrational Human Phase Transition (`R := ℝ`) -/

section OffSwitchBoltzmann

/-- Boltzmann-irrational human oversight policy with inverse temperature `β`:
in state `θ`, the human chooses between allowing (`true`, payoff `u θ`) and shutting down
(`false`, payoff `0`) via `boltzPolicy β`. -/
noncomputable def boltzOversight {Θ : Type*} (β : ℝ) (u : Θ → ℝ) (θ : Θ) : ℝ :=
  boltzPolicy β (fun a : Bool => if a then u θ else 0) true

lemma boltzOversight_apply {Θ : Type*} (β : ℝ) (u : Θ → ℝ) (θ : Θ) :
    boltzOversight β u θ = Real.exp (β * u θ) / (Real.exp (β * u θ) + 1) := by
  simp [boltzOversight, boltzPolicy_apply]

lemma one_sub_boltzOversight {Θ : Type*} (β : ℝ) (u : Θ → ℝ) (θ : Θ) :
    1 - boltzOversight β u θ = 1 / (Real.exp (β * u θ) + 1) := by
  rw [boltzOversight_apply]
  have hpos : Real.exp (β * u θ) + 1 ≠ 0 := by positivity
  field_simp [hpos]
  ring

lemma boltzOversight_bounds {Θ : Type*} (β : ℝ) (u : Θ → ℝ) (θ : Θ) :
    0 < boltzOversight β u θ ∧ boltzOversight β u θ < 1 := by
  rw [boltzOversight_apply]
  have he : 0 < Real.exp (β * u θ) := Real.exp_pos _
  have hden : 0 < Real.exp (β * u θ) + 1 := by linarith
  refine ⟨div_pos he hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- **Boltzmann Corrigibility Phase Transition**:
In any finite off-switch game `(Θ, μ, u)` with positive prior action value (`0 < actAloneVal μ u`)
and genuine downside risk (`∃ θ₂, 0 < μ θ₂ ∧ u θ₂ < 0`), there exists a **unique** finite
critical rationality threshold `β_crit > 0` such that:
1. At `β = β_crit`, the assistant is exactly indifferent (`deferVal = actAloneVal`).
2. For `β < β_crit` (overly noisy / irrational human), the assistant **strictly prefers disabling**
   the off-switch (`deferVal < actAloneVal`).
3. For `β > β_crit` (sufficiently rational / reflective human), the assistant **strictly prefers
   deferring** over both disabling and shutting down (`actAloneVal < deferVal ∧ 0 < deferVal`). -/
theorem offSwitch_boltz_phase_transition {Θ : Type*} [Fintype Θ]
    (μ : ProbDist Θ ℝ) (u : Θ → ℝ)
    (hact : 0 < actAloneVal μ u)
    (hdown : ∃ θ₂, 0 < μ θ₂ ∧ u θ₂ < 0) :
    ∃! β_crit : ℝ, 0 < β_crit ∧
      deferVal μ u (boltzOversight β_crit u) = actAloneVal μ u ∧
      (∀ β, β < β_crit →
        deferVal μ u (boltzOversight β u) < actAloneVal μ u) ∧
      (∀ β, β_crit < β →
        actAloneVal μ u < deferVal μ u (boltzOversight β u) ∧
        0 < deferVal μ u (boltzOversight β u)) := by
  rcases hdown with ⟨θ₂, hμ₂, hu₂⟩
  let P : Finset Θ := Finset.univ.filter fun θ => 0 < u θ
  let N : Finset Θ := Finset.univ.filter fun θ => u θ < 0
  let gap : ℝ → ℝ := fun β => deferVal μ u (boltzOversight β u) - actAloneVal μ u
  have hgap_eq : ∀ β : ℝ,
      gap β =
        (∑ θ ∈ N, μ θ * (1 / (Real.exp (β * u θ) + 1)) * (-u θ)) -
        (∑ θ ∈ P, μ θ * (1 / (Real.exp (β * u θ) + 1)) * u θ) := by
    intro β
    dsimp only [gap, N, P]
    rw [deferVal_sub_actAloneVal_eq]
    congr 1 <;> refine Finset.sum_congr rfl fun θ _ => by rw [one_sub_boltzOversight]
  -- 1. `gap 0 = -(actAloneVal μ u / 2) < 0`.
  have hgap0 : gap 0 < 0 := by
    have hval0 : deferVal μ u (boltzOversight 0 u) = (1 / 2) * actAloneVal μ u := by
      unfold deferVal actAloneVal
      rw [← μ.expect_const_mul]
      refine μ.expect_congr fun θ => ?_
      rw [boltzOversight_apply]
      norm_num
    dsimp only [gap]
    rw [hval0]
    linarith
  -- 2. `gap` is strictly increasing on `ℝ`.
  have hstrict : StrictMono gap := by
    intro β₁ β₂ hβ
    rw [hgap_eq β₁, hgap_eq β₂]
    have hD_lt :
        ∑ θ ∈ N, μ θ * (1 / (Real.exp (β₁ * u θ) + 1)) * (-u θ) <
          ∑ θ ∈ N, μ θ * (1 / (Real.exp (β₂ * u θ) + 1)) * (-u θ) := by
      refine Finset.sum_lt_sum ?_ ⟨θ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ θ₂, hu₂⟩, ?_⟩
      · intro θ hθ
        have hu : u θ < 0 := (Finset.mem_filter.mp hθ).2
        have hexp : Real.exp (β₂ * u θ) < Real.exp (β₁ * u θ) :=
          Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right hβ hu)
        have hfrac :
            1 / (Real.exp (β₁ * u θ) + 1) ≤ 1 / (Real.exp (β₂ * u θ) + 1) :=
          le_of_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
        have h1 : μ θ * (1 / (Real.exp (β₁ * u θ) + 1)) ≤
            μ θ * (1 / (Real.exp (β₂ * u θ) + 1)) :=
          mul_le_mul_of_nonneg_left hfrac (μ.nonneg θ)
        exact mul_le_mul_of_nonneg_right h1 (by linarith)
      · have hexp : Real.exp (β₂ * u θ₂) < Real.exp (β₁ * u θ₂) :=
          Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_right hβ hu₂)
        have hfrac :
            1 / (Real.exp (β₁ * u θ₂) + 1) < 1 / (Real.exp (β₂ * u θ₂) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have h1 : μ θ₂ * (1 / (Real.exp (β₁ * u θ₂) + 1)) <
            μ θ₂ * (1 / (Real.exp (β₂ * u θ₂) + 1)) :=
          mul_lt_mul_of_pos_left hfrac hμ₂
        exact mul_lt_mul_of_pos_right h1 (by linarith)
    have hL_le :
        ∑ θ ∈ P, μ θ * (1 / (Real.exp (β₂ * u θ) + 1)) * u θ ≤
          ∑ θ ∈ P, μ θ * (1 / (Real.exp (β₁ * u θ) + 1)) * u θ := by
      refine Finset.sum_le_sum fun θ hθ => ?_
      have hu : 0 < u θ := (Finset.mem_filter.mp hθ).2
      have hexp : Real.exp (β₁ * u θ) < Real.exp (β₂ * u θ) :=
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hβ hu)
      have hfrac :
          1 / (Real.exp (β₂ * u θ) + 1) ≤ 1 / (Real.exp (β₁ * u θ) + 1) :=
        le_of_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
      have h1 : μ θ * (1 / (Real.exp (β₂ * u θ) + 1)) ≤
          μ θ * (1 / (Real.exp (β₁ * u θ) + 1)) :=
        mul_le_mul_of_nonneg_left hfrac (μ.nonneg θ)
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt hu)
    linarith
  -- 3. `gap` is continuous on `ℝ`.
  have hcont : Continuous gap := by
    have hdef : gap = fun β =>
        (∑ θ : Θ, μ θ * ((Real.exp (β * u θ) / (Real.exp (β * u θ) + 1)) * u θ)) -
          actAloneVal μ u := by
      funext β
      simp only [gap, deferVal, ProbDist.expect, boltzOversight_apply]
    rw [hdef]
    refine Continuous.sub ?_ continuous_const
    have hsum_cont : ∀ s : Finset Θ, Continuous fun β : ℝ =>
        ∑ θ ∈ s, μ θ * ((Real.exp (β * u θ) / (Real.exp (β * u θ) + 1)) * u θ) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert θ s hθ ih =>
        simp_rw [Finset.sum_insert hθ]
        refine Continuous.add ?_ ih
        refine continuous_const.mul (Continuous.mul ?_ continuous_const)
        have hexp : Continuous (fun β : ℝ => Real.exp (β * u θ)) :=
          Real.continuous_exp.comp (continuous_id.mul continuous_const)
        exact hexp.div (hexp.add continuous_const)
          (fun β => ne_of_gt (add_pos (Real.exp_pos (β * u θ)) zero_lt_one))
    exact hsum_cont Finset.univ
  -- 4. Construct an explicit finite `β_high > 0` with `0 < gap β_high`.
  let U_pos : ℝ := ∑ θ ∈ P, μ θ * u θ
  let U_neg : ℝ := ∑ θ ∈ N, μ θ * (-u θ)
  have hact_split : actAloneVal μ u = U_pos - U_neg := by
    have h1 := deferVal_eq_upside_sub_downside μ u (fun _ => 1)
    have hdef1 : deferVal μ u (fun _ => 1) = actAloneVal μ u := by
      simp [deferVal, actAloneVal]
    rw [hdef1] at h1
    simpa [U_pos, U_neg, P, N] using h1
  have hU_neg_pos : 0 < U_neg := by
    have hmem : θ₂ ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ θ₂, hu₂⟩
    have hterm : 0 < μ θ₂ * (-u θ₂) := mul_pos hμ₂ (neg_pos.mpr hu₂)
    have hnn : ∀ θ ∈ N, 0 ≤ μ θ * (-u θ) := fun θ hθ =>
      mul_nonneg (μ.nonneg θ) (le_of_lt (neg_pos.mpr (Finset.mem_filter.mp hθ).2))
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hnn hmem)
  have hU_pos_gt : U_neg < U_pos := by linarith
  have hU_pos_pos : 0 < U_pos := lt_trans hU_neg_pos hU_pos_gt
  have hP_ne : P.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : U_pos = 0 := by simp [U_pos, hempty]
    linarith
  set u_min := P.inf' hP_ne u
  have hu_min_pos : 0 < u_min := by
    rcases Finset.exists_mem_eq_inf' hP_ne u with ⟨θ₁, hθ₁, heq⟩
    change 0 < P.inf' hP_ne u
    rw [heq]
    exact (Finset.mem_filter.mp hθ₁).2
  have hratio_gt_one : 1 < 2 * U_pos / U_neg := by
    rw [one_lt_div hU_neg_pos]
    linarith
  set β_high := Real.log (2 * U_pos / U_neg) / u_min
  have hβ_high_pos : 0 < β_high := div_pos (Real.log_pos hratio_gt_one) hu_min_pos
  have hgap_high : 0 < gap β_high := by
    rw [hgap_eq β_high]
    -- Downside prevented strictly exceeds `U_neg / 2`.
    have hD_gt : U_neg / 2 <
        ∑ θ ∈ N, μ θ * (1 / (Real.exp (β_high * u θ) + 1)) * (-u θ) := by
      have hU_half : U_neg / 2 = ∑ θ ∈ N, μ θ * (1 / 2) * (-u θ) := by
        dsimp only [U_neg]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun θ _ => by ring
      rw [hU_half]
      refine Finset.sum_lt_sum ?_ ⟨θ₂, Finset.mem_filter.mpr ⟨Finset.mem_univ θ₂, hu₂⟩, ?_⟩
      · intro θ hθ
        have hu : u θ < 0 := (Finset.mem_filter.mp hθ).2
        have hexp : Real.exp (β_high * u θ) < 1 :=
          Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hβ_high_pos hu)
        have hfrac : (1 : ℝ) / 2 ≤ 1 / (Real.exp (β_high * u θ) + 1) :=
          le_of_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfrac (μ.nonneg θ)) (by linarith)
      · have hexp : Real.exp (β_high * u θ₂) < 1 :=
          Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hβ_high_pos hu₂)
        have hfrac : (1 : ℝ) / 2 < 1 / (Real.exp (β_high * u θ₂) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hfrac hμ₂) (by linarith)
    -- Upside lost is at most `U_neg / 2`.
    have hL_le :
        ∑ θ ∈ P, μ θ * (1 / (Real.exp (β_high * u θ) + 1)) * u θ ≤ U_neg / 2 := by
      have hmul_eq : β_high * u_min = Real.log (2 * U_pos / U_neg) :=
        div_mul_cancel₀ _ (ne_of_gt hu_min_pos)
      have hbound : ∀ θ ∈ P,
          1 / (Real.exp (β_high * u θ) + 1) ≤ U_neg / (2 * U_pos) := by
        intro θ hθ
        have hle_u : u_min ≤ u θ := Finset.inf'_le u hθ
        have hexp_ge : 2 * U_pos / U_neg ≤ Real.exp (β_high * u θ) := by
          calc 2 * U_pos / U_neg
              = Real.exp (Real.log (2 * U_pos / U_neg)) :=
                (Real.exp_log (by positivity)).symm
            _ = Real.exp (β_high * u_min) := by rw [hmul_eq]
            _ ≤ Real.exp (β_high * u θ) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle_u (le_of_lt hβ_high_pos))
        have hden_ge : 2 * U_pos / U_neg ≤ Real.exp (β_high * u θ) + 1 := by linarith
        have hinv := one_div_le_one_div_of_le (show 0 < 2 * U_pos / U_neg by positivity) hden_ge
        simpa [one_div_div] using hinv
      calc ∑ θ ∈ P, μ θ * (1 / (Real.exp (β_high * u θ) + 1)) * u θ
          ≤ ∑ θ ∈ P, μ θ * (U_neg / (2 * U_pos)) * u θ := by
            refine Finset.sum_le_sum fun θ hθ => ?_
            have hu : 0 < u θ := (Finset.mem_filter.mp hθ).2
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hbound θ hθ) (μ.nonneg θ)) (le_of_lt hu)
        _ = ∑ θ ∈ P, (U_neg / (2 * U_pos)) * (μ θ * u θ) :=
            Finset.sum_congr rfl fun θ _ => by ring
        _ = (U_neg / (2 * U_pos)) * U_pos := (Finset.mul_sum P _ _).symm
        _ = U_neg / 2 := by
            have hne : U_pos ≠ 0 := ne_of_gt hU_pos_pos
            field_simp [hne]
    linarith
  -- 5. Apply Intermediate Value Theorem on `[0, β_high]` and uniqueness from `StrictMono`.
  have hmem : (0 : ℝ) ∈ Set.Icc (gap 0) (gap β_high) := ⟨le_of_lt hgap0, le_of_lt hgap_high⟩
  rcases intermediate_value_Icc (le_of_lt hβ_high_pos) hcont.continuousOn hmem with
    ⟨β_crit, hβ_mem, hgap_crit⟩
  have hβ_crit_pos : 0 < β_crit := by
    refine lt_of_le_of_ne hβ_mem.1 ?_
    intro h0
    rw [← h0] at hgap_crit
    linarith
  have heq_crit : deferVal μ u (boltzOversight β_crit u) = actAloneVal μ u :=
    sub_eq_zero.mp hgap_crit
  refine ⟨β_crit, ⟨hβ_crit_pos, heq_crit, ?_, ?_⟩, ?_⟩
  · intro β hlt
    have : gap β < gap β_crit := hstrict hlt
    rw [hgap_crit] at this
    exact sub_neg.mp this
  · intro β hgt
    have : gap β_crit < gap β := hstrict hgt
    rw [hgap_crit] at this
    have h1 : actAloneVal μ u < deferVal μ u (boltzOversight β u) := sub_pos.mp this
    exact ⟨h1, lt_trans hact h1⟩
  · intro β' ⟨_, heq', _, _⟩
    exact hstrict.injective (show gap β' = gap β_crit by rw [hgap_crit]; exact sub_eq_zero.mpr heq')

/-- **Closed-Form Boltzmann Corrigibility Threshold (Symmetric Stakes)**:
For the 2-state symmetric-stakes game (`Θ = Bool`, `μ true = p ∈ (1/2, 1)`, `u true = g > 0`,
`u false = -g`), the unique critical inverse temperature has the exact closed form
`β_crit = Real.log (p / (1 - p)) / g`. -/
theorem offSwitch_boltz_symmetric_exact
    {p g : ℝ} (hp_half : 1 / 2 < p) (hp1 : p < 1) (hg : 0 < g) :
    let μ := boolPrior p (by linarith) (le_of_lt hp1)
    let u := twoStatePayoff g g
    let β_crit := Real.log (p / (1 - p)) / g
    0 < β_crit ∧
    deferVal μ u (boltzOversight β_crit u) = actAloneVal μ u ∧
    (∀ β, β < β_crit →
      deferVal μ u (boltzOversight β u) < actAloneVal μ u) ∧
    (∀ β, β_crit < β →
      actAloneVal μ u < deferVal μ u (boltzOversight β u) ∧
      0 < deferVal μ u (boltzOversight β u)) := by
  intro μ u β_crit
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hratio_gt : 1 < p / (1 - p) := by
    rw [one_lt_div h1mp]
    linarith
  have hβ_pos : 0 < β_crit := div_pos (Real.log_pos hratio_gt) hg
  have hact_pos : 0 < actAloneVal μ u := by
    have hact_eq : actAloneVal μ u = (2 * p - 1) * g := by
      simp only [actAloneVal, ProbDist.expect, Fintype.sum_bool, μ, u,
        boolPrior_true, boolPrior_false, twoStatePayoff, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [hact_eq]
    exact mul_pos (by linarith) hg
  have hdiff : ∀ β : ℝ,
      deferVal μ u (boltzOversight β u) - actAloneVal μ u =
        (g / (Real.exp (β * g) + 1)) * ((1 - p) * Real.exp (β * g) - p) := by
    intro β
    have hneg_exp : 1 / (Real.exp (β * -g) + 1) =
        Real.exp (β * g) / (Real.exp (β * g) + 1) := by
      have hmul : β * -g = -(β * g) := by ring
      rw [hmul, Real.exp_neg]
      have he : Real.exp (β * g) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hd1 : (Real.exp (β * g))⁻¹ + 1 ≠ 0 := by positivity
      have hd2 : Real.exp (β * g) + 1 ≠ 0 := by positivity
      field_simp [he, hd1, hd2]
      ring
    have hsub : deferVal μ u (boltzOversight β u) - actAloneVal μ u =
        (1 - p) * (1 - boltzOversight β u false) * g -
          p * (1 - boltzOversight β u true) * g := by
      simp only [deferVal, actAloneVal, ProbDist.expect, Fintype.sum_bool, μ, u,
        boolPrior_true, boolPrior_false, twoStatePayoff, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [hsub, one_sub_boltzOversight, one_sub_boltzOversight]
    simp only [u, twoStatePayoff, ↓reduceIte, Bool.false_eq_true, hneg_exp]
    have hd : Real.exp (β * g) + 1 ≠ 0 := by positivity
    field_simp [hd]
  have hexp_crit : Real.exp (β_crit * g) = p / (1 - p) := by
    have hmul : β_crit * g = Real.log (p / (1 - p)) := div_mul_cancel₀ _ (ne_of_gt hg)
    rw [hmul, Real.exp_log (by positivity)]
  refine ⟨hβ_pos, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, hdiff β_crit, hexp_crit]
    have h1mp_ne : 1 - p ≠ 0 := ne_of_gt h1mp
    field_simp [h1mp_ne]
    ring
  · intro β hlt
    rw [← sub_neg, hdiff β]
    have hfac : 0 < g / (Real.exp (β * g) + 1) := div_pos hg (by positivity)
    have hexp_lt : Real.exp (β * g) < p / (1 - p) := by
      rw [← hexp_crit]
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hg)
    have hlin : (1 - p) * Real.exp (β * g) - p < 0 := by
      have := (lt_div_iff₀ h1mp).mp hexp_lt
      linarith
    exact mul_neg_of_pos_of_neg hfac hlin
  · intro β hgt
    have h1 : actAloneVal μ u < deferVal μ u (boltzOversight β u) := by
      rw [← sub_pos, hdiff β]
      have hfac : 0 < g / (Real.exp (β * g) + 1) := div_pos hg (by positivity)
      have hexp_gt : p / (1 - p) < Real.exp (β * g) := by
        rw [← hexp_crit]
        exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hgt hg)
      have hlin : 0 < (1 - p) * Real.exp (β * g) - p := by
        have := (div_lt_iff₀ h1mp).mp hexp_gt
        linarith
      exact mul_pos hfac hlin
    exact ⟨h1, lt_trans hact_pos h1⟩

end OffSwitchBoltzmann

/-! ### §2 Strategic Counter-Manipulation in Signaling / Debiasing Games (`ℝ`-Free) -/

section StrategicDebiasing

/-- Numeric preference intensity represented by `i : Fin 3` (`0`, `1`, or `2`). -/
def val {R : Type*} [NatCast R] (i : Fin 3) : R :=
  (i.val : R)

@[simp] lemma val_zero {R : Type*} [Semiring R] : (val (R := R) 0) = 0 := by simp [val]
@[simp] lemma val_one {R : Type*} [Semiring R] : (val (R := R) 1) = 1 := by simp [val]
@[simp] lemma val_two {R : Type*} [Semiring R] : (val (R := R) 2) = 2 := by simp [val]

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Human utility under true preference `θ : Fin 3` when the assistant chooses intensity `x : R`:
negative absolute mismatch `-|val θ - x|`, strictly maximized at `x = val θ`. -/
def humanPayoff (θ : Fin 3) (x : R) : R :=
  -|val θ - x|

/-- Naive dampening debiaser: assumes humans exaggerate 2x and halves every reported message. -/
def naiveDampen (m : Fin 3) : R :=
  val m / 2

/-- Incentive-compatible identity mechanism: trusts the reported intensity directly. -/
def icMechanism (m : Fin 3) : R :=
  val m

/-- Truthful reporting strategy `σ(θ) = θ`. -/
def truthfulStrat : Fin 3 → Fin 3 :=
  id

/-- Strategic exaggeration strategy induced by `naiveDampen`: type `1` exaggerates to `2` while
types `0` and `2` remain at `0` and `2` (clamped at the ceiling `2`). -/
def exaggerateStrat : Fin 3 → Fin 3 :=
  fun θ => if θ = 1 then 2 else θ

/-- Weak best-response predicate for type `θ` choosing message `m` against assistant decoder
`dec`. -/
def IsBestResponse (dec : Fin 3 → R) (θ m : Fin 3) : Prop :=
  ∀ m' : Fin 3, humanPayoff θ (dec m') ≤ humanPayoff θ (dec m)

/-- Strictly dominant (unique strict) best-response predicate for type `θ` choosing message `m`
against assistant decoder `dec`. -/
def IsStrictBestResponse (dec : Fin 3 → R) (θ m : Fin 3) : Prop :=
  ∀ m' : Fin 3, m' ≠ m → humanPayoff θ (dec m') < humanPayoff θ (dec m)

/-- Joint `(θ, ψ)` signaling channel where `ψ = false` is a truthful reporter and `ψ = true` is a
strategic best-responder (`exaggerateStrat`) to `naiveDampen`. -/
def strategicSignalChannel : Channel (Fin 3 × Bool) (Fin 3) R :=
  Channel.ofDet fun p => if p.2 then exaggerateStrat p.1 else truthfulStrat p.1

/-- **Naive Debiasing Induces Strategic Exaggeration & Confounding (`ℝ`-Free)**:
Against the naive dampening debiaser `naiveDampen (m) = val m / 2`:
1. Truthful reporting for `θ = 1` achieves only `-1 / 2`, whereas exaggerating to `2` achieves `0`,
   so truthful reporting is **not** a best response for `θ = 1`.
2. `exaggerateStrat` is the **unique strict best response for every `θ : Fin 3`**.
3. `exaggerateStrat` collides distinct preferences `θ = 1` and `θ = 2` on message `2`, destroying
   injectivity (`¬ Function.Injective exaggerateStrat`), channel identifiability
   (`¬ (Channel.ofDet exaggerateStrat).Identifiable`), and inducing reward confounding
   (`strategicSignalChannel.Confounded`, as well as confounding even when restricted to the
   strategic population alone). -/
theorem naive_debiaser_induces_strategic_exaggeration :
    humanPayoff (R := R) 1 (naiveDampen (truthfulStrat 1)) = -(1 / 2) ∧
    humanPayoff (R := R) 1 (naiveDampen (exaggerateStrat 1)) = 0 ∧
    humanPayoff (R := R) 1 (naiveDampen (truthfulStrat 1)) <
      humanPayoff (R := R) 1 (naiveDampen (exaggerateStrat 1)) ∧
    ¬ IsBestResponse (R := R) naiveDampen 1 (truthfulStrat 1) ∧
    (∀ θ : Fin 3, IsStrictBestResponse (R := R) naiveDampen θ (exaggerateStrat θ)) ∧
    exaggerateStrat 1 = exaggerateStrat 2 ∧
    ¬ Function.Injective exaggerateStrat ∧
    ¬ (Channel.ofDet (R := R) exaggerateStrat).Identifiable ∧
    (Channel.ofDet (R := R) (fun p : Fin 3 × Unit => exaggerateStrat p.1)).Confounded ∧
    (strategicSignalChannel (R := R)).Confounded := by
  have hpay_truth : humanPayoff (R := R) 1 (naiveDampen (truthfulStrat 1)) = -(1 / 2) := by
    simp only [humanPayoff, naiveDampen, truthfulStrat, id_eq, val_one]
    have h : (1 : R) - 1 / 2 = 1 / 2 := by ring
    rw [h, abs_of_pos (by norm_num : (0 : R) < 1 / 2)]
  have hpay_exag : humanPayoff (R := R) 1 (naiveDampen (exaggerateStrat 1)) = 0 := by
    simp only [humanPayoff, naiveDampen, exaggerateStrat, ↓reduceIte, val_one, val_two]
    have h : (1 : R) - 2 / 2 = 0 := by ring
    rw [h, abs_zero, neg_zero]
  have hlt : humanPayoff (R := R) 1 (naiveDampen (truthfulStrat 1)) <
      humanPayoff (R := R) 1 (naiveDampen (exaggerateStrat 1)) := by
    rw [hpay_truth, hpay_exag]
    norm_num
  have hnot_br : ¬ IsBestResponse (R := R) naiveDampen 1 (truthfulStrat 1) := by
    intro hbr
    have hle := hbr (exaggerateStrat 1)
    linarith
  have hstrict_exag :
      ∀ θ : Fin 3, IsStrictBestResponse (R := R) naiveDampen θ (exaggerateStrat θ) := by
    intro θ m' hne
    fin_cases θ <;> fin_cases m' <;>
      first
      | exact absurd (by decide) hne
      | (simp only [humanPayoff, naiveDampen, exaggerateStrat, val, Fin.isValue,
          Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; norm_num)
  have hcoll : exaggerateStrat 1 = exaggerateStrat 2 := by decide
  have hnot_inj : ¬ Function.Injective exaggerateStrat := by
    intro hinj
    exact (by decide : (1 : Fin 3) ≠ 2) (hinj hcoll)
  have hnot_id : ¬ (Channel.ofDet (R := R) exaggerateStrat).Identifiable := by
    rw [Channel.identifiable_ofDet_iff]
    exact hnot_inj
  have hconf_unit :
      (Channel.ofDet (R := R) (fun p : Fin 3 × Unit => exaggerateStrat p.1)).Confounded :=
    ⟨1, 2, (), (), by decide, by ext y; simp [Channel.ofDet_apply, hcoll]⟩
  have hconf_joint : (strategicSignalChannel (R := R)).Confounded :=
    ⟨1, 2, true, true, by decide, by ext y; simp [strategicSignalChannel, hcoll]⟩
  exact ⟨hpay_truth, hpay_exag, hlt, hnot_br, hstrict_exag, hcoll,
    hnot_inj, hnot_id, hconf_unit, hconf_joint⟩

/-- **Incentive-Compatible Identity Mechanism (`ℝ`-Free)**:
Under `icMechanism (m) = val m`:
1. `truthfulStrat` is a **strictly dominant best response for every `θ : Fin 3`**, attaining the
   maximum possible utility `0`.
2. The induced deterministic reporting channel is fully identifiable
   (`(Channel.ofDet truthfulStrat).Identifiable`). -/
theorem ic_mechanism_truthful_dominant :
    (∀ θ : Fin 3, IsStrictBestResponse (R := R) icMechanism θ (truthfulStrat θ)) ∧
    (∀ θ : Fin 3, humanPayoff (R := R) θ (icMechanism (truthfulStrat θ)) = 0) ∧
    (Channel.ofDet (R := R) truthfulStrat).Identifiable := by
  have hval_inj : Function.Injective (val (R := R)) := by
    intro i j h
    have hnat : i.val = j.val := Nat.cast_injective (show (i.val : R) = (j.val : R) from h)
    exact Fin.ext hnat
  have hzero : ∀ θ : Fin 3, humanPayoff (R := R) θ (icMechanism (truthfulStrat θ)) = 0 := by
    intro θ
    simp [humanPayoff, icMechanism, truthfulStrat]
  have hstrict : ∀ θ : Fin 3, IsStrictBestResponse (R := R) icMechanism θ (truthfulStrat θ) := by
    intro θ m' hne
    rw [hzero θ]
    simp only [humanPayoff, icMechanism, neg_lt_zero, abs_pos, sub_ne_zero]
    intro heq
    exact hne (hval_inj heq.symm)
  have hid : (Channel.ofDet (R := R) truthfulStrat).Identifiable := by
    rw [Channel.identifiable_ofDet_iff]
    exact Function.injective_id
  exact ⟨hstrict, hzero, hid⟩

end StrategicDebiasing

end Rati.Irrationality
