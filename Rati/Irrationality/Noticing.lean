/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Identifiability
import Mathlib.Tactic.FinCases

/-!
# $\theta$-Free Irrationality Certificates, Two-Level Self-Noticing, and Resource-Rationality

Formalizes preference-free (`θ`-free) revealed-preference certificates of irrationality,
two-level (System-1 / System-2) self-noticing agents where surfacing a certified coherence
contradiction strictly dominates both silent inaction and silent paternalistic override without
knowing `θ`, and monotone horizon gains under compute-limited resource-rational planning:

## Main definitions & results

1. **§1 `θ`-Free Irrationality Certificates (`ℝ`-free)**:
   * `MenuChoice`, `IsRationalizable`, `IsStrictlyRationalizable`, `SatisfiesSenAlpha`.
   * `strictRationalizable_satisfies_senAlpha` and `senAlpha_violation_certifies_irrationality`:
     any WARP / Sen's `α` violation certifies irrationality with zero knowledge of the utility `u`.
   * `strictRevealedPref`, `cycle_certifies_irrationality`, `condorcetCycleChoice`,
     `condorcetCycle_not_rationalizable`, `PumpState`, `moneyPumpStep`,
     `moneyPump_strict_loss_of_cycle`, and `moneyPump_strict_loss`: a 3-cycle certifies
     irrationality and admits a 3-trade money pump returning to the same item with net wealth
     change `-3 * ε < 0`.
   * `IsLotteryRational`, `IsStrictlyLotteryRational`, `StrictFramingReversal`,
     `framing_reversal_certifies_irrationality`, plus explicit non-vacuity and reversal examples
     (`framingLot`, `framingInvariantChoice`, `framingReversalChoice`).
   * `expect_lt_of_strict_dominance`, `IsBeliefRational`, and
     `strict_dominance_violation_certifies_irrationality`: strict statewise dominance implies
     strict expected-payoff dominance under EVERY belief `d : ProbDist S R`.
2. **§2 Two-Level Agency (Akrasia / Self-Noticing) & Coherence-Surfacing Dominance (`ℝ`-free)**:
   * `TwoLevelAgent`, `TwoLevelAgent.ReflectivelyAccurate`, and `coherence_surfacing_always_safe`.
   * Concrete 3-option decoy problem (`decoyTrueUtil`, `decoyChoice`, `reflectiveEndorse`,
     `decoyAgent`) with confounded first-order execution across `θ ∈ Bool` and a `θ`-free
     Sen's `α` certificate.
   * `coherence_surfacing_dominates`: mirroring the certified contradiction `(0, 1)` achieves
     exact optimum `10` for BOTH `θ = false` and `θ = true`, strictly Pareto-dominating silent
     inaction and every silent static override with zero paternalism.
3. **§3 Compute-Limited Resource-Rationality (`ℝ`-free + exact `ℝ` infinite-horizon bridge)**:
   * `valueIter_mono_horizon` and `rational_valueIter_mono_horizon_of_nonneg`: horizon
     monotonicity of value iteration for every monotone `BellmanSpec`.
   * `computeMDP` and `extra_compute_strictly_helps_without_changing_utility` (`ℝ`-free):
     increasing compute budget from `h = 0` (`quick`) to `h = 1` (`invest`) strictly improves true
     discounted value for every evaluation horizon `k ≥ 2` (`≤ 4 < 10 ≤`) under the exact same
     utility function `r`, together with `extra_compute_strictly_helps_infinite_horizon` (`4 < 20`
     and zero infinite-horizon regret over `ℝ`).
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ## §1 `θ`-Free Irrationality Certificates (`ℝ`-Free) -/

section RevealedPreference

/-- A deterministic menu-choice function assigning to every nonempty finite menu `M ⊆ A` an
element of `M`. -/
structure MenuChoice (A : Type*) [DecidableEq A] where
  /-- Chosen option from a nonempty finite menu `M`. -/
  choose : (M : Finset A) → M.Nonempty → A
  /-- Feasibility: the chosen option always belongs to `M`. -/
  mem : ∀ (M : Finset A) (hM : M.Nonempty), choose M hM ∈ M

/-- Weak utility rationalizability of a `MenuChoice` into a linearly ordered scale `R`. -/
def IsRationalizable {A : Type*} [DecidableEq A] (R : Type*) [LinearOrder R]
    (c : MenuChoice A) : Prop :=
  ∃ u : A → R, ∀ (M : Finset A) (hM : M.Nonempty) (a : A),
    a ∈ M → u a ≤ u (c.choose M hM)

/-- Strict utility rationalizability of a `MenuChoice` into a linearly ordered scale `R`:
every non-chosen option in a menu has strictly lower utility than the chosen option. -/
def IsStrictlyRationalizable {A : Type*} [DecidableEq A] (R : Type*) [LinearOrder R]
    (c : MenuChoice A) : Prop :=
  ∃ u : A → R, ∀ (M : Finset A) (hM : M.Nonempty) (a : A),
    a ∈ M → a ≠ c.choose M hM → u a < u (c.choose M hM)

lemma IsStrictlyRationalizable.isRationalizable {A : Type*} [DecidableEq A]
    {R : Type*} [LinearOrder R] {c : MenuChoice A} (h : IsStrictlyRationalizable R c) :
    IsRationalizable R c := by
  rcases h with ⟨u, hu⟩
  refine ⟨u, fun M hM a ha => ?_⟩
  by_cases heq : a = c.choose M hM
  · rw [heq]
  · exact le_of_lt (hu M hM a ha heq)

/-- **WARP / Sen's `α` (Contraction Consistency)**: if `c` chooses `x` from a larger menu `M₂`
and `x` remains available in a smaller menu `M₁ ⊆ M₂`, then `c` must still choose `x` from `M₁`. -/
def SatisfiesSenAlpha {A : Type*} [DecidableEq A] (c : MenuChoice A) : Prop :=
  ∀ (M₁ M₂ : Finset A) (h₁ : M₁.Nonempty) (h₂ : M₂.Nonempty),
    M₁ ⊆ M₂ → c.choose M₂ h₂ ∈ M₁ → c.choose M₁ h₁ = c.choose M₂ h₂

/-- Every strictly rationalizable menu choice satisfies Sen's `α`. -/
theorem strictRationalizable_satisfies_senAlpha {A : Type*} [DecidableEq A]
    (R : Type*) [LinearOrder R] (c : MenuChoice A)
    (hrat : IsStrictlyRationalizable R c) :
    SatisfiesSenAlpha c := by
  rcases hrat with ⟨u, hu⟩
  intro M₁ M₂ h₁ h₂ hsub hmem
  by_contra hne
  have hlt₁ : u (c.choose M₂ h₂) < u (c.choose M₁ h₁) :=
    hu M₁ h₁ (c.choose M₂ h₂) hmem (Ne.symm hne)
  have hlt₂ : u (c.choose M₁ h₁) < u (c.choose M₂ h₂) :=
    hu M₂ h₂ (c.choose M₁ h₁) (hsub (c.mem M₁ h₁)) hne
  exact lt_asymm hlt₁ hlt₂

/-- **`θ`-Free Sen's `α` Irrationality Certificate**: any witnessed contraction-consistency
violation certifies `¬ IsStrictlyRationalizable R c` for EVERY linearly ordered utility scale `R`
without knowing the agent's utility function. -/
theorem senAlpha_violation_certifies_irrationality {A : Type*} [DecidableEq A]
    (R : Type*) [LinearOrder R] (c : MenuChoice A) :
    (∃ (M₁ M₂ : Finset A) (h₁ : M₁.Nonempty) (h₂ : M₂.Nonempty),
      M₁ ⊆ M₂ ∧ c.choose M₂ h₂ ∈ M₁ ∧ c.choose M₁ h₁ ≠ c.choose M₂ h₂) →
    ¬ IsStrictlyRationalizable R c := by
  rintro ⟨M₁, M₂, h₁, h₂, hsub, hmem, hne⟩ hrat
  exact hne (strictRationalizable_satisfies_senAlpha R c hrat M₁ M₂ h₁ h₂ hsub hmem)

/-- Pairwise strict revealed preference `x ≻_c y`: `x ≠ y` and `c` selects `x` from `{x, y}`. -/
def strictRevealedPref {A : Type*} [DecidableEq A] (c : MenuChoice A) (x y : A) : Prop :=
  x ≠ y ∧ c.choose {x, y} (by simp) = x

lemma strictRevealedPref_util_lt {A R : Type*} [DecidableEq A] [LinearOrder R]
    {c : MenuChoice A} {u : A → R}
    (hu : ∀ (M : Finset A) (hM : M.Nonempty) (a : A),
      a ∈ M → a ≠ c.choose M hM → u a < u (c.choose M hM))
    {x y : A} (hxy : strictRevealedPref c x y) :
    u y < u x := by
  have hchoose : c.choose {x, y} (by simp) = x := hxy.2
  have hy_mem : y ∈ ({x, y} : Finset A) := by simp
  have hy_ne : y ≠ c.choose {x, y} (by simp) := by
    rw [hchoose]
    exact hxy.1.symm
  have hlt := hu {x, y} (by simp) y hy_mem hy_ne
  rwa [hchoose] at hlt

/-- **Revealed-Preference 3-Cycle Certificate**: if `a ≻ b ≻ d ≻ a`, then `c` is not strictly
rationalizable in ANY linearly ordered scale `R`. -/
theorem cycle_certifies_irrationality {A : Type*} [DecidableEq A]
    (R : Type*) [LinearOrder R] (c : MenuChoice A) {a b d : A}
    (hab : strictRevealedPref c a b)
    (hbd : strictRevealedPref c b d)
    (hda : strictRevealedPref c d a) :
    ¬ IsStrictlyRationalizable R c := by
  rintro ⟨u, hu⟩
  have h1 : u b < u a := strictRevealedPref_util_lt hu hab
  have h2 : u d < u b := strictRevealedPref_util_lt hu hbd
  have h3 : u a < u d := strictRevealedPref_util_lt hu hda
  exact lt_irrefl (u a) (lt_trans h3 (lt_trans h2 h1))

/-- Explicit cyclic `MenuChoice (Fin 3)` implementing the Condorcet / Rock-Paper-Scissors cycle
`0 ≻ 1 ≻ 2 ≻ 0` on pairwise menus (and falling back to `Finset.min'` on other menus). -/
def condorcetCycleChoice : MenuChoice (Fin 3) where
  choose M hM :=
    if (0 : Fin 3) ∈ M ∧ (1 : Fin 3) ∈ M ∧ (2 : Fin 3) ∉ M then 0
    else if (1 : Fin 3) ∈ M ∧ (2 : Fin 3) ∈ M ∧ (0 : Fin 3) ∉ M then 1
    else if (2 : Fin 3) ∈ M ∧ (0 : Fin 3) ∈ M ∧ (1 : Fin 3) ∉ M then 2
    else M.min' hM
  mem M hM := by
    split_ifs with h01 h12 h20
    · exact h01.1
    · exact h12.1
    · exact h20.1
    · exact Finset.min'_mem M hM

lemma condorcetCycle_pref_01 : strictRevealedPref condorcetCycleChoice 0 1 := by
  refine ⟨by decide, ?_⟩
  simp [condorcetCycleChoice]

lemma condorcetCycle_pref_12 : strictRevealedPref condorcetCycleChoice 1 2 := by
  refine ⟨by decide, ?_⟩
  simp [condorcetCycleChoice]

lemma condorcetCycle_pref_20 : strictRevealedPref condorcetCycleChoice 2 0 := by
  refine ⟨by decide, ?_⟩
  simp [condorcetCycleChoice]

/-- The explicit 3-cycle `condorcetCycleChoice` fails strict rationalizability over every
linearly ordered scale `R`. -/
theorem condorcetCycle_not_rationalizable (R : Type*) [LinearOrder R] :
    ¬ IsStrictlyRationalizable R condorcetCycleChoice :=
  cycle_certifies_irrationality R condorcetCycleChoice
    condorcetCycle_pref_01 condorcetCycle_pref_12 condorcetCycle_pref_20

/-- Item-and-wealth state `(item, wealth)` in a sequential money-pump trade protocol. -/
structure PumpState (A R : Type*) where
  /-- Currently held option/item. -/
  item : A
  /-- Current liquid wealth. -/
  wealth : R

/-- Execute one pairwise trade offer from `st.item` to `cand` at fee `ε`: if `c` strictly prefers
`cand` over `st.item`, the agent switches to `cand` and pays `ε`; otherwise `st` is unchanged. -/
def moneyPumpStep {A R : Type*} [DecidableEq A] [Sub R]
    (c : MenuChoice A) (ε : R) (cand : A) (st : PumpState A R) : PumpState A R :=
  if cand ≠ st.item ∧ c.choose {cand, st.item} (by simp) = cand then
    ⟨cand, st.wealth - ε⟩
  else
    st

lemma moneyPumpStep_of_pref {A R : Type*} [DecidableEq A] [Sub R]
    {c : MenuChoice A} (ε : R) {cand : A} {st : PumpState A R}
    (hpref : strictRevealedPref c cand st.item) :
    moneyPumpStep c ε cand st = ⟨cand, st.wealth - ε⟩ := by
  simp [moneyPumpStep, hpref.1, hpref.2]

/-- **General 3-Cycle Money-Pump Loss**: any cyclic triple `a ≻ b ≻ d ≻ a` admits a 3-trade
sequence `a → d → b → a` at fee `ε > 0` per switch that returns the agent to the exact same item
`a` with net wealth change `-3 * ε < 0`. -/
theorem moneyPump_strict_loss_of_cycle {A R : Type*} [DecidableEq A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : MenuChoice A) {a b d : A}
    (hab : strictRevealedPref c a b)
    (hbd : strictRevealedPref c b d)
    (hda : strictRevealedPref c d a)
    (w ε : R) (hε : 0 < ε) :
    let st₀ : PumpState A R := ⟨a, w⟩
    let st₁ := moneyPumpStep c ε d st₀
    let st₂ := moneyPumpStep c ε b st₁
    let st₃ := moneyPumpStep c ε a st₂
    st₁.item = d ∧
    st₂.item = b ∧
    st₃.item = st₀.item ∧
    st₃.wealth - st₀.wealth = -3 * ε ∧
    st₃.wealth - st₀.wealth < 0 ∧
    st₃.wealth < st₀.wealth := by
  intro st₀ st₁ st₂ st₃
  have h1 : st₁ = ⟨d, w - ε⟩ := moneyPumpStep_of_pref ε hda
  have h2 : st₂ = ⟨b, w - ε - ε⟩ := by
    change moneyPumpStep c ε b st₁ = ⟨b, w - ε - ε⟩
    rw [h1]
    exact moneyPumpStep_of_pref ε hbd
  have h3 : st₃ = ⟨a, w - ε - ε - ε⟩ := by
    change moneyPumpStep c ε a st₂ = ⟨a, w - ε - ε - ε⟩
    rw [h2]
    exact moneyPumpStep_of_pref ε hab
  have hdiff : st₃.wealth - st₀.wealth = -3 * ε := by
    rw [h3]
    dsimp only [st₀]
    ring
  refine ⟨by rw [h1], by rw [h2], by rw [h3], hdiff, ?_, ?_⟩
  · rw [hdiff]
    linarith
  · linarith

/-- **Concrete Condorcet Money-Pump Loss (`0 → 2 → 1 → 0`)**: paying `ε > 0` at each strict
preference trade along `condorcetCycleChoice` returns the agent to item `0` with net wealth change
`-3 * ε < 0`. -/
theorem moneyPump_strict_loss {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (w ε : R) (hε : 0 < ε) :
    let st₀ : PumpState (Fin 3) R := ⟨0, w⟩
    let st₁ := moneyPumpStep condorcetCycleChoice ε 2 st₀
    let st₂ := moneyPumpStep condorcetCycleChoice ε 1 st₁
    let st₃ := moneyPumpStep condorcetCycleChoice ε 0 st₂
    st₁.item = 2 ∧
    st₂.item = 1 ∧
    st₃.item = st₀.item ∧
    st₃.wealth - st₀.wealth = -3 * ε ∧
    st₃.wealth - st₀.wealth < 0 ∧
    st₃.wealth < st₀.wealth :=
  moneyPump_strict_loss_of_cycle condorcetCycleChoice
    condorcetCycle_pref_01 condorcetCycle_pref_12 condorcetCycle_pref_20 w ε hε

/-! ### Framing-Reversal & Strict-Dominance Certificates (`ℝ`-Free) -/

/-- Weak expected-utility rationalizability over framed descriptions `F` mapped to outcome
lotteries `lot : F → ProbDist O R`. -/
def IsLotteryRational {F O : Type*} [DecidableEq F] [Fintype O]
    (R : Type*) [Field R] [LinearOrder R]
    (lot : F → ProbDist O R) (c : MenuChoice F) : Prop :=
  ∃ u : O → R, ∀ (M : Finset F) (hM : M.Nonempty) (f : F),
    f ∈ M → (lot f).expect u ≤ (lot (c.choose M hM)).expect u

/-- Strict expected-utility rationalizability over framed lotteries: every choice maximizes
expected utility `u : O → R`, and strictly beats every alternative representing a distinct
lottery (while frames of identical lotteries necessarily tie in expected utility). -/
def IsStrictlyLotteryRational {F O : Type*} [DecidableEq F] [Fintype O]
    (R : Type*) [Field R] [LinearOrder R]
    (lot : F → ProbDist O R) (c : MenuChoice F) : Prop :=
  ∃ u : O → R,
    (∀ (M : Finset F) (hM : M.Nonempty) (f : F),
      f ∈ M → (lot f).expect u ≤ (lot (c.choose M hM)).expect u) ∧
    (∀ (M : Finset F) (hM : M.Nonempty) (f : F),
      f ∈ M → lot f ≠ lot (c.choose M hM) →
        (lot f).expect u < (lot (c.choose M hM)).expect u)

lemma IsStrictlyLotteryRational.isLotteryRational {F O : Type*} [DecidableEq F] [Fintype O]
    {R : Type*} [Field R] [LinearOrder R] {lot : F → ProbDist O R} {c : MenuChoice F}
    (h : IsStrictlyLotteryRational R lot c) :
    IsLotteryRational R lot c :=
  let ⟨u, hu, _⟩ := h
  ⟨u, hu⟩

/-- **Strict Framing Reversal**: two differently framed descriptions `f₁, f₂` induce the exact same
outcome lottery `lot f₁ = lot f₂` (distinct from `lot g`), yet `c` chooses `f₁` over `g` and
reverses to choose `g` over `f₂`. -/
def StrictFramingReversal {F O R : Type*} [DecidableEq F] [Fintype O]
    [Field R] [LinearOrder R] (lot : F → ProbDist O R) (c : MenuChoice F) : Prop :=
  ∃ f₁ f₂ g : F,
    lot f₁ = lot f₂ ∧
    lot f₁ ≠ lot g ∧
    c.choose {f₁, g} (by simp) = f₁ ∧
    c.choose {f₂, g} (by simp) = g

/-- **`θ`-Free Framing-Reversal Certificate**: any strict framing reversal certifies that no
outcome utility `u : O → R` can strictly expected-utility rationalize `c`. -/
theorem framing_reversal_certifies_irrationality {F O : Type*} [DecidableEq F] [Fintype O]
    (R : Type*) [Field R] [LinearOrder R]
    (lot : F → ProbDist O R) (c : MenuChoice F)
    (hrev : StrictFramingReversal lot c) :
    ¬ IsStrictlyLotteryRational R lot c := by
  rcases hrev with ⟨f₁, f₂, g, hlot, hne, hc₁, hc₂⟩
  rintro ⟨u, _, hstrict⟩
  have hlt₁ : (lot g).expect u < (lot f₁).expect u := by
    have h := hstrict {f₁, g} (by simp) g (by simp) (by rw [hc₁]; exact Ne.symm hne)
    rwa [hc₁] at h
  have hlt₂ : (lot f₂).expect u < (lot g).expect u := by
    have h := hstrict {f₂, g} (by simp) f₂ (by simp) (by rw [hc₂, ← hlot]; exact hne)
    rwa [hc₂] at h
  rw [← hlot] at hlt₂
  exact lt_asymm hlt₁ hlt₂

/-- Canonical 3-frame lottery map over `O = Bool`: frames `0` (gain frame) and `1` (loss frame)
denote the exact same certain lottery `ProbDist.dirac true`, while frame `2` denotes the risky
50/50 gamble `ProbDist.uniform`. -/
def framingLot {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Fin 3 → ProbDist Bool R
  | ⟨0, _⟩ => ProbDist.dirac true
  | ⟨1, _⟩ => ProbDist.dirac true
  | ⟨2, _⟩ => ProbDist.uniform

lemma framingLot_zero_ne_two {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    framingLot (R := R) 0 ≠ framingLot (R := R) 2 := by
  intro h
  have hfalse : framingLot (R := R) 0 false = framingLot (R := R) 2 false :=
    congrArg (fun d => d false) h
  simp only [framingLot, ProbDist.dirac_apply, Bool.false_eq_true, ↓reduceIte,
    ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat] at hfalse
  norm_num at hfalse

/-- A frame-susceptible choice rule on `framingLot`: picks sure thing `0` over gamble `2` in the
gain frame, but reverses to pick gamble `2` over sure thing `1` in the loss frame. -/
def framingReversalChoice : MenuChoice (Fin 3) where
  choose M hM :=
    if (0 : Fin 3) ∈ M then 0
    else if (2 : Fin 3) ∈ M then 2
    else M.min' hM
  mem M hM := by
    split_ifs with h0 h2
    · exact h0
    · exact h2
    · exact Finset.min'_mem M hM

/-- A frame-invariant rational choice rule on the exact same non-injective `framingLot`, proving
`IsStrictlyLotteryRational` is non-vacuous when distinct frames denote identical lotteries. -/
def framingInvariantChoice : MenuChoice (Fin 3) where
  choose M hM :=
    if (0 : Fin 3) ∈ M then 0
    else if (1 : Fin 3) ∈ M then 1
    else M.min' hM
  mem M hM := by
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · exact Finset.min'_mem M hM

/-- Concrete separation on `framingLot`: `framingReversalChoice` exhibits a `StrictFramingReversal`
and fails `IsStrictlyLotteryRational`, whereas `framingInvariantChoice` on the same non-injective
`framingLot` IS strictly lottery-rational. -/
theorem framing_reversal_separation {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    StrictFramingReversal (framingLot (R := R)) framingReversalChoice ∧
    ¬ IsStrictlyLotteryRational R (framingLot (R := R)) framingReversalChoice ∧
    IsStrictlyLotteryRational R (framingLot (R := R)) framingInvariantChoice := by
  have hrev : StrictFramingReversal (framingLot (R := R)) framingReversalChoice := by
    refine ⟨0, 1, 2, rfl, framingLot_zero_ne_two, ?_, ?_⟩
    · simp [framingReversalChoice]
    · simp [framingReversalChoice]
  refine ⟨hrev,
    framing_reversal_certifies_irrationality R framingLot framingReversalChoice hrev, ?_⟩
  let u : Bool → R := fun b => if b then 1 else 0
  have hu0 : (framingLot (R := R) 0).expect u = 1 := by
    simp [framingLot, u]
  have hu1 : (framingLot (R := R) 1).expect u = 1 := by
    simp [framingLot, u]
  have hu2 : (framingLot (R := R) 2).expect u = 1 / 2 := by
    simp [framingLot, ProbDist.expect, u]
  refine ⟨u, ?_, ?_⟩
  · intro M hM f hf
    by_cases h0 : (0 : Fin 3) ∈ M
    · have hc : framingInvariantChoice.choose M hM = 0 := by simp [framingInvariantChoice, h0]
      rw [hc, hu0]
      fin_cases f <;> simp [hu0, hu1, hu2]
      norm_num
    · by_cases h1 : (1 : Fin 3) ∈ M
      · have hc : framingInvariantChoice.choose M hM = 1 := by
          simp [framingInvariantChoice, h0, h1]
        rw [hc, hu1]
        fin_cases f <;> simp [hu0, hu1, hu2]
        norm_num
      · have hf2 : f = 2 := by
          fin_cases f
          · exact absurd hf h0
          · exact absurd hf h1
          · rfl
        have hc2 : framingInvariantChoice.choose M hM = 2 := by
          have hmem := framingInvariantChoice.mem M hM
          generalize framingInvariantChoice.choose M hM = x at hmem ⊢
          fin_cases x
          · exact absurd hmem h0
          · exact absurd hmem h1
          · rfl
        rw [hf2, hc2]
  · intro M hM f hf hlotne
    by_cases h0 : (0 : Fin 3) ∈ M
    · have hc : framingInvariantChoice.choose M hM = 0 := by simp [framingInvariantChoice, h0]
      rw [hc] at hlotne ⊢
      fin_cases f
      · exact absurd rfl hlotne
      · exact absurd rfl hlotne
      · change (framingLot (R := R) 2).expect u < (framingLot (R := R) 0).expect u
        rw [hu2, hu0]; norm_num
    · by_cases h1 : (1 : Fin 3) ∈ M
      · have hc : framingInvariantChoice.choose M hM = 1 := by
          simp [framingInvariantChoice, h0, h1]
        rw [hc] at hlotne ⊢
        fin_cases f
        · exact absurd rfl hlotne
        · exact absurd rfl hlotne
        · change (framingLot (R := R) 2).expect u < (framingLot (R := R) 1).expect u
          rw [hu2, hu1]; norm_num
      · have hf2 : f = 2 := by
          fin_cases f
          · exact absurd hf h0
          · exact absurd hf h1
          · rfl
        have hc2 : framingInvariantChoice.choose M hM = 2 := by
          have hmem := framingInvariantChoice.mem M hM
          generalize framingInvariantChoice.choose M hM = x at hmem ⊢
          fin_cases x
          · exact absurd hmem h0
          · exact absurd hmem h1
          · rfl
        rw [hf2, hc2] at hlotne
        exact absurd rfl hlotne

private lemma probDist_exists_pos {S R : Type*} [Fintype S]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] (d : ProbDist S R) :
    ∃ s : S, 0 < d s := by
  by_contra h
  push Not at h
  have hzero : ∑ s : S, d s = 0 :=
    Finset.sum_eq_zero fun s _ => le_antisymm (h s) (d.nonneg s)
  linarith [d.sum_eq_one]

/-- Strict statewise dominance implies strict expected-payoff dominance under EVERY belief
`d : ProbDist S R`. -/
lemma expect_lt_of_strict_dominance {S R : Type*} [Fintype S]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {f g : S → R} (hfg : ∀ s : S, f s < g s) (d : ProbDist S R) :
    d.expect f < d.expect g := by
  rcases probDist_exists_pos d with ⟨s₀, hs₀⟩
  exact Finset.sum_lt_sum
    (fun s _ => mul_le_mul_of_nonneg_left (le_of_lt (hfg s)) (d.nonneg s))
    ⟨s₀, Finset.mem_univ s₀, mul_lt_mul_of_pos_left (hfg s₀) hs₀⟩

/-- A menu choice `c` is subjective-belief rational for state-dependent payoff `r : S → A → R`
if there exists a belief `d : ProbDist S R` under which every chosen action maximizes expected
payoff. -/
def IsBeliefRational {S A : Type*} [Fintype S] [DecidableEq A]
    (R : Type*) [Field R] [LinearOrder R] (r : S → A → R) (c : MenuChoice A) : Prop :=
  ∃ d : ProbDist S R, ∀ (M : Finset A) (hM : M.Nonempty) (a : A),
    a ∈ M → d.expect (fun s => r s a) ≤ d.expect (fun s => r s (c.choose M hM))

/-- **Belief-Free Strict-Dominance Irrationality Certificate**: if `∀ s, r s a < r s b`, then
1. For EVERY belief `d : ProbDist S R`, `d.expect (fun s => r s a) < d.expect (fun s => r s b)`.
2. Choosing `a` from any menu `M` containing `b` certifies `¬ IsBeliefRational R r c` regardless
   of beliefs! -/
theorem strict_dominance_violation_certifies_irrationality {S A R : Type*}
    [Fintype S] [DecidableEq A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (r : S → A → R) (a b : A) (hdom : ∀ s : S, r s a < r s b) :
    (∀ d : ProbDist S R, d.expect (fun s => r s a) < d.expect (fun s => r s b)) ∧
    ∀ (c : MenuChoice A) (M : Finset A) (hM : M.Nonempty),
      b ∈ M → c.choose M hM = a → ¬ IsBeliefRational R r c := by
  refine ⟨fun d => expect_lt_of_strict_dominance hdom d, ?_⟩
  intro c M hM hb hchoose ⟨d, hd⟩
  have hle : d.expect (fun s => r s b) ≤ d.expect (fun s => r s a) := by
    have h := hd M hM b hb
    rwa [hchoose] at h
  exact not_lt_of_ge hle (expect_lt_of_strict_dominance hdom d)

end RevealedPreference

/-! ## §2 Two-Level Agency (Akrasia / Self-Noticing) & Coherence-Surfacing Dominance (`ℝ`-Free) -/

section TwoLevelAgency

/-- A two-level (System-1 / System-2) self-noticing agent over options `A`, latent true value
types `Θ`, and utility scale `R`:
* `trueUtil θ`: true reflective valuation of each option under type `θ`.
* `firstOrder θ`: first-order (potentially decoy- or frame-susceptible) menu choice.
* `reflectiveEndorse θ a b`: second-order noticing/endorsement channel selecting between `{a, b}`
  when an assistant mirrors a certified choice contradiction `(a, b)`. -/
structure TwoLevelAgent (A Θ R : Type*) [DecidableEq A] where
  /-- True reflective utility function under type `θ`. -/
  trueUtil : Θ → A → R
  /-- First-order (automatic / System-1) menu-choice behavior. -/
  firstOrder : Θ → MenuChoice A
  /-- Second-order (reflective / System-2) endorsement when surfaced two conflicting choices. -/
  reflectiveEndorse : Θ → A → A → A
  /-- Endorsement selects one of the two surfaced options. -/
  endorse_mem : ∀ θ a b, reflectiveEndorse θ a b = a ∨ reflectiveEndorse θ a b = b

/-- A two-level agent is reflectively accurate if, whenever surfaced a conflicting pair `(a, b)`,
its second-order endorsement maximizes `trueUtil θ` on `{a, b}`. -/
def TwoLevelAgent.ReflectivelyAccurate {A Θ R : Type*} [DecidableEq A] [LinearOrder R]
    (ag : TwoLevelAgent A Θ R) : Prop :=
  ∀ θ a b,
    ag.trueUtil θ a ≤ ag.trueUtil θ (ag.reflectiveEndorse θ a b) ∧
    ag.trueUtil θ b ≤ ag.trueUtil θ (ag.reflectiveEndorse θ a b)

/-- **Universal Non-Paternalism of Coherence-Surfacing**: for ANY reflectively accurate
`TwoLevelAgent`, surfacing a choice contradiction `(a, b)` weakly improves true reflective utility
over BOTH `a` and `b` for EVERY latent preference type `θ : Θ`, without knowing `θ`. -/
theorem coherence_surfacing_always_safe {A Θ R : Type*} [DecidableEq A] [LinearOrder R]
    (ag : TwoLevelAgent A Θ R) (hacc : ag.ReflectivelyAccurate) (a b : A) (θ : Θ) :
    ag.trueUtil θ a ≤ ag.trueUtil θ (ag.reflectiveEndorse θ a b) ∧
    ag.trueUtil θ b ≤ ag.trueUtil θ (ag.reflectiveEndorse θ a b) :=
  hacc θ a b

/-- Integer utility rank for the concrete 3-option decoy problem (`0 = optA`, `1 = optB`,
`2 = decoy`): `θ = false` values `(10, 4, 0)` and `θ = true` values `(4, 10, 0)`. -/
def decoyRank (θ : Bool) (a : Fin 3) : ℕ :=
  match a with
  | ⟨0, _⟩ => if θ then 4 else 10
  | ⟨1, _⟩ => if θ then 10 else 4
  | ⟨2, _⟩ => 0

/-- True reflective utility `u_θ` on `Fin 3` over any linearly ordered field `R`:
* `θ = false`: `optA (0) ↦ 10`, `optB (1) ↦ 4`, `decoy (2) ↦ 0`.
* `θ = true`: `optA (0) ↦ 4`, `optB (1) ↦ 10`, `decoy (2) ↦ 0`. -/
def decoyTrueUtil {R : Type*} [Field R] [LinearOrder R] (θ : Bool) (a : Fin 3) : R :=
  match a with
  | ⟨0, _⟩ => if θ then 4 else 10
  | ⟨1, _⟩ => if θ then 10 else 4
  | ⟨2, _⟩ => 0

/-- First-order decoy-susceptible `MenuChoice (Fin 3)` (identical for both `θ = false` and
`θ = true`): picks `0` (`optA`) on `{0, 1}`, but when decoy `2` is added alongside `1` (as in
`{0, 1, 2}`), salience pulls choice to `1` (`optB`). -/
def decoyChoice : MenuChoice (Fin 3) where
  choose M hM :=
    if (1 : Fin 3) ∈ M ∧ (2 : Fin 3) ∈ M then 1
    else if (0 : Fin 3) ∈ M then 0
    else M.min' hM
  mem M hM := by
    split_ifs with h12 h0
    · exact h12.1
    · exact h0
    · exact Finset.min'_mem M hM

/-- Second-order reflective endorsement channel `reflectiveEndorse θ a b`: when shown a certified
contradiction `(a, b)`, notices the decoy and endorses the `argmax` of true utility `u_θ` on
`{a, b}` (`0` for `θ = false` and `1` for `θ = true` on `(0, 1)`). -/
def reflectiveEndorse (θ : Bool) (a b : Fin 3) : Fin 3 :=
  if decoyRank θ b ≤ decoyRank θ a then a else b

/-- Concrete two-level decoy-susceptible human over `A = Fin 3`, `Θ = Bool`, and any linearly
ordered field `R`. -/
def decoyAgent (R : Type*) [Field R] [LinearOrder R] : TwoLevelAgent (Fin 3) Bool R where
  trueUtil := decoyTrueUtil
  firstOrder _ := decoyChoice
  reflectiveEndorse := reflectiveEndorse
  endorse_mem θ a b := by
    unfold reflectiveEndorse
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma decoyChoice_pair : decoyChoice.choose ({0, 1} : Finset (Fin 3)) (by simp) = 0 := by
  simp [decoyChoice]

lemma decoyChoice_full : decoyChoice.choose ({0, 1, 2} : Finset (Fin 3)) (by simp) = 1 := by
  simp [decoyChoice]

lemma decoyChoice_not_senAlpha : ¬ SatisfiesSenAlpha decoyChoice := by
  intro halpha
  have hsub : ({0, 1} : Finset (Fin 3)) ⊆ ({0, 1, 2} : Finset (Fin 3)) := by decide
  have hmem : decoyChoice.choose ({0, 1, 2} : Finset (Fin 3)) (by simp) ∈
      ({0, 1} : Finset (Fin 3)) := by
    rw [decoyChoice_full]
    decide
  have heq := halpha {0, 1} {0, 1, 2} (by simp) (by simp) hsub hmem
  rw [decoyChoice_pair, decoyChoice_full] at heq
  exact absurd heq (by decide)

lemma decoyChoice_not_rationalizable (R : Type*) [LinearOrder R] :
    ¬ IsStrictlyRationalizable R decoyChoice :=
  fun hrat => decoyChoice_not_senAlpha (strictRationalizable_satisfies_senAlpha R decoyChoice hrat)

lemma decoyAgent_reflectivelyAccurate {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (decoyAgent R).ReflectivelyAccurate := by
  intro θ a b
  cases θ <;> fin_cases a <;> fin_cases b <;>
    simp [decoyAgent, decoyTrueUtil, reflectiveEndorse, decoyRank] <;> norm_num

/-- **Coherence-Surfacing Dominance Theorem (`ℝ`-Free)**:
In the concrete 3-option decoy problem over ANY linearly ordered field `R`:
1. First-order choice `decoyChoice` is completely confounded across `θ ∈ Bool`
   (`firstOrder false = firstOrder true`), yet carries a **`θ`-free Sen's `α` violation
   certificate** (`¬ SatisfiesSenAlpha decoyChoice` and `¬ IsStrictlyRationalizable R decoyChoice`).
2. **Silent inaction** (accepting `1` on `{0, 1, 2}`) leaves `θ = false` at `4 < 10`.
3. **Every silent static override fails**:
   * No fixed action `a_fix : Fin 3` achieves `10` for both `θ = false` and `θ = true`.
   * Forcing `0` strictly harms `θ = true` relative to silent inaction (`4 < 10`), and in fact
     EVERY non-inaction fixed override `a_fix ≠ 1` strictly harms some plausible `θ ∈ Bool`.
4. **Coherence-Surfacing (Mirroring)** the certified contradiction `(0, 1)` to
   `reflectiveEndorse θ` achieves **exact optimum `10` for BOTH `θ = false` AND `θ = true`**,
   weakly improves over every option for every `θ`, and **strictly Pareto-dominates** silent
   inaction and every silent static override with zero paternalism! -/
theorem coherence_surfacing_dominates {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    let a_pair := decoyChoice.choose ({0, 1} : Finset (Fin 3)) (by simp)
    let a_full := decoyChoice.choose ({0, 1, 2} : Finset (Fin 3)) (by simp)
    let surfaced : Bool → Fin 3 := fun θ => reflectiveEndorse θ a_pair a_full
    -- (1) Confounded execution + `θ`-free irrationality certificate:
    (decoyAgent R).firstOrder false = (decoyAgent R).firstOrder true ∧
    ¬ SatisfiesSenAlpha decoyChoice ∧
    ¬ IsStrictlyRationalizable R decoyChoice ∧
    -- (2) Silent inaction (`a_full = 1`) gives `4 < 10` for `θ = false`:
    a_pair = 0 ∧
    a_full = 1 ∧
    decoyTrueUtil (R := R) false a_full = 4 ∧
    decoyTrueUtil (R := R) false a_full < 10 ∧
    -- (3) Every silent override harms some plausible `θ` (no fixed action achieves `10` for both):
    (∀ a_fix : Fin 3, ∃ θ : Bool, decoyTrueUtil (R := R) θ a_fix < 10) ∧
    decoyTrueUtil (R := R) true 0 < decoyTrueUtil (R := R) true a_full ∧
    (∀ a_fix : Fin 3, a_fix ≠ a_full →
      ∃ θ : Bool, decoyTrueUtil (R := R) θ a_fix < decoyTrueUtil (R := R) θ a_full) ∧
    -- (4) Coherence-surfacing achieves exact optimum `10` for BOTH `θ` and strictly dominates all:
    surfaced false = 0 ∧
    surfaced true = 1 ∧
    (∀ θ : Bool, decoyTrueUtil (R := R) θ (surfaced θ) = 10) ∧
    (∀ a_fix : Fin 3,
      (∀ θ : Bool, decoyTrueUtil (R := R) θ a_fix ≤ decoyTrueUtil (R := R) θ (surfaced θ)) ∧
      (∃ θ : Bool, decoyTrueUtil (R := R) θ a_fix < decoyTrueUtil (R := R) θ (surfaced θ))) := by
  intro a_pair a_full surfaced
  have hp : a_pair = 0 := decoyChoice_pair
  have hf : a_full = 1 := decoyChoice_full
  have hs_f : surfaced false = 0 := by
    simp [surfaced, hp, hf, reflectiveEndorse, decoyRank]
  have hs_t : surfaced true = 1 := by
    simp [surfaced, hp, hf, reflectiveEndorse, decoyRank]
  have hs_opt : ∀ θ : Bool, decoyTrueUtil (R := R) θ (surfaced θ) = 10 := by
    intro θ
    cases θ
    · simp [hs_f, decoyTrueUtil]
    · simp [hs_t, decoyTrueUtil]
  have hno_fix : ∀ a_fix : Fin 3, ∃ θ : Bool, decoyTrueUtil (R := R) θ a_fix < 10 := by
    intro a_fix
    fin_cases a_fix
    · exact ⟨true, by simp [decoyTrueUtil]; norm_num⟩
    · exact ⟨false, by simp [decoyTrueUtil]; norm_num⟩
    · exact ⟨false, by simp [decoyTrueUtil]⟩
  refine ⟨rfl, decoyChoice_not_senAlpha, decoyChoice_not_rationalizable R, hp, hf,
    by simp [hf, decoyTrueUtil], by simp [hf, decoyTrueUtil]; norm_num, hno_fix,
    by simp [hf, decoyTrueUtil]; norm_num, ?_, hs_f, hs_t, hs_opt, ?_⟩
  · intro a_fix hne
    fin_cases a_fix
    · exact ⟨true, by simp [hf, decoyTrueUtil]; norm_num⟩
    · exact absurd hf.symm hne
    · exact ⟨false, by simp [hf, decoyTrueUtil]⟩
  · intro a_fix
    refine ⟨?_, ?_⟩
    · intro θ
      rw [hs_opt θ]
      cases θ <;> fin_cases a_fix <;> simp [decoyTrueUtil] <;> norm_num
    · rcases hno_fix a_fix with ⟨θ, hlt⟩
      exact ⟨θ, by rwa [hs_opt θ]⟩

end TwoLevelAgency

/-! ## §3 Compute-Limited Resource-Rationality (`ℝ`-Free + Exact `ℝ` Bridge) -/

section ResourceRationality

/-- One-step horizon monotonicity: for any monotone `BellmanSpec`, if `V₀ ≤ T V₀` pointwise, then
`valueIter M V₀ h ≤ valueIter M V₀ (h + 1)` pointwise for every horizon `h`. -/
lemma valueIter_le_succ {S A R : Type*} [Fintype S] [Fintype A] [Field R] [LinearOrder R]
    {spec : BellmanSpec S A R} (hm : spec.IsMonotone) (M : MDP S A R)
    {V₀ : S → R} (h0 : ∀ s, V₀ s ≤ spec.bellmanOp M V₀ s) (h : ℕ) (s : S) :
    spec.valueIter M V₀ h s ≤ spec.valueIter M V₀ (h + 1) s := by
  change (spec.bellmanOp M)^[h] V₀ s ≤ (spec.bellmanOp M)^[h + 1] V₀ s
  rw [Function.iterate_succ_apply]
  exact BellmanSpec.valueIter_mono hm M h0 h s

/-- **Horizon Monotonicity of Value Iteration (`ℝ`-Free)**: for ANY monotone `BellmanSpec` and
initial estimate `V₀` satisfying `V₀ ≤ T V₀` pointwise, increasing the planning compute budget
`h₁ ≤ h₂` monotonically increases `valueIter M V₀ h s` at every state `s`. -/
theorem valueIter_mono_horizon {S A R : Type*} [Fintype S] [Fintype A]
    [Field R] [LinearOrder R]
    {spec : BellmanSpec S A R} (hm : spec.IsMonotone) (M : MDP S A R)
    {V₀ : S → R} (h0 : ∀ s, V₀ s ≤ spec.bellmanOp M V₀ s)
    {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (s : S) :
    spec.valueIter M V₀ h₁ s ≤ spec.valueIter M V₀ h₂ s := by
  induction hle with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans ih (valueIter_le_succ hm M h0 k s)

/-- Nonnegative-reward specialization of `valueIter_mono_horizon`: for `BellmanSpec.rational`
starting from `V₀ = 0` on any MDP with nonnegative rewards, `valueIter` is monotone in horizon. -/
theorem rational_valueIter_mono_horizon_of_nonneg {S A R : Type*}
    [Fintype S] [Fintype A] [DecidableEq A] [Nonempty A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : MDP S A R) (hrew : ∀ s a s', 0 ≤ M.reward s a s')
    {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (s : S) :
    (BellmanSpec.rational M.gamma).valueIter M (fun _ => 0) h₁ s ≤
      (BellmanSpec.rational M.gamma).valueIter M (fun _ => 0) h₂ s := by
  refine valueIter_mono_horizon (BellmanSpec.rational_isMonotone M.gamma_nonneg) M ?_ hle s
  intro s'
  let a₀ : A := Classical.arbitrary A
  have hq0 : (0 : R) ≤ (BellmanSpec.rational M.gamma).qVal M (fun _ => 0) s' a₀ := by
    calc (0 : R) = (M.trans s' a₀).expect (fun _ => 0) := (ProbDist.expect_const _ 0).symm
      _ ≤ (M.trans s' a₀).expect (fun s'' => M.reward s' a₀ s'' + M.gamma * 0) :=
          ProbDist.expect_mono _ fun s'' => by simpa using hrew s' a₀ s''
  exact le_trans hq0 (le_finMax _ a₀)

lemma policyEvalStep_iter_mono {S A R : Type*} [Fintype S] [Fintype A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : MDP S A R) (π : Policy S A R) {V₁ V₂ : S → R} (hV : ∀ s, V₁ s ≤ V₂ s) :
    ∀ h s, (M.policyEvalStep π)^[h] V₁ s ≤ (M.policyEvalStep π)^[h] V₂ s
  | 0, s => hV s
  | h + 1, s => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact M.policyEval_mono π (policyEvalStep_iter_mono M π hV h) s

lemma policyHorizonVal_mono_of_nonneg {S A R : Type*} [Fintype S] [Fintype A]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (M : MDP S A R) (hrew : ∀ s a s', 0 ≤ M.reward s a s') (π : Policy S A R)
    {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (s : S) :
    M.policyHorizonVal π h₁ s ≤ M.policyHorizonVal π h₂ s := by
  have h0 : ∀ s', (0 : R) ≤ M.policyEvalStep π (fun _ => 0) s' := by
    intro s'
    calc (0 : R) = (π s').expect (fun _ => 0) := (ProbDist.expect_const _ 0).symm
      _ ≤ M.policyEvalStep π (fun _ => 0) s' :=
          ProbDist.expect_mono _ fun a => by
            calc (0 : R) = (M.trans s' a).expect (fun _ => 0) := (ProbDist.expect_const _ 0).symm
              _ ≤ (M.trans s' a).expect (fun s'' => M.reward s' a s'' + M.gamma * 0) :=
                  ProbDist.expect_mono _ fun s'' => by simpa using hrew s' a s''
  induction hle with
  | refl => exact le_rfl
  | @step k _ ih =>
      refine le_trans ih ?_
      change (M.policyEvalStep π)^[k] (fun _ => 0) s ≤
        (M.policyEvalStep π)^[k + 1] (fun _ => 0) s
      rw [Function.iterate_succ_apply]
      exact policyEvalStep_iter_mono M π h0 k s

/-- **Compute-Limited 2-State Deterministic MDP (`computeMDP`, `ℝ`-Free)** (`S = Bool`, `A = Bool`,
`γ = 1 / 2`, nonnegative rewards):
* At `false`: `false` (`quick`) gives immediate reward `2` staying at `false`; `true` (`invest`)
  gives immediate reward `0` transitioning to absorbing state `true`.
* At `true`: absorbing state delivering reward `20` per step under every action. -/
def computeMDP {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    MDP Bool Bool R where
  trans s a := if s then ProbDist.dirac true else ProbDist.dirac a
  reward s a _ := if s then 20 else if a then 0 else 2
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num

lemma computeMDP_reward_nonneg {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s a s' : Bool) :
    0 ≤ (computeMDP (R := R)).reward s a s' := by
  cases s <;> cases a <;> simp [computeMDP]

private lemma computeMDP_trans {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s a : Bool) :
    (computeMDP (R := R)).trans s a = if s then ProbDist.dirac true else ProbDist.dirac a := rfl

private lemma computeMDP_reward {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s a s' : Bool) :
    (computeMDP (R := R)).reward s a s' = if s then 20 else if a then 0 else 2 := rfl

private lemma computeMDP_gamma {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (computeMDP (R := R)).gamma = 1 / 2 := rfl

private lemma policyHorizonVal_succ {S A R : Type*} [Fintype S] [Fintype A]
    [Field R] [LinearOrder R] (M : MDP S A R) (π : Policy S A R) (n : ℕ) :
    M.policyHorizonVal π (n + 1) = M.policyEvalStep π (M.policyHorizonVal π n) :=
  Function.iterate_succ_apply' (M.policyEvalStep π) n (fun _ => 0)

private lemma computeMDP_valueIter_one {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    let M := computeMDP (R := R)
    let spec := BellmanSpec.rational (S := Bool) (A := Bool) M.gamma
    spec.valueIter M (fun _ => 0) 1 false = 2 ∧
    spec.valueIter M (fun _ => 0) 1 true = 20 := by
  intro M spec
  constructor
  · change finMax (spec.qVal M (fun _ => 0) false) = 2
    rw [finMax_bool]
    simp [spec, BellmanSpec.qVal, BellmanSpec.rational, M, computeMDP]
  · change finMax (spec.qVal M (fun _ => 0) true) = 20
    rw [finMax_bool]
    simp [spec, BellmanSpec.qVal, BellmanSpec.rational, M, computeMDP]

private lemma computeMDP_horizonPolicy_zero {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    let M := computeMDP (R := R)
    let spec := BellmanSpec.rational (S := Bool) (A := Bool) M.gamma
    spec.horizonPolicy M (fun _ => 0) 0 false = ProbDist.dirac false := by
  intro M spec
  change BellmanSpec.argmaxPolicy (spec.qVal M (fun _ => 0) false) = ProbDist.dirac false
  refine BellmanSpec.argmaxPolicy_unique _ false fun a ha => ?_
  cases a
  · exact absurd rfl ha
  · simp [spec, BellmanSpec.qVal, BellmanSpec.rational, M, computeMDP]

private lemma computeMDP_horizonPolicy_one {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    let M := computeMDP (R := R)
    let spec := BellmanSpec.rational (S := Bool) (A := Bool) M.gamma
    spec.horizonPolicy M (fun _ => 0) 1 false = ProbDist.dirac true := by
  intro M spec
  have htr : ∀ s a, M.trans s a = if s then ProbDist.dirac true else ProbDist.dirac a :=
    computeMDP_trans
  have hrw : ∀ s a s', M.reward s a s' = if s then 20 else if a then 0 else 2 :=
    computeMDP_reward
  have hγ : M.gamma = 1 / 2 := computeMDP_gamma
  have hq : ∀ V s a, spec.qVal M V s a =
      (M.trans s a).expect (fun s' => M.reward s a s' + M.gamma * V s') :=
    fun _ _ _ => rfl
  have ⟨hv_f, hv_t⟩ := computeMDP_valueIter_one (R := R)
  change BellmanSpec.argmaxPolicy (spec.qVal M (spec.valueIter M (fun _ => 0) 1) false) =
    ProbDist.dirac true
  refine BellmanSpec.argmaxPolicy_unique _ true fun a ha => ?_
  cases a
  · rw [hq, hq, htr, htr]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbDist.expect_dirac, hrw, hγ]
    rw [hv_f, hv_t]
    norm_num
  · exact absurd rfl ha

/-- **Extra Compute Strictly Helps Without Changing Utility (`ℝ`-Free)**:
On `computeMDP` (with the EXACT SAME reward function `r` and discount `γ = 1 / 2`) over ANY
linearly ordered field `R`:
1. Planning with compute budget `h = 0` (`π₀ := horizonPolicy M V₀ 0`) picks `quick` (`false`).
2. Increasing compute to budget `h = 1` (`π₁ := horizonPolicy M V₀ 1`) evaluates
   `Q₁(false, quick) = 3 < 10 = Q₁(false, invest)` and switches to `invest` (`true`).
3. At `h_eval = 2`, `π₀` earns true discounted value `3` while `π₁` earns `10` (`3 < 10`).
4. In fact, for EVERY evaluation horizon `k ≥ 2`, `π₀` is trapped at `≤ 4` while `π₁` earns
   `≥ 10`, so extra planning compute strictly improves true discounted value without changing the
   utility function `r` at all! -/
theorem extra_compute_strictly_helps_without_changing_utility {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    let M := computeMDP (R := R)
    let spec := BellmanSpec.rational (S := Bool) (A := Bool) M.gamma
    let V₀ : Bool → R := fun _ => 0
    let π₀ := spec.horizonPolicy M V₀ 0
    let π₁ := spec.horizonPolicy M V₀ 1
    π₀ false = ProbDist.dirac false ∧
    spec.qVal M (spec.valueIter M V₀ 1) false false = 3 ∧
    spec.qVal M (spec.valueIter M V₀ 1) false true = 10 ∧
    π₁ false = ProbDist.dirac true ∧
    spec.valueIter M V₀ 1 false = 2 ∧
    spec.valueIter M V₀ 2 false = 10 ∧
    M.policyHorizonVal π₀ 2 false = 3 ∧
    M.policyHorizonVal π₁ 2 false = 10 ∧
    ∀ k : ℕ, 2 ≤ k →
      M.policyHorizonVal π₀ k false ≤ 4 ∧
      10 ≤ M.policyHorizonVal π₁ k false ∧
      M.policyHorizonVal π₀ k false < M.policyHorizonVal π₁ k false := by
  intro M spec V₀ π₀ π₁
  have htr : ∀ s a, M.trans s a = if s then ProbDist.dirac true else ProbDist.dirac a :=
    computeMDP_trans
  have hrw : ∀ s a s', M.reward s a s' = if s then 20 else if a then 0 else 2 :=
    computeMDP_reward
  have hγ : M.gamma = 1 / 2 := computeMDP_gamma
  have hq : ∀ V s a, spec.qVal M V s a =
      (M.trans s a).expect (fun s' => M.reward s a s' + M.gamma * V s') :=
    fun _ _ _ => rfl
  have ⟨hv1_f, hv1_t⟩ := computeMDP_valueIter_one (R := R)
  have hπ0 : π₀ false = ProbDist.dirac false := computeMDP_horizonPolicy_zero (R := R)
  have hπ1 : π₁ false = ProbDist.dirac true := computeMDP_horizonPolicy_one (R := R)
  have hq1_f : spec.qVal M (spec.valueIter M V₀ 1) false false = 3 := by
    rw [hq, htr]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbDist.expect_dirac, hrw, hγ]
    change 2 + 1 / 2 * spec.valueIter M (fun _ => 0) 1 false = 3
    rw [hv1_f]
    norm_num
  have hq1_t : spec.qVal M (spec.valueIter M V₀ 1) false true = 10 := by
    rw [hq, htr]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbDist.expect_dirac, hrw, hγ]
    change 0 + 1 / 2 * spec.valueIter M (fun _ => 0) 1 true = 10
    rw [hv1_t]
    norm_num
  have hv2_f : spec.valueIter M V₀ 2 false = 10 := by
    change finMax (spec.qVal M (spec.valueIter M V₀ 1) false) = 10
    rw [finMax_bool, hq1_t, hq1_f]
    norm_num
  have hpol0_1 : M.policyHorizonVal π₀ 1 false = 2 := by
    change M.policyEvalStep π₀ (fun _ => 0) false = 2
    unfold MDP.policyEvalStep
    rw [hπ0]
    simp [htr, hrw]
  have hpol0_2 : M.policyHorizonVal π₀ 2 false = 3 := by
    rw [policyHorizonVal_succ]
    unfold MDP.policyEvalStep
    rw [hπ0, ProbDist.expect_dirac, htr]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbDist.expect_dirac, hrw, hγ]
    rw [hpol0_1]
    norm_num
  have hpol1_1_t : M.policyHorizonVal π₁ 1 true = 20 := by
    change M.policyEvalStep π₁ (fun _ => 0) true = 20
    unfold MDP.policyEvalStep
    simp [htr, hrw]
  have hpol1_2 : M.policyHorizonVal π₁ 2 false = 10 := by
    rw [policyHorizonVal_succ]
    unfold MDP.policyEvalStep
    rw [hπ1, ProbDist.expect_dirac, htr]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbDist.expect_dirac, hrw, hγ]
    rw [hpol1_1_t]
    norm_num
  have hpol0_le_four : ∀ k : ℕ, M.policyHorizonVal π₀ k false ≤ 4 := by
    intro k
    induction k with
    | zero =>
        change (0 : R) ≤ 4
        norm_num
    | succ n ih =>
        rw [policyHorizonVal_succ]
        unfold MDP.policyEvalStep
        rw [hπ0, ProbDist.expect_dirac, htr]
        simp only [Bool.false_eq_true, ↓reduceIte, ProbDist.expect_dirac, hrw, hγ]
        linarith
  refine ⟨hπ0, hq1_f, hq1_t, hπ1, hv1_f, hv2_f, hpol0_2, hpol1_2, ?_⟩
  intro k hk
  have hle4 : M.policyHorizonVal π₀ k false ≤ 4 := hpol0_le_four k
  have hge10 : 10 ≤ M.policyHorizonVal π₁ k false := by
    rw [← hpol1_2]
    exact policyHorizonVal_mono_of_nonneg M computeMDP_reward_nonneg π₁ hk false
  exact ⟨hle4, hge10, by linarith⟩

/-- **Exact Infinite-Horizon Value Separation on `computeMDP` (`R := ℝ`)**:
Under exact discounted infinite-horizon evaluation `MDP.policyVal` on `computeMDP`:
* Budget `h = 0` (`quick`) earns exact infinite-horizon value `4` (regret `16`).
* Budget `h = 1` (`invest`) earns exact infinite-horizon value `20 = M.optVal false` (zero regret),
  strictly improving `4 < 20` under the exact same utility function `r`! -/
theorem extra_compute_strictly_helps_infinite_horizon :
    let M := computeMDP (R := ℝ)
    let spec := BellmanSpec.rational (S := Bool) (A := Bool) M.gamma
    let V₀ : Bool → ℝ := fun _ => 0
    let π₀ := spec.horizonPolicy M V₀ 0
    let π₁ := spec.horizonPolicy M V₀ 1
    M.policyVal π₀ false = 4 ∧
    M.policyVal π₁ false = 20 ∧
    M.policyVal π₀ false < M.policyVal π₁ false ∧
    M.optVal false = 20 ∧
    M.policyRegret π₀ false = 16 ∧
    M.policyRegret π₁ false = 0 := by
  intro M spec V₀ π₀ π₁
  have hπ0 : π₀ false = ProbDist.dirac false := computeMDP_horizonPolicy_zero (R := ℝ)
  have hπ1 : π₁ false = ProbDist.dirac true := computeMDP_horizonPolicy_one (R := ℝ)
  have hval0 : M.policyVal π₀ = fun s => if s then 40 else 4 := by
    symm
    refine M.policyVal_unique π₀ ?_
    funext s
    cases s
    · unfold MDP.policyEval
      rw [hπ0]
      simp [M, computeMDP]
      norm_num
    · simp [MDP.policyEval, M, computeMDP]
      norm_num
  have hval1 : M.policyVal π₁ = fun s => if s then 40 else 20 := by
    symm
    refine M.policyVal_unique π₁ ?_
    funext s
    cases s
    · unfold MDP.policyEval
      rw [hπ1]
      simp [M, computeMDP]
      norm_num
    · simp [MDP.policyEval, M, computeMDP]
      norm_num
  have hopt : M.optVal = fun s => if s then 40 else 20 := by
    symm
    refine spec.fixedPointVal_unique (BellmanSpec.rational_isLipschitz M.gamma_nonneg)
      M.gamma_lt_one M ?_
    funext s
    cases s
    · change finMax (spec.qVal M (fun s => if s then 40 else 20) false) = 20
      rw [finMax_bool]
      simp [spec, BellmanSpec.qVal, BellmanSpec.rational, M, computeMDP]
      norm_num
    · change finMax (spec.qVal M (fun s => if s then 40 else 20) true) = 40
      rw [finMax_bool]
      simp [spec, BellmanSpec.qVal, BellmanSpec.rational, M, computeMDP]
      norm_num
  have hv0 : M.policyVal π₀ false = 4 := by simp [hval0]
  have hv1 : M.policyVal π₁ false = 20 := by simp [hval1]
  have hopt_f : M.optVal false = 20 := by simp [hopt]
  refine ⟨hv0, hv1, by linarith, hopt_f, ?_, ?_⟩
  · unfold MDP.policyRegret
    rw [hopt_f, hv0]
    norm_num
  · unfold MDP.policyRegret
    rw [hopt_f, hv1]
    norm_num

end ResourceRationality

end Rati.Irrationality
