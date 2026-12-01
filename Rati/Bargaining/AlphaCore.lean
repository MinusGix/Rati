/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ROSE

/-!
# Coalitional Maximin (`α`-Core) & Suffix-Coalition Failure of Recursive ROSE

This module formalizes coalitional security levels (`alphaMaximin`) and the **`α`-core**
(`InAlphaCore`) for `n`-player strategic games with transferable utility, completely `ℝ`-free over
any linearly ordered field `R`, and establishes a sharp 3-player, 4-outcome counterexample:

1. **§1 Coalitional `α`-Maximin & the `α`-Core**:
   * `alphaMaximin G S`: the maximum joint payoff coalition `S` can guarantee against all
     counter-profiles of the complementary coalition `N \ S`.
   * `InAlphaCore G pay`: Pareto efficiency (`∑_i pay i = maxSurplus`) plus coalitional rationality
     (`∀ S, alphaMaximin G S ≤ ∑_{i ∈ S} pay i`).
   * Structural checks: `alphaMaximin_empty`, `alphaMaximin_univ`, and `alphaMaximin_singleton`
     (`alphaMaximin G {i} = maximinVal G i`).

2. **§2 Sharp 3-Player, 4-Outcome Counterexample (`chainFrictionGame`)**:
   * Player `0` is completely passive (`PUnit` actions), while players `1` and `2` each have two
     actions (`true`/`false`), with `(true, true) ↦ (0, 10, 0)`, `(true, false) ↦ (0, -100, 10)`,
     and `(false, _) ↦ (4, 0, 0)`.
   * **`chainFrictionGame_alphaCore_nonempty`**: `![0, 5, 5]` lies in the `α`-core.
   * **`chainFrictionGame_suffix_violates_alphaMaximin`**: In the identity ordering `σ = 1`
     (`0 < 1 < 2`), the suffix coalition `{1, 2}` receives only `6 < 10 = alphaMaximin {1, 2}` —
     refuting per-ordering suffix-coalition maximin.
   * **`chainFrictionGame_roseVal_violates_alphaCore`**: `roseVal` gives passive player `0` at
     least `2 / 3 > 0`, leaving coalition `{1, 2}` with at most `28 / 3 < 10 = alphaMaximin {1, 2}`
     — proving ROSE can lie outside the `α`-core even when the `α`-core is nonempty.
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Coalitional `α`-Maximin & the `α`-Core -/

section AlphaCore

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Combine a coalition profile `xS` on `S` and a complementary profile `xC` on `N \ S` into a
full action profile on `Fin n`. -/
def combineProfile (G : NPlayerGame n R) (S : Finset (Fin n))
    (xS : ∀ i : {j : Fin n // j ∈ S}, G.A i.1)
    (xC : ∀ i : {j : Fin n // j ∉ S}, G.A i.1) : ∀ j : Fin n, G.A j :=
  fun j => if h : j ∈ S then xS ⟨j, h⟩ else xC ⟨j, h⟩

/-- Coalitional **`α`-maximin** value of coalition `S ⊆ Fin n`:
`v_α(S) = max_{x_S} min_{x_{-S}} ∑_{i ∈ S} U_i(x_S, x_{-S})`. -/
def alphaMaximin (G : NPlayerGame n R) (S : Finset (Fin n)) : R :=
  finMax (fun xS : ∀ i : {j : Fin n // j ∈ S}, G.A i.1 =>
    finMin (fun xC : ∀ i : {j : Fin n // j ∉ S}, G.A i.1 =>
      ∑ i ∈ S, G.U (combineProfile G S xS xC) i))

/-- A payoff allocation `pay : Fin n → R` lies in the **`α`-core** of `G` if it is Pareto
efficient and gives every coalition `S` at least its `α`-maximin security level. -/
def InAlphaCore (G : NPlayerGame n R) (pay : Fin n → R) : Prop :=
  (∑ i : Fin n, pay i = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i)) ∧
  (∀ S : Finset (Fin n), alphaMaximin G S ≤ ∑ i ∈ S, pay i)

omit [IsStrictOrderedRing R] in
theorem alphaMaximin_empty (G : NPlayerGame n R) : alphaMaximin G ∅ = 0 := by
  unfold alphaMaximin
  simp [finMin_const, finMax_const]

omit [IsStrictOrderedRing R] in
theorem alphaMaximin_univ (G : NPlayerGame n R) :
    alphaMaximin G Finset.univ = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) := by
  unfold alphaMaximin
  let toFull : (∀ i : {j : Fin n // j ∈ (Finset.univ : Finset (Fin n))}, G.A i.1) →
      (∀ j : Fin n, G.A j) :=
    fun xS j => xS ⟨j, Finset.mem_univ j⟩
  have hsurj : Function.Surjective toFull :=
    fun x => ⟨fun i => x i.1, funext fun _ => rfl⟩
  have hcomb : ∀ (xS : ∀ i : {j : Fin n // j ∈ (Finset.univ : Finset (Fin n))}, G.A i.1)
      (xC : ∀ i : {j : Fin n // j ∉ (Finset.univ : Finset (Fin n))}, G.A i.1),
      combineProfile G Finset.univ xS xC = toFull xS := by
    intro xS xC
    funext j
    simp [combineProfile, toFull]
  simp_rw [hcomb, finMin_const]
  exact finMax_comp_surj (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) hsurj

omit [IsStrictOrderedRing R] in
theorem alphaMaximin_singleton (G : NPlayerGame n R) (i : Fin n) :
    alphaMaximin G {i} = maximinVal G i := by
  unfold alphaMaximin maximinVal
  let toAct : (∀ k : {j : Fin n // j ∈ ({i} : Finset (Fin n))}, G.A k.1) → G.A i :=
    fun xS => xS ⟨i, Finset.mem_singleton_self i⟩
  have hsurj_S : Function.Surjective toAct := by
    intro v
    refine ⟨fun k => cast (congrArg G.A (Finset.mem_singleton.mp k.2).symm) v, ?_⟩
    simp [toAct]
  have hinner : ∀ xS : ∀ k : {j : Fin n // j ∈ ({i} : Finset (Fin n))}, G.A k.1,
      finMin (fun xC : ∀ k : {j : Fin n // j ∉ ({i} : Finset (Fin n))}, G.A k.1 =>
        ∑ k ∈ ({i} : Finset (Fin n)), G.U (combineProfile G {i} xS xC) k) =
      finMin (fun x : ∀ j, G.A j => G.U (Function.update x i (toAct xS)) i) := by
    intro xS
    let projC : (∀ j, G.A j) → (∀ k : {j : Fin n // j ∉ ({i} : Finset (Fin n))}, G.A k.1) :=
      fun x k => x k.1
    have hsurj_C : Function.Surjective projC := by
      intro xC
      refine ⟨fun j => if h : j ∉ ({i} : Finset (Fin n)) then xC ⟨j, h⟩ else Classical.arbitrary _,
        ?_⟩
      funext k
      dsimp [projC]
      split_ifs with h
      · exact absurd h k.2
      · rfl
    rw [← finMin_comp_surj
      (fun xC : ∀ k : {j : Fin n // j ∉ ({i} : Finset (Fin n))}, G.A k.1 =>
        ∑ k ∈ ({i} : Finset (Fin n)), G.U (combineProfile G {i} xS xC) k) hsurj_C]
    congr 1; funext x
    rw [Finset.sum_singleton]
    congr 1; funext j
    by_cases hj : j = i
    · subst hj
      simp [combineProfile, toAct]
    · have hnot : j ∉ ({i} : Finset (Fin n)) := by simpa using hj
      simp [combineProfile, projC, hnot, Function.update_of_ne hj]
  simp_rw [hinner]
  exact finMax_comp_surj
    (fun v : G.A i => finMin (fun x : ∀ j, G.A j => G.U (Function.update x i v) i)) hsurj_S

end AlphaCore

/-! ### §2 Sharp 3-Player, 4-Outcome Counterexample (`chainFrictionGame`) -/

section ChainFrictionCounterexample

/-- Action types for `chainFrictionGame`: player `0` is passive (`PUnit`), while players `1` and
`2` each have two actions (`Bool`). -/
def chainFrictionAct : Fin 3 → Type
  | ⟨0, _⟩ => PUnit
  | ⟨1, _⟩ => Bool
  | ⟨2, _⟩ => Bool

instance (i : Fin 3) : Fintype (chainFrictionAct i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype PUnit)
  | ⟨1, _⟩ => inferInstanceAs (Fintype Bool)
  | ⟨2, _⟩ => inferInstanceAs (Fintype Bool)

instance (i : Fin 3) : Nonempty (chainFrictionAct i) :=
  match i with
  | ⟨0, _⟩ => ⟨PUnit.unit⟩
  | ⟨1, _⟩ => ⟨true⟩
  | ⟨2, _⟩ => ⟨true⟩

/-- Payoff matrix of `chainFrictionGame`:
* `(true,  true)  ↦ (0, 10, 0)`   (sum `10`)
* `(true,  false) ↦ (0, -100, 10)` (sum `-90`)
* `(false, true)  ↦ (4, 0, 0)`    (sum `4`)
* `(false, false) ↦ (4, 0, 0)`    (sum `4`) -/
def chainFrictionPayoff (b₁ b₂ : Bool) : Fin 3 → ℚ :=
  match b₁, b₂ with
  | true, true   => ![0, 10, 0]
  | true, false  => ![0, -100, 10]
  | false, true  => ![4, 0, 0]
  | false, false => ![4, 0, 0]

def chainFrictionU (x : ∀ i, chainFrictionAct i) : Fin 3 → ℚ :=
  chainFrictionPayoff (x 1) (x 2)

/-- The 3-player, 4-outcome **Chain-Friction Game**: passive player `0` siphons utility solely from
the sequential principal-agent friction between players `1` and `2`. -/
def chainFrictionGame : NPlayerGame.{0, 0} 3 ℚ where
  A := chainFrictionAct
  U := chainFrictionU

private def mkCF (b₁ b₂ : Bool) : ∀ i, chainFrictionGame.A i
  | ⟨0, _⟩ => PUnit.unit
  | ⟨1, _⟩ => b₁
  | ⟨2, _⟩ => b₂

private theorem chainFrictionPayoff_sum_le (b₁ b₂ : Bool) :
    ∑ i : Fin 3, chainFrictionPayoff b₁ b₂ i ≤ 10 := by
  rw [Fin.sum_univ_three]
  cases b₁ <;> cases b₂ <;> norm_num [chainFrictionPayoff]

private theorem chainFrictionGame_sum_le (x : ∀ i, chainFrictionGame.A i) :
    ∑ i : Fin 3, chainFrictionGame.U x i ≤ 10 :=
  chainFrictionPayoff_sum_le (x 1) (x 2)

/-- Maximum grand-coalition surplus of `chainFrictionGame` is `10`. -/
theorem chainFrictionGame_maxSurplus :
    finMax (fun x : ∀ i, chainFrictionGame.A i => ∑ i : Fin 3, chainFrictionGame.U x i) = 10 := by
  apply le_antisymm
  · exact finMax_le_iff.mpr chainFrictionGame_sum_le
  · have hle := le_finMax
      (fun x : ∀ i, chainFrictionGame.A i => ∑ i : Fin 3, chainFrictionGame.U x i)
      (mkCF true true)
    have hval : ∑ i : Fin 3, chainFrictionGame.U (mkCF true true) i = 10 := by
      rw [Fin.sum_univ_three]
      change chainFrictionPayoff true true 0 + chainFrictionPayoff true true 1 +
        chainFrictionPayoff true true 2 = 10
      norm_num [chainFrictionPayoff]
    linarith

/-- Coalition `{1, 2}` has `α`-maximin value `10` (by jointly playing `(true, true)`). -/
theorem chainFrictionGame_alphaMaximin_12 :
    alphaMaximin chainFrictionGame ({1, 2} : Finset (Fin 3)) = 10 := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun xS => ?_
    let xC : ∀ k : {j : Fin 3 // j ∉ ({1, 2} : Finset (Fin 3))}, chainFrictionGame.A k.1 :=
      fun k => mkCF true true k.1
    refine le_trans (finMin_le _ xC) ?_
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    let x := combineProfile chainFrictionGame {1, 2} xS xC
    change chainFrictionPayoff (x 1) (x 2) 1 + chainFrictionPayoff (x 1) (x 2) 2 ≤ 10
    cases (x 1 : Bool) <;> cases (x 2 : Bool) <;> norm_num [chainFrictionPayoff]
  · let xS : ∀ k : {j : Fin 3 // j ∈ ({1, 2} : Finset (Fin 3))}, chainFrictionGame.A k.1 :=
      fun k => mkCF true true k.1
    refine le_trans ?_ (le_finMax _ xS)
    refine le_finMin_iff.mpr fun xC => ?_
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    have h1 : (combineProfile chainFrictionGame {1, 2} xS xC 1 : Bool) = true := by
      simp [combineProfile, xS, mkCF]; rfl
    have h2 : (combineProfile chainFrictionGame {1, 2} xS xC 2 : Bool) = true := by
      simp [combineProfile, xS, mkCF]; rfl
    change (10 : ℚ) ≤
      chainFrictionPayoff (combineProfile chainFrictionGame {1, 2} xS xC 1)
        (combineProfile chainFrictionGame {1, 2} xS xC 2) 1 +
      chainFrictionPayoff (combineProfile chainFrictionGame {1, 2} xS xC 1)
        (combineProfile chainFrictionGame {1, 2} xS xC 2) 2
    rw [h1, h2]
    norm_num [chainFrictionPayoff]

/-- **Nonempty `α`-Core (`chainFrictionGame_alphaCore_nonempty`)**:
The allocation `![0, 5, 5]` lies in the `α`-core of `chainFrictionGame`. -/
theorem chainFrictionGame_alphaCore_nonempty :
    InAlphaCore chainFrictionGame ![0, 5, 5] := by
  constructor
  · rw [chainFrictionGame_maxSurplus, Fin.sum_univ_three]
    norm_num
  · intro S
    refine finMax_le_iff.mpr fun xS => ?_
    by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · -- Both `1 ∈ S` and `2 ∈ S`: `S` is `{1, 2}` or `{0, 1, 2}`, total allocation is `10`.
      let xC : ∀ k : {j : Fin 3 // j ∉ S}, chainFrictionGame.A k.1 :=
        fun k => mkCF true true k.1
      refine le_trans (finMin_le _ xC) ?_
      let x := combineProfile chainFrictionGame S xS xC
      change ∑ i ∈ S, chainFrictionPayoff (x 1) (x 2) i ≤ ∑ i ∈ S, (![0, 5, 5] : Fin 3 → ℚ) i
      by_cases h0 : (0 : Fin 3) ∈ S
      · have hS : S = Finset.univ := by ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [hS]
        have hle := chainFrictionPayoff_sum_le (x 1) (x 2)
        have hrhs : ∑ i : Fin 3, (![0, 5, 5] : Fin 3 → ℚ) i = 10 := by
          rw [Fin.sum_univ_three]; norm_num
        linarith
      · have hS : S = {1, 2} := by ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [hS, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
          Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        cases (x 1 : Bool) <;> cases (x 2 : Bool) <;> norm_num [chainFrictionPayoff]
    · -- `1 ∈ S`, `2 ∉ S`: total allocation is `5`. Counter with `2 ↦ false` if `xS 1 = true`.
      let b₁ : Bool := xS ⟨1, h1⟩
      let b₂ : Bool := !b₁
      let xC : ∀ k : {j : Fin 3 // j ∉ S}, chainFrictionGame.A k.1 :=
        fun k => mkCF true b₂ k.1
      refine le_trans (finMin_le _ xC) ?_
      let x := combineProfile chainFrictionGame S xS xC
      have hx1 : (x 1 : Bool) = b₁ := by simp [x, combineProfile, h1, b₁]
      have hx2 : (x 2 : Bool) = b₂ := by simp [x, combineProfile, h2, xC, mkCF]; rfl
      change ∑ i ∈ S, chainFrictionPayoff (x 1) (x 2) i ≤ ∑ i ∈ S, (![0, 5, 5] : Fin 3 → ℚ) i
      rw [hx1, hx2]
      by_cases h0 : (0 : Fin 3) ∈ S
      · have hS : S = {0, 1} := by ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [hS, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
        dsimp only [b₂]
        cases b₁ <;> norm_num [chainFrictionPayoff]
      · have hS : S = {1} := by ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [hS, Finset.sum_singleton, Finset.sum_singleton]
        dsimp only [b₂]
        cases b₁ <;> norm_num [chainFrictionPayoff]
    · -- `1 ∉ S`, `2 ∈ S`: total allocation is `5`. Counter with `1 ↦ false`.
      let xC : ∀ k : {j : Fin 3 // j ∉ S}, chainFrictionGame.A k.1 :=
        fun k => mkCF false true k.1
      refine le_trans (finMin_le _ xC) ?_
      let x := combineProfile chainFrictionGame S xS xC
      have hx1 : (x 1 : Bool) = false := by simp [x, combineProfile, h1, xC, mkCF]; rfl
      change ∑ i ∈ S, chainFrictionPayoff (x 1) (x 2) i ≤ ∑ i ∈ S, (![0, 5, 5] : Fin 3 → ℚ) i
      rw [hx1]
      by_cases h0 : (0 : Fin 3) ∈ S
      · have hS : S = {0, 2} := by ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [hS, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
          Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
        cases (x 2 : Bool) <;> norm_num [chainFrictionPayoff]
      · have hS : S = {2} := by ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [hS, Finset.sum_singleton, Finset.sum_singleton]
        cases (x 2 : Bool) <;> norm_num [chainFrictionPayoff]
    · -- `1 ∉ S`, `2 ∉ S`: `S = ∅` or `{0}`. Counter with `(true, true)`.
      let xC : ∀ k : {j : Fin 3 // j ∉ S}, chainFrictionGame.A k.1 :=
        fun k => mkCF true true k.1
      refine le_trans (finMin_le _ xC) ?_
      let x := combineProfile chainFrictionGame S xS xC
      have hx1 : (x 1 : Bool) = true := by simp [x, combineProfile, h1, xC, mkCF]; rfl
      have hx2 : (x 2 : Bool) = true := by simp [x, combineProfile, h2, xC, mkCF]; rfl
      change ∑ i ∈ S, chainFrictionPayoff (x 1) (x 2) i ≤ ∑ i ∈ S, (![0, 5, 5] : Fin 3 → ℚ) i
      rw [hx1, hx2]
      by_cases h0 : (0 : Fin 3) ∈ S
      · have hS : S = {0} := by ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [hS, Finset.sum_singleton, Finset.sum_singleton]
        norm_num [chainFrictionPayoff]
      · have hS : S = ∅ := by ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [hS]; simp

private theorem finMax_bool_eq {R : Type*} [LinearOrder R] (f : Bool → R) :
    finMax f = max (f true) (f false) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun b => by cases b <;> simp
  · exact max_le (le_finMax f true) (le_finMax f false)

/-- In the identity ordering `σ = 1` (`0 < 1 < 2`), passive player `0` extracts `4` from the
internal chain friction between players `1` and `2`. -/
theorem chainFrictionGame_initVal_id_zero :
    initVal chainFrictionGame 1 0 = 4 := by
  have hctx0 : ∀ (a : ℕ) (x : ∀ i, chainFrictionGame.A i),
      contextValAux chainFrictionGame 1 a 0 (by omega) x =
        max (∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
              chainFrictionGame.U (Function.update x 2 (true : chainFrictionGame.A 2)) k)
            (∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
              chainFrictionGame.U (Function.update x 2 (false : chainFrictionGame.A 2)) k) := by
    intro a x
    unfold contextValAux
    change finMax (fun v : Bool =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
        chainFrictionGame.U (Function.update x 2 (v : chainFrictionGame.A 2)) k) = _
    exact finMax_bool_eq _
  have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = {0, 1, 2} := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
  have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
  have hU_upd : ∀ (b₁ b₂ : Bool) (x : ∀ i, chainFrictionGame.A i) (j : Fin 3),
      chainFrictionGame.U
        (Function.update (Function.update x 1 (b₁ : chainFrictionGame.A 1)) 2
          (b₂ : chainFrictionGame.A 2)) j =
        chainFrictionPayoff b₁ b₂ j := by
    intro b₁ b₂ x j
    change chainFrictionPayoff
      (Function.update (Function.update x 1 (b₁ : chainFrictionGame.A 1)) 2
        (b₂ : chainFrictionGame.A 2) 1)
      (Function.update (Function.update x 1 (b₁ : chainFrictionGame.A 1)) 2
        (b₂ : chainFrictionGame.A 2) 2) j = _
    have h1 : (Function.update (Function.update x 1 (b₁ : chainFrictionGame.A 1)) 2
        (b₂ : chainFrictionGame.A 2) 1 : Bool) = b₁ := by
      simp [Function.update]; rfl
    have h2 : (Function.update (Function.update x 1 (b₁ : chainFrictionGame.A 1)) 2
        (b₂ : chainFrictionGame.A 2) 2 : Bool) = b₂ := by
      simp [Function.update]; rfl
    rw [h1, h2]
  have hctx1_0 : ∀ x : ∀ i, chainFrictionGame.A i,
      contextValAux chainFrictionGame 1 0 1 (by omega) x = 4 := by
    intro x
    unfold contextValAux
    change finMax (fun v : Bool =>
      contextValAux chainFrictionGame 1 0 0 (by omega)
        (Function.update x 1 (v : chainFrictionGame.A 1)) -
      contextValAux chainFrictionGame 1 2 0 (by omega)
        (Function.update x 1 (v : chainFrictionGame.A 1))) = 4
    rw [finMax_bool_eq]
    simp_rw [hctx0, hf0, hf2]
    have hsum3 : ∀ (b₁ b₂ : Bool),
        ∑ k ∈ ({0, 1, 2} : Finset (Fin 3)),
          chainFrictionGame.U
            (Function.update (Function.update x 1 (b₁ : chainFrictionGame.A 1)) 2
              (b₂ : chainFrictionGame.A 2)) k =
        chainFrictionPayoff b₁ b₂ 0 + chainFrictionPayoff b₁ b₂ 1 +
          chainFrictionPayoff b₁ b₂ 2 := by
      intro b₁ b₂
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp_rw [hU_upd]
      ring
    have hsum1 : ∀ (b₁ b₂ : Bool),
        ∑ k ∈ ({2} : Finset (Fin 3)),
          chainFrictionGame.U
            (Function.update (Function.update x 1 (b₁ : chainFrictionGame.A 1)) 2
              (b₂ : chainFrictionGame.A 2)) k =
        chainFrictionPayoff b₁ b₂ 2 := by
      intro b₁ b₂
      rw [Finset.sum_singleton, hU_upd]
    rw [hsum3 true true, hsum3 true false, hsum3 false true, hsum3 false false,
      hsum1 true true, hsum1 true false, hsum1 false true, hsum1 false false]
    norm_num [chainFrictionPayoff]
  have hctx1_1 : ∀ x : ∀ i, chainFrictionGame.A i,
      contextValAux chainFrictionGame 1 1 1 (by omega) x = 0 := by
    intro x
    unfold contextValAux
    change finMax (fun v : Bool =>
      contextValAux chainFrictionGame 1 1 0 (by omega)
        (Function.update x 1 (v : chainFrictionGame.A 1)) -
      contextValAux chainFrictionGame 1 2 0 (by omega)
        (Function.update x 1 (v : chainFrictionGame.A 1))) = 0
    rw [finMax_bool_eq]
    simp_rw [hctx0, hf1, hf2]
    have hsum2 : ∀ (b₁ b₂ : Bool),
        ∑ k ∈ ({1, 2} : Finset (Fin 3)),
          chainFrictionGame.U
            (Function.update (Function.update x 1 (b₁ : chainFrictionGame.A 1)) 2
              (b₂ : chainFrictionGame.A 2)) k =
        chainFrictionPayoff b₁ b₂ 1 + chainFrictionPayoff b₁ b₂ 2 := by
      intro b₁ b₂
      rw [Finset.sum_pair (by decide)]
      simp_rw [hU_upd]
    have hsum1 : ∀ (b₁ b₂ : Bool),
        ∑ k ∈ ({2} : Finset (Fin 3)),
          chainFrictionGame.U
            (Function.update (Function.update x 1 (b₁ : chainFrictionGame.A 1)) 2
              (b₂ : chainFrictionGame.A 2)) k =
        chainFrictionPayoff b₁ b₂ 2 := by
      intro b₁ b₂
      rw [Finset.sum_singleton, hU_upd]
    rw [hsum2 true true, hsum2 true false, hsum2 false true, hsum2 false false,
      hsum1 true true, hsum1 true false, hsum1 false true, hsum1 false false]
    norm_num [chainFrictionPayoff]
  have hctx2_0 : ∀ x : ∀ i, chainFrictionGame.A i,
      contextValAux chainFrictionGame 1 0 2 (by omega) x = 4 := by
    intro x
    unfold contextValAux
    change finMax (fun v : PUnit =>
      contextValAux chainFrictionGame 1 0 1 (by omega)
        (Function.update x 0 (v : chainFrictionGame.A 0)) -
      contextValAux chainFrictionGame 1 1 1 (by omega)
        (Function.update x 0 (v : chainFrictionGame.A 0))) = 4
    simp_rw [hctx1_0, hctx1_1]
    norm_num [finMax_const]
  unfold initVal prefixMax contextVal
  simp only [show (0 : Fin 3).val = 0 from rfl, Nat.zero_add,
    show 0 < 1 ∧ 1 ≤ 3 by omega, and_self, ↓reduceDIte,
    show ¬ (0 < 0 ∧ 0 ≤ 3) by omega, sub_zero]
  simp_rw [hctx2_0]
  exact finMax_const 4

/-- **Refutation of Per-Ordering Suffix-Coalition Maximin**:
In ordering `σ = 1` (`0 < 1 < 2`), suffix `{1, 2}` gets only `6 < 10 = v_α({1, 2})`. -/
theorem chainFrictionGame_suffix_violates_alphaMaximin :
    initVal chainFrictionGame 1 1 + initVal chainFrictionGame 1 2 = 6 ∧
    initVal chainFrictionGame 1 1 + initVal chainFrictionGame 1 2 <
      alphaMaximin chainFrictionGame {1, 2} := by
  have hpar := initVal_pareto chainFrictionGame 1 (by omega)
  rw [Fin.sum_univ_three, chainFrictionGame_maxSurplus, chainFrictionGame_initVal_id_zero] at hpar
  rw [chainFrictionGame_alphaMaximin_12]
  exact ⟨by linarith, by linarith⟩

/-- Every ordering assigns passive player `0` nonnegative payoff (since `U_0 ≥ 0` everywhere). -/
theorem chainFrictionGame_initVal_zero_nonneg (σ : Equiv.Perm (Fin 3)) :
    0 ≤ initVal chainFrictionGame σ (σ.symm 0) := by
  have hge := initVal_ge_maximin chainFrictionGame σ (σ.symm 0)
  rw [Equiv.apply_symm_apply] at hge
  have hmax : (0 : ℚ) ≤ maximinVal chainFrictionGame 0 := by
    unfold maximinVal
    refine le_trans ?_ (le_finMax _ (PUnit.unit : chainFrictionGame.A 0))
    refine le_finMin_iff.mpr fun x => ?_
    let y := Function.update x 0 (PUnit.unit : chainFrictionGame.A 0)
    change (0 : ℚ) ≤ chainFrictionPayoff (y 1) (y 2) 0
    cases (y 1 : Bool) <;> cases (y 2 : Bool) <;> norm_num [chainFrictionPayoff]
  exact le_trans hmax hge

/-- **ROSE Violates the `α`-Core Even When the `α`-Core Is Nonempty**:
In `chainFrictionGame`, `InAlphaCore chainFrictionGame ![0, 5, 5]` holds, yet passive player `0`
receives `roseVal ≥ 2 / 3 > 0`, leaving coalition `{1, 2}` strictly below its `α`-maximin (`10`). -/
theorem chainFrictionGame_roseVal_violates_alphaCore :
    (2 : ℚ) / 3 ≤ roseVal chainFrictionGame 0 ∧
    roseVal chainFrictionGame 1 + roseVal chainFrictionGame 2 <
      alphaMaximin chainFrictionGame {1, 2} ∧
    ¬ InAlphaCore chainFrictionGame (roseVal chainFrictionGame) := by
  have hsum_ge : (4 : ℚ) ≤ ∑ σ : Equiv.Perm (Fin 3), initVal chainFrictionGame σ (σ.symm 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))]
    have hrest : (0 : ℚ) ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 3)),
        initVal chainFrictionGame σ (σ.symm 0) :=
      Finset.sum_nonneg fun σ _ => chainFrictionGame_initVal_zero_nonneg σ
    have h1 : initVal chainFrictionGame 1 ((1 : Equiv.Perm (Fin 3)).symm 0) = 4 :=
      chainFrictionGame_initVal_id_zero
    linarith
  have hr0 : (2 : ℚ) / 3 ≤ roseVal chainFrictionGame 0 := by
    unfold roseVal
    have hfact : ((Nat.factorial 3 : ℕ) : ℚ) = 6 := by norm_num [Nat.factorial]
    rw [hfact]
    linarith
  have hpar := roseVal_pareto chainFrictionGame (by omega)
  rw [Fin.sum_univ_three, chainFrictionGame_maxSurplus] at hpar
  have h12 : roseVal chainFrictionGame 1 + roseVal chainFrictionGame 2 <
      alphaMaximin chainFrictionGame {1, 2} := by
    rw [chainFrictionGame_alphaMaximin_12]
    linarith
  refine ⟨hr0, h12, fun hcore => ?_⟩
  have hle := hcore.2 {1, 2}
  rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hle
  linarith

/-- **Summary Theorem (`roseVal_not_in_alphaCore_even_when_nonempty`)**:
There exists a finite 3-player game over `ℚ` whose `α`-core is nonempty, yet both per-ordering
suffix-coalition maximin and `α`-core membership of `roseVal` fail. -/
theorem roseVal_not_in_alphaCore_even_when_nonempty :
    ∃ (G : NPlayerGame.{0, 0} 3 ℚ),
      (∃ pay, InAlphaCore G pay) ∧
      (∃ (σ : Equiv.Perm (Fin 3)),
        initVal G σ 1 + initVal G σ 2 < alphaMaximin G {σ 1, σ 2}) ∧
      ¬ InAlphaCore G (roseVal G) := by
  refine ⟨chainFrictionGame, ⟨![0, 5, 5], chainFrictionGame_alphaCore_nonempty⟩, ?_,
    chainFrictionGame_roseVal_violates_alphaCore.2.2⟩
  refine ⟨1, ?_⟩
  simpa using chainFrictionGame_suffix_violates_alphaMaximin.2

end ChainFrictionCounterexample

end Rati.Bargaining
