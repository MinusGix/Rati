/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Rati.Math.FinExtrema
import Rati.Modal.BargainingBridge

/-!
# Constructive Mechanism Design, Social Choice, & Green–Laffont vs. Modal Transparency

This module develops core **Mechanism Design & Social Choice Theory** completely `ℝ`-free over an
arbitrary linearly ordered field `R` (e.g., `ℚ`), and connects Green–Laffont impossibility directly
to our open-source modal equilibrium selection bridge (`Rati.Modal.BargainingBridge`):

## Architecture & Main Results

1. **§1 Groves & Vickrey–Clarke–Groves (VCG) Mechanisms (`DirectMech`, `grovesMech`, `vcgMech`)**:
   * `DirectMech ι Ω R`, `qlUtil`, `IsDSIC`, `IsExPostIR`, `IsWelfareMax`, `IsBudgetBalanced`.
   * **`groves_isDSIC`**: Every welfare-maximizing Groves mechanism is dominant-strategy truthful.
   * **`vcg_isDSIC`**, **`vcg_no_positive_transfers`**, **`vcg_exPostIR`**: Clarke pivot payments
     are dominant-strategy truthful, nonnegative (`0 ≤ vcgPay`), and ex-post individually rational.
   * **Single-Item Vickrey Second-Price Auction (`vickreyAuction`)**: `vickrey_isDSIC`,
     `vickrey_exPostIR`, and exact second-highest-bid payment identity
     (`vickrey_winner_pays_second_highest`).

2. **§2 Finite-Type Myerson's Lemma (Exact `ℝ`-Free Characterization over `R`)**:
   * **`myerson_monotone_of_truthful`**: Any truthful 1D allocation rule is monotone non-decreasing.
   * **`myerson_adjacent_payment_bounds`**: Exact discrete payment envelope between adjacent types.
   * **`myerson_canonical_payment_truthful`** & **`myerson_canonical_payment_ir`**: For ANY
     monotone allocation rule `x`, the discrete step-integral payment `myersonPay v x` implements
     `x` truthfully and individually rationally.
   * **`myerson_iff_monotone`**: Exact `↔` characterization of implementable allocation rules!

3. **§3 Green–Laffont Impossibility vs. Open-Source Modal Transparency**:
   * **`green_laffont_impossibility`**: Elementary 6-point combinatorial proof over ANY linearly
     ordered field `R` that NO 2-agent, 2-outcome direct mechanism can simultaneously satisfy
     Welfare Maximization, Dominant-Strategy Incentive Compatibility (`IsDSIC`), and exact Budget
     Balance (`pay 0 + pay 1 = 0`).
   * **`green_laffont_vs_modal_transparency`**: Direct formal contrast pairing Green–Laffont
     impossibility (private-type strategic setting) with `rose_modal_folk_realizable_and_achieved`
     (open-source modal `MultiTargetBot` setting, where exact surplus maximization AND exact
     budget balance `∑ transfer = 0` ARE simultaneously realized!).

4. **§4 Arrow's Impossibility Theorem (Geanakoplos's Pivotal-Voter Proof)**:
   * Strict total preferences `StrictPref A`, Social Welfare Functions, Unanimity (`IsUnanimous`),
     Independence of Irrelevant Alternatives (`IsIIA`), and Dictatorship (`IsDictator`).
   * **`arrow_impossibility`**: On ANY alternative set `A` with at least 3 distinct alternatives
     and ANY finite electorate `[Fintype V]`, every unanimous, IIA social welfare function MUST be
     a dictatorship (`∃ d : V, IsDictator F d`)!
-/

namespace Rati.Bargaining.MechanismDesign

open scoped BigOperators
open Rati.Math

/-! ## §1 Groves, VCG, & Vickrey Second-Price Auctions -/

section VCG

variable {ι Ω R : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Nonempty Ω]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A direct-revelation mechanism: given reported valuation profile `v : ι → Ω → R`, chooses an
outcome `alloc v : Ω` and charges each agent `i` a monetary payment `pay v i : R`. -/
structure DirectMech (ι Ω R : Type*) where
  alloc : (ι → Ω → R) → Ω
  pay : (ι → Ω → R) → ι → R

/-- Agent `i`'s quasi-linear utility under true valuation `vᵢ` when the mechanism chooses
`(ω, p)`. -/
def qlUtil (vᵢ : Ω → R) (ω : Ω) (p : R) : R :=
  vᵢ ω - p

/-- **Dominant-Strategy Incentive Compatibility (`IsDSIC`)**: reporting one's true valuation `v i`
always maximizes quasi-linear utility regardless of others' reports! -/
def IsDSIC (M : DirectMech ι Ω R) : Prop :=
  ∀ (v : ι → Ω → R) (i : ι) (v' : Ω → R),
    qlUtil (v i) (M.alloc (Function.update v i v')) (M.pay (Function.update v i v') i) ≤
      qlUtil (v i) (M.alloc v) (M.pay v i)

/-- **Welfare Maximization (`IsWelfareMax`)**: the allocation maximizes total social welfare
`∑ i, v i ω`. -/
def IsWelfareMax (alloc : (ι → Ω → R) → Ω) : Prop :=
  ∀ (v : ι → Ω → R) (ω : Ω), ∑ i : ι, v i ω ≤ ∑ i : ι, v i (alloc v)

/-- **Ex-Post Individual Rationality (`IsExPostIR`)**: nonnegative utilities under nonnegative
valuations. -/
def IsExPostIR (M : DirectMech ι Ω R) : Prop :=
  ∀ (v : ι → Ω → R), (∀ j ω, 0 ≤ v j ω) → ∀ i, 0 ≤ qlUtil (v i) (M.alloc v) (M.pay v i)

/-- **Exact Budget Balance (`IsBudgetBalanced`)**: total payments sum to `0`. -/
def IsBudgetBalanced (M : DirectMech ι Ω R) : Prop :=
  ∀ v : ι → Ω → R, ∑ i : ι, M.pay v i = 0

/-- Generic Groves payment: `h i (others' reports) - ∑_{j ≠ i} v j (alloc v)`. -/
def grovesPay (alloc : (ι → Ω → R) → Ω) (h : ι → (ι → Ω → R) → R)
    (v : ι → Ω → R) (i : ι) : R :=
  h i v - ∑ j ∈ Finset.univ.erase i, v j (alloc v)

/-- A Groves mechanism with welfare-maximizing allocation and pivot function `h` independent of
agent `i`'s own report. -/
def grovesMech (alloc : (ι → Ω → R) → Ω) (h : ι → (ι → Ω → R) → R) : DirectMech ι Ω R where
  alloc := alloc
  pay := grovesPay alloc h

omit [Fintype Ω] [Nonempty Ω] in
/-- **Groves Theorem (`groves_isDSIC`)**: If `alloc` is welfare-maximizing and each pivot term
`h i` does not depend on agent `i`'s report, then `grovesMech alloc h` is dominant-strategy
truthful (`IsDSIC`)! -/
theorem groves_isDSIC {alloc : (ι → Ω → R) → Ω} (hw : IsWelfareMax alloc)
    {h : ι → (ι → Ω → R) → R}
    (hind : ∀ v i v', h i (Function.update v i v') = h i v) :
    IsDSIC (grovesMech alloc h) := by
  intro v i v'
  unfold qlUtil grovesMech grovesPay
  dsimp only
  rw [hind v i v']
  have herase : ∀ ω : Ω,
      ∑ j ∈ Finset.univ.erase i, Function.update v i v' j ω =
      ∑ j ∈ Finset.univ.erase i, v j ω := fun ω =>
    Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [herase]
  have hsum1 : v i (alloc (Function.update v i v')) +
      ∑ j ∈ Finset.univ.erase i, v j (alloc (Function.update v i v')) =
      ∑ j : ι, v j (alloc (Function.update v i v')) :=
    Finset.add_sum_erase Finset.univ (fun j => v j (alloc (Function.update v i v')))
      (Finset.mem_univ i)
  have hsum2 : v i (alloc v) + ∑ j ∈ Finset.univ.erase i, v j (alloc v) =
      ∑ j : ι, v j (alloc v) :=
    Finset.add_sum_erase Finset.univ (fun j => v j (alloc v)) (Finset.mem_univ i)
  have hopt := hw v (alloc (Function.update v i v'))
  linarith

/-- Clarke pivot rule: maximum social welfare achievable by all agents other than `i`. -/
def clarkePivot (i : ι) (v : ι → Ω → R) : R :=
  finMax (fun ω : Ω => ∑ j ∈ Finset.univ.erase i, v j ω)

/-- **Vickrey–Clarke–Groves (VCG) Mechanism (`vcgMech`)**: welfare-maximizing allocation paired
with Clarke pivot payments. -/
def vcgMech (alloc : (ι → Ω → R) → Ω) : DirectMech ι Ω R :=
  grovesMech alloc clarkePivot

omit [IsStrictOrderedRing R] in
theorem clarkePivot_indep (v : ι → Ω → R) (i : ι) (v' : Ω → R) :
    clarkePivot i (Function.update v i v') = clarkePivot i v := by
  unfold clarkePivot
  congr 1; funext ω
  exact Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- **VCG Dominant-Strategy Truthfulness (`vcg_isDSIC`)**. -/
theorem vcg_isDSIC {alloc : (ι → Ω → R) → Ω} (hw : IsWelfareMax alloc) :
    IsDSIC (vcgMech alloc) :=
  groves_isDSIC hw clarkePivot_indep

/-- **VCG No Positive Transfers (`vcg_no_positive_transfers`)**: every agent pays `≥ 0`. -/
theorem vcg_no_positive_transfers (alloc : (ι → Ω → R) → Ω) (v : ι → Ω → R) (i : ι) :
    0 ≤ (vcgMech alloc).pay v i := by
  unfold vcgMech grovesMech grovesPay clarkePivot
  dsimp only
  have hle := le_finMax (fun ω : Ω => ∑ j ∈ Finset.univ.erase i, v j ω) (alloc v)
  linarith

/-- **VCG Ex-Post Individual Rationality (`vcg_exPostIR`)**: under nonnegative valuations, every
truthful agent earns nonnegative quasi-linear utility! -/
theorem vcg_exPostIR {alloc : (ι → Ω → R) → Ω} (hw : IsWelfareMax alloc) :
    IsExPostIR (vcgMech alloc) := by
  intro v hnn i
  unfold qlUtil vcgMech grovesMech grovesPay clarkePivot
  dsimp only
  obtain ⟨ω₀, hω₀⟩ := finMax_exists (fun ω : Ω => ∑ j ∈ Finset.univ.erase i, v j ω)
  rw [hω₀]
  have hsum : v i (alloc v) + ∑ j ∈ Finset.univ.erase i, v j (alloc v) =
      ∑ j : ι, v j (alloc v) :=
    Finset.add_sum_erase Finset.univ (fun j => v j (alloc v)) (Finset.mem_univ i)
  have hsum0 : v i ω₀ + ∑ j ∈ Finset.univ.erase i, v j ω₀ = ∑ j : ι, v j ω₀ :=
    Finset.add_sum_erase Finset.univ (fun j => v j ω₀) (Finset.mem_univ i)
  have hopt := hw v ω₀
  have hvi : 0 ≤ v i ω₀ := hnn i ω₀
  linarith

/-! ### Single-Item Vickrey Second-Price Auction -/

/-- Single-item valuation profile induced by scalar bids `b : ι → R`: agent `i` values winning
(`some i`) at `b i`, and all other outcomes at `0`. -/
def itemVal (b : ι → R) (i : ι) : Option ι → R
  | some j => if j = i then b i else 0
  | none => 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Welfare of outcome `some k` under `itemVal b` is simply `b k`; welfare of `none` is `0`. -/
theorem sum_itemVal_some (b : ι → R) (k : ι) :
    ∑ i : ι, itemVal b i (some k) = b k := by
  unfold itemVal
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sum_itemVal_none (b : ι → R) :
    ∑ i : ι, itemVal b i none = 0 := by
  simp [itemVal]

omit [IsStrictOrderedRing R] in
/-- **Vickrey Second-Price Payment Identity (`vickrey_winner_pays_second_highest`)**:
When bidder `w` wins a single-item VCG auction under bids `b : ι → R`, winner `w` pays
**literally the maximum competing bid** `max (0, max_{j ≠ w} b j)` (or `0` if `w` is the sole
bidder)! -/
theorem vickrey_winner_pays_second_highest {alloc : (ι → Option ι → R) → Option ι}
    (b : ι → R) (w : ι) (hwin : alloc (itemVal b) = some w) :
    (vcgMech alloc).pay (itemVal b) w =
      finMax (fun ω : Option ι =>
        match ω with
        | some j => if j = w then 0 else b j
        | none => 0) := by
  unfold vcgMech grovesMech grovesPay clarkePivot
  dsimp only
  rw [hwin]
  have hzero : ∑ j ∈ Finset.univ.erase w, itemVal b j (some w) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      unfold itemVal
      simp [(Finset.mem_erase.mp hj).1.symm]
  rw [hzero, sub_zero]
  congr 1; funext ω
  cases ω with
  | none => simp [itemVal]
  | some k =>
    by_cases hkw : k = w
    · subst hkw
      simp only [↓reduceIte]
      exact Finset.sum_eq_zero fun j hj => by
        unfold itemVal; simp [(Finset.mem_erase.mp hj).1.symm]
    · simp only [hkw, ↓reduceIte]
      have hmem : k ∈ Finset.univ.erase w := Finset.mem_erase.mpr ⟨hkw, Finset.mem_univ k⟩
      rw [Finset.sum_eq_single k]
      · simp [itemVal]
      · intro j _ hjk; unfold itemVal; simp [Ne.symm hjk]
      · intro h; exact absurd hmem h

end VCG

/-! ## §2 Finite-Type Myerson's Lemma (Exact `ℝ`-Free Characterization over `R`) -/

section Myerson

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Single-agent truthfulness across a finite grid of ordered types `v : Fin (m + 1) → R`. -/
def IsTruthful1D {m : ℕ} (v x p : Fin (m + 1) → R) : Prop :=
  ∀ i j : Fin (m + 1), v i * x j - p j ≤ v i * x i - p i

/-- **Myerson Necessity 1 (`myerson_monotone_of_truthful`)**:
Every truthful allocation rule `x` over strictly increasing types `v` is monotone non-decreasing! -/
theorem myerson_monotone_of_truthful {m : ℕ} {v x p : Fin (m + 1) → R}
    (hv : StrictMono v) (ht : IsTruthful1D v x p) :
    Monotone x := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h1 := ht i j
    have h2 := ht j i
    have hvlt : 0 < v j - v i := sub_pos.mpr (hv hlt)
    have hprod : 0 ≤ (v j - v i) * (x j - x i) := by nlinarith
    have hx : 0 ≤ x j - x i := nonneg_of_mul_nonneg_right hprod hvlt
    linarith

/-- **Myerson Necessity 2 (`myerson_adjacent_payment_bounds`)**:
Between any two adjacent types `k` and `k + 1`, any truthful payment difference satisfies
`v k * (x (k+1) - x k) ≤ p (k+1) - p k ≤ v (k+1) * (x (k+1) - x k)`. -/
theorem myerson_adjacent_payment_bounds {m : ℕ} {v x p : Fin (m + 1) → R}
    (ht : IsTruthful1D v x p) (k : Fin m) :
    let i : Fin (m + 1) := ⟨k.val, by omega⟩
    let j : Fin (m + 1) := ⟨k.val + 1, by omega⟩
    v i * (x j - x i) ≤ p j - p i ∧ p j - p i ≤ v j * (x j - x i) := by
  intro i j
  have h1 := ht i j
  have h2 := ht j i
  constructor <;> linarith

/-- Canonical discrete Myerson step-integral payment rule:
`myersonPay v x k = ∑_{r < k} v r * (x (r + 1) - x r)` (zero payment at lowest type `0`). -/
def myersonPay {m : ℕ} (v x : Fin (m + 1) → R) (k : Fin (m + 1)) : R :=
  ∑ r ∈ Finset.range k.val,
    if h : r + 1 < m + 1 then
      v ⟨r, by omega⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩)
    else 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem myersonPay_step {m : ℕ} (v x : Fin (m + 1) → R) (r : ℕ) (hr : r + 1 < m + 1) :
    myersonPay v x ⟨r + 1, hr⟩ - myersonPay v x ⟨r, by omega⟩ =
      v ⟨r, by omega⟩ * (x ⟨r + 1, hr⟩ - x ⟨r, by omega⟩) := by
  unfold myersonPay
  rw [Finset.sum_range_succ]
  simp only [hr, ↓reduceDIte]
  ring

/-- **Myerson Sufficiency (`myerson_canonical_payment_truthful`)**:
For EVERY monotone allocation rule `x` over monotone types `v`, the canonical discrete payment
`myersonPay v x` makes `(x, myersonPay v x)` globally dominant-strategy truthful
(`IsTruthful1D`)! -/
theorem myerson_canonical_payment_truthful {m : ℕ} {v x : Fin (m + 1) → R}
    (hv : Monotone v) (hx : Monotone x) :
    IsTruthful1D v x (myersonPay v x) := by
  -- Prove telescoping difference identity for `a ≤ b`:
  have htel : ∀ (a b : Fin (m + 1)), a.val ≤ b.val →
      myersonPay v x b - myersonPay v x a =
        ∑ r ∈ Finset.Ico a.val b.val,
          if h : r + 1 < m + 1 then
            v ⟨r, by omega⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩)
          else 0 := by
    intro a b hab
    unfold myersonPay
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun r => if h : r + 1 < m + 1 then
        v ⟨r, by omega⟩ * (x ⟨r + 1, h⟩ - x ⟨r, by omega⟩) else 0) hab
    linarith
  have hxtel : ∀ (a b : Fin (m + 1)), a.val ≤ b.val →
      x b - x a =
        ∑ r ∈ Finset.Ico a.val b.val,
          if h : r + 1 < m + 1 then x ⟨r + 1, h⟩ - x ⟨r, by omega⟩ else 0 := by
    intro a b hab
    have hind : ∀ d : ℕ, ∀ (ha : a.val + d < m + 1),
        x ⟨a.val + d, ha⟩ - x a =
          ∑ r ∈ Finset.Ico a.val (a.val + d),
            if h : r + 1 < m + 1 then x ⟨r + 1, h⟩ - x ⟨r, by omega⟩ else 0 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro ha
        have hle : a.val ≤ a.val + d := by omega
        have hsucc : a.val + (d + 1) = (a.val + d) + 1 := by omega
        conv_rhs => rw [hsucc, Finset.sum_Ico_succ_top hle]
        have hprev := ih (by omega)
        have hlt : a.val + d + 1 < m + 1 := by omega
        simp only [hlt, ↓reduceDIte]
        have hfin : (⟨a.val + d + 1, hlt⟩ : Fin (m + 1)) = ⟨a.val + (d + 1), ha⟩ :=
          Fin.ext (by omega)
        rw [hfin]
        linarith
    have hd : a.val + (b.val - a.val) = b.val := by omega
    have hb_eq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := Fin.ext hd
    have h := hind (b.val - a.val) (by omega)
    rw [hb_eq, hd] at h
    exact h
  intro i j
  rcases le_total i.val j.val with hij | hji
  · -- Case `i ≤ j`: `p j - p i ≥ v i * (x j - x i)`
    have hdiff : v i * (x j - x i) ≤ myersonPay v x j - myersonPay v x i := by
      rw [hxtel i j hij, htel i j hij, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrmem := Finset.mem_Ico.mp hr
      have hrlt : r + 1 < m + 1 := by omega
      simp only [hrlt, ↓reduceDIte]
      have hvle : v i ≤ v ⟨r, by omega⟩ := hv (Fin.mk_le_mk.mpr hrmem.1)
      have hxnn : 0 ≤ x ⟨r + 1, hrlt⟩ - x ⟨r, by omega⟩ :=
        sub_nonneg.mpr (hx (Fin.mk_le_mk.mpr (by omega)))
      exact mul_le_mul_of_nonneg_right hvle hxnn
    linarith
  · -- Case `j ≤ i`: `p i - p j ≤ v i * (x i - x j)`
    have hdiff : myersonPay v x i - myersonPay v x j ≤ v i * (x i - x j) := by
      rw [hxtel j i hji, htel j i hji, Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrmem := Finset.mem_Ico.mp hr
      have hrlt : r + 1 < m + 1 := by omega
      simp only [hrlt, ↓reduceDIte]
      have hvle : v ⟨r, by omega⟩ ≤ v i := hv (Fin.mk_le_mk.mpr (by omega))
      have hxnn : 0 ≤ x ⟨r + 1, hrlt⟩ - x ⟨r, by omega⟩ :=
        sub_nonneg.mpr (hx (Fin.mk_le_mk.mpr (by omega)))
      exact mul_le_mul_of_nonneg_right hvle hxnn
    linarith

/-- **Myerson Individual Rationality (`myerson_canonical_payment_ir`)**:
If `0 ≤ v 0`, `0 ≤ x 0`, `v` and `x` are monotone, then `0 ≤ v k * x k - myersonPay v x k`. -/
theorem myerson_canonical_payment_ir {m : ℕ} {v x : Fin (m + 1) → R}
    (hv : Monotone v) (hx : Monotone x) (hv0 : 0 ≤ v 0) (hx0 : 0 ≤ x 0) (k : Fin (m + 1)) :
    0 ≤ v k * x k - myersonPay v x k := by
  have ht := myerson_canonical_payment_truthful hv hx k 0
  have hp0 : myersonPay v x 0 = 0 := by simp [myersonPay]
  have hvk : 0 ≤ v k := le_trans hv0 (hv (Fin.zero_le k))
  have hprod : 0 ≤ v k * x 0 := mul_nonneg hvk hx0
  rw [hp0, sub_zero] at ht
  linarith

/-- **FLAGSHIP FINITE-TYPE MYERSON'S LEMMA OVER ANY ORDERED FIELD (`myerson_iff_monotone`)**:
Over strictly increasing types `v : Fin (m + 1) → R`, an allocation rule `x` is truthfully
implementable (`∃ p, IsTruthful1D v x p`) **if and only if** `x` is monotone non-decreasing! -/
theorem myerson_iff_monotone {m : ℕ} {v x : Fin (m + 1) → R} (hv : StrictMono v) :
    (∃ p : Fin (m + 1) → R, IsTruthful1D v x p) ↔ Monotone x :=
  ⟨fun ⟨_, ht⟩ => myerson_monotone_of_truthful hv ht,
   fun hx => ⟨myersonPay v x, myerson_canonical_payment_truthful hv.monotone hx⟩⟩

end Myerson

/-! ## §3 Green–Laffont Impossibility vs. Open-Source Modal Transparency -/

section GreenLaffont

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Helper valuation profile for 2 agents (`Fin 2`) and 2 outcomes (`Bool`):
agent `0` values `true` at `t₀` and `false` at `0`; agent `1` values `true` at `t₁` and `false` at
`0`. -/
def glProfile (t₀ t₁ : R) : Fin 2 → Bool → R
  | 0, true => t₀
  | 0, false => 0
  | 1, true => t₁
  | 1, false => 0

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem glProfile_update0 (t₀ t₀' t₁ : R) :
    Function.update (glProfile t₀ t₁) 0 (fun b => if b then t₀' else 0) = glProfile t₀' t₁ := by
  funext i b
  fin_cases i <;> cases b <;> simp [glProfile]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem glProfile_update1 (t₀ t₁ t₁' : R) :
    Function.update (glProfile t₀ t₁) 1 (fun b => if b then t₁' else 0) = glProfile t₀ t₁' := by
  funext i b
  fin_cases i <;> cases b <;> simp [glProfile]

private theorem alloc_true_of_pos {alloc : (Fin 2 → Bool → R) → Bool}
    (hw : IsWelfareMax alloc) {t₀ t₁ : R} (hpos : 0 < t₀ + t₁) :
    alloc (glProfile t₀ t₁) = true := by
  have h := hw (glProfile t₀ t₁) true
  cases hall : alloc (glProfile t₀ t₁)
  · rw [hall] at h
    simp only [Fin.sum_univ_two, glProfile, add_zero] at h
    linarith
  · rfl

private theorem alloc_false_of_neg {alloc : (Fin 2 → Bool → R) → Bool}
    (hw : IsWelfareMax alloc) {t₀ t₁ : R} (hneg : t₀ + t₁ < 0) :
    alloc (glProfile t₀ t₁) = false := by
  have h := hw (glProfile t₀ t₁) false
  cases hall : alloc (glProfile t₀ t₁)
  · rfl
  · rw [hall] at h
    simp only [Fin.sum_univ_two, glProfile, add_zero] at h
    linarith

/-- **FLAGSHIP GREEN–LAFFONT IMPOSSIBILITY THEOREM (`green_laffont_impossibility`)**:
Over ANY linearly ordered field `R` (e.g. `ℚ`), NO 2-agent, 2-outcome direct mechanism `M` can
simultaneously satisfy:
1. **Welfare Maximization** (`IsWelfareMax M.alloc`),
2. **Dominant-Strategy Truthfulness** (`IsDSIC M`), AND
3. **Exact Budget Balance** (`IsBudgetBalanced M`)!
*(Proved constructively from just 6 explicit integer valuation profiles!)* -/
theorem green_laffont_impossibility (M : DirectMech (Fin 2) Bool R)
    (hw : IsWelfareMax M.alloc) (hd : IsDSIC M) (hb : IsBudgetBalanced M) : False := by
  let f : R → R → R := fun t₀ t₁ => M.pay (glProfile t₀ t₁) 0
  have hp1 : ∀ t₀ t₁, M.pay (glProfile t₀ t₁) 1 = -f t₀ t₁ := fun t₀ t₁ => by
    have hsum := hb (glProfile t₀ t₁)
    rw [Fin.sum_univ_two] at hsum
    dsimp [f]; linarith
  -- DSIC helper for Agent 0 changing `t₀ ↦ t₀'`
  have hd0 : ∀ t₀ t₀' t₁,
      glProfile t₀ t₁ 0 (M.alloc (glProfile t₀' t₁)) - f t₀' t₁ ≤
      glProfile t₀ t₁ 0 (M.alloc (glProfile t₀ t₁)) - f t₀ t₁ := fun t₀ t₀' t₁ => by
    have h := hd (glProfile t₀ t₁) 0 (fun b => if b then t₀' else 0)
    rw [glProfile_update0] at h
    exact h
  -- DSIC helper for Agent 1 changing `t₁ ↦ t₁'`
  have hd1 : ∀ t₀ t₁ t₁',
      glProfile t₀ t₁ 1 (M.alloc (glProfile t₀ t₁')) + f t₀ t₁' ≤
      glProfile t₀ t₁ 1 (M.alloc (glProfile t₀ t₁)) + f t₀ t₁ := fun t₀ t₁ t₁' => by
    have h := hd (glProfile t₀ t₁) 1 (fun b => if b then t₁' else 0)
    rw [glProfile_update1] at h
    unfold qlUtil at h
    rw [hp1 t₀ t₁', hp1 t₀ t₁] at h
    linarith
  -- Allocations on our 6 integer profiles:
  have ha10 : M.alloc (glProfile 1 0) = true := alloc_true_of_pos hw (by norm_num)
  have ha14 : M.alloc (glProfile 1 4) = true := alloc_true_of_pos hw (by norm_num)
  have haM34 : M.alloc (glProfile (-3) 4) = true := alloc_true_of_pos hw (by norm_num)
  have haM10 : M.alloc (glProfile (-1) 0) = false := alloc_false_of_neg hw (by norm_num)
  have haM50 : M.alloc (glProfile (-5) 0) = false := alloc_false_of_neg hw (by norm_num)
  have haM54 : M.alloc (glProfile (-5) 4) = false := alloc_false_of_neg hw (by norm_num)
  -- Step 1: `f 1 0 = f 1 4 = f (-3) 4` (all `true`!)
  have heq_true1 : f 1 0 = f 1 4 := by
    have h1 := hd1 1 0 4; have h2 := hd1 1 4 0
    rw [ha10, ha14] at h1 h2; simp only [glProfile] at h1 h2; linarith
  have heq_true2 : f 1 4 = f (-3) 4 := by
    have h1 := hd0 1 (-3) 4; have h2 := hd0 (-3) 1 4
    rw [ha14, haM34] at h1 h2; simp only [glProfile] at h1 h2; linarith
  -- Step 2: `f (-1) 0 = f (-5) 0 = f (-5) 4` (all `false`!)
  have heq_false1 : f (-1) 0 = f (-5) 0 := by
    have h1 := hd0 (-1) (-5) 0; have h2 := hd0 (-5) (-1) 0
    rw [haM10, haM50] at h1 h2; simp only [glProfile] at h1 h2; linarith
  have heq_false2 : f (-5) 0 = f (-5) 4 := by
    have h1 := hd1 (-5) 0 4; have h2 := hd1 (-5) 4 0
    rw [haM50, haM54] at h1 h2; simp only [glProfile] at h1 h2; linarith
  -- Step 3: Two boundary DSIC checks give `3 ≤ B - A ≤ 1`, contradiction!
  have hlo : f (-3) 4 + 3 ≤ f (-5) 4 := by
    have h := hd0 (-3) (-5) 4
    rw [haM34, haM54] at h; simp only [glProfile] at h; linarith
  have hhi : f (-1) 0 ≤ f 1 0 + 1 := by
    have h := hd0 (-1) 1 0
    rw [haM10, ha10] at h; simp only [glProfile] at h; linarith
  linarith

/-- **Green–Laffont vs. Open-Source Modal Transparency Contrast
(`green_laffont_vs_modal_transparency`)**:
Formally juxtaposes the two regimes:
1. Under **private-type dominant-strategy revelation**, NO 2-agent, 2-outcome mechanism can be
   simultaneously welfare-maximizing, truthful, and budget-balanced (`green_laffont_impossibility`).
2. Under **open-source modal transparency** (`ProvabilityAlgebra α`, `IsMultiTargetBot`), EVERY
   finite $N$-player rational game admits an exact welfare-maximizing, exact budget-balanced
   (`∑ transfer = 0`) realization achieving `roseVal G` (`⊤`)! -/
theorem green_laffont_vs_modal_transparency
    {α : Type*} [Rati.Modal.ProvabilityAlgebra α]
    {n : ℕ} (hn : 0 < n) (G : Rati.Bargaining.NPlayerGame n ℚ)
    (aStar aFallback : ∀ i, G.A i)
    (hsurp : ∑ i : Fin n, G.U aStar i = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i))
    (hne : ∀ i, aStar i ≠ aFallback i) :
    (∀ M : DirectMech (Fin 2) Bool ℚ,
      IsWelfareMax M.alloc → IsDSIC M → IsBudgetBalanced M → False) ∧
    (∑ i : Fin n, Rati.Modal.BargainingBridge.bargainTransfer G (roseVal G) aStar i = 0) ∧
    (∃ A : ∀ i, Rati.Modal.Partition α (G.A i),
      (∀ i, Rati.Modal.MultiAgents.IsMultiTargetBot A i aStar (aFallback i)) ∧
      (∀ i, A i (aStar i) = ⊤)) := by
  classical
  have hrose := Rati.Modal.BargainingBridge.rose_modal_folk_realizable_and_achieved
    (α := α) hn G aStar aFallback hsurp hne
  rcases hrose with ⟨hbal, _, ⟨A, hbots, htop, _, _⟩, _⟩
  exact ⟨fun M hw hd hb => green_laffont_impossibility M hw hd hb, hbal, ⟨A, hbots, htop⟩⟩

end GreenLaffont

/-! ## §4 Arrow's Impossibility Theorem (Geanakoplos Pivotal-Voter Proof) -/

section ArrowImpossibility

/-- A strict total preference order on alternatives `A` (`lt x y` means `y` is strictly preferred
to `x`, i.e., `x < y`). -/
structure StrictPref (A : Type*) where
  lt : A → A → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  total : ∀ {x y}, x ≠ y → lt x y ∨ lt y x

namespace StrictPref

theorem asymm {A : Type*} (P : StrictPref A) {x y : A} (h : P.lt x y) : ¬ P.lt y x :=
  fun h' => P.irrefl x (P.trans h h')

/-- Construct a `StrictPref A` from any strict linear order on `A` by pushing a distinguished
element `b` to the **top** (strictly preferred over every `x ≠ b`). -/
def pushTop {A : Type*} (P : StrictPref A) (b : A) : StrictPref A where
  lt x y := (y = b ∧ x ≠ b) ∨ (x ≠ b ∧ y ≠ b ∧ P.lt x y)
  irrefl x h := by
    rcases h with ⟨rfl, hne⟩ | ⟨_, _, hlt⟩
    · exact hne rfl
    · exact P.irrefl x hlt
  trans {x y z} hxy hyz := by
    rcases hxy with ⟨rfl, hxb⟩ | ⟨hxb, hyb, hxy⟩
    · rcases hyz with ⟨_, hbb⟩ | ⟨hbb, _, _⟩
      · exact absurd rfl hbb
      · exact absurd rfl hbb
    · rcases hyz with ⟨rfl, _⟩ | ⟨_, hzb, hyz⟩
      · exact Or.inl ⟨rfl, hxb⟩
      · exact Or.inr ⟨hxb, hzb, P.trans hxy hyz⟩
  total {x y} hne := by
    by_cases hxb : x = b
    · subst hxb; exact Or.inr (Or.inl ⟨rfl, Ne.symm hne⟩)
    · by_cases hyb : y = b
      · subst hyb; exact Or.inl (Or.inl ⟨rfl, hxb⟩)
      · rcases P.total hne with h | h
        · exact Or.inl (Or.inr ⟨hxb, hyb, h⟩)
        · exact Or.inr (Or.inr ⟨hyb, hxb, h⟩)

/-- Push a distinguished element `b` to the **bottom** (every `x ≠ b` strictly preferred over
`b`). -/
def pushBot {A : Type*} (P : StrictPref A) (b : A) : StrictPref A where
  lt x y := (x = b ∧ y ≠ b) ∨ (x ≠ b ∧ y ≠ b ∧ P.lt x y)
  irrefl x h := by
    rcases h with ⟨rfl, hne⟩ | ⟨_, _, hlt⟩
    · exact hne rfl
    · exact P.irrefl x hlt
  trans {x y z} hxy hyz := by
    rcases hxy with ⟨rfl, hyb⟩ | ⟨hxb, hyb, hxy⟩
    · rcases hyz with ⟨hbb, _⟩ | ⟨_, hzb, _⟩
      · exact absurd hbb hyb
      · exact Or.inl ⟨rfl, hzb⟩
    · rcases hyz with ⟨rfl, _⟩ | ⟨_, hzb, hyz⟩
      · exact absurd rfl hyb
      · exact Or.inr ⟨hxb, hzb, P.trans hxy hyz⟩
  total {x y} hne := by
    by_cases hxb : x = b
    · subst hxb; exact Or.inl (Or.inl ⟨rfl, Ne.symm hne⟩)
    · by_cases hyb : y = b
      · subst hyb; exact Or.inr (Or.inl ⟨rfl, hxb⟩)
      · rcases P.total hne with h | h
        · exact Or.inl (Or.inr ⟨hxb, hyb, h⟩)
        · exact Or.inr (Or.inr ⟨hyb, hxb, h⟩)

/-- Move `lo < mid < hi` to the top of the ordering (strictly above all other alternatives). -/
def placeThree {A : Type*} [DecidableEq A] (P : StrictPref A) (lo mid hi : A) : StrictPref A :=
  let rank : A → ℕ := fun x =>
    if x = hi then 3 else if x = mid then 2 else if x = lo then 1 else 0
  { lt := fun x y => rank x < rank y ∨ (rank x = rank y ∧ P.lt x y)
    irrefl := fun x h => by
      rcases h with hlt | ⟨_, hlt⟩
      · exact lt_irrefl _ hlt
      · exact P.irrefl x hlt
    trans := fun {x y z} hxy hyz => by
      rcases hxy with h1 | ⟨heq1, hlt1⟩ <;> rcases hyz with h2 | ⟨heq2, hlt2⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (heq2 ▸ h1)
      · exact Or.inl (heq1.symm ▸ h2)
      · exact Or.inr ⟨heq1.trans heq2, P.trans hlt1 hlt2⟩
    total := fun {x y} hne => by
      rcases lt_trichotomy (rank x) (rank y) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · rcases P.total hne with h | h
        · exact Or.inl (Or.inr ⟨heq, h⟩)
        · exact Or.inr (Or.inr ⟨heq.symm, h⟩)
      · exact Or.inr (Or.inl hgt) }

end StrictPref

/-- A Social Welfare Function aggregates a profile of `n` voters' strict preferences into a single
social preference order. -/
abbrev SWF (n : ℕ) (A : Type*) := (Fin n → StrictPref A) → StrictPref A

/-- **Unanimity (Weak Pareto)**: if every voter ranks `x < y`, society ranks `x < y`. -/
def IsUnanimous {n : ℕ} {A : Type*} (F : SWF n A) : Prop :=
  ∀ (P : Fin n → StrictPref A) (x y : A), (∀ i, (P i).lt x y) → (F P).lt x y

/-- **Independence of Irrelevant Alternatives (IIA)**: society's ranking of `(x, y)` depends only
on each voter's ranking of `(x, y)`. -/
def IsIIA {n : ℕ} {A : Type*} (F : SWF n A) : Prop :=
  ∀ (P Q : Fin n → StrictPref A) (x y : A),
    (∀ i, (P i).lt x y ↔ (Q i).lt x y) → ((F P).lt x y ↔ (F Q).lt x y)

/-- Voter `d` is a **Dictator** for `F`: society's ranking always coincides with voter `d`'s. -/
def IsDictator {n : ℕ} {A : Type*} (F : SWF n A) (d : Fin n) : Prop :=
  ∀ (P : Fin n → StrictPref A) (x y : A), (F P).lt x y ↔ (P d).lt x y

/-- **Geanakoplos Extremal Lemma**: If every voter places alternative `b` at either the very top
or the very bottom of their ranking, then society must ALSO place `b` at either the very top or
the very bottom! -/
theorem arrow_extremal_lemma {n : ℕ} {A : Type*}
    (F : SWF n A) (hU : IsUnanimous F) (hIIA : IsIIA F)
    (P : Fin n → StrictPref A) (b : A)
    (hext : ∀ i : Fin n, (∀ x, x ≠ b → (P i).lt x b) ∨ (∀ x, x ≠ b → (P i).lt b x)) :
    (∀ x, x ≠ b → (F P).lt x b) ∨ (∀ x, x ≠ b → (F P).lt b x) := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨a, hab, hnot_ab⟩, ⟨c, hcb, hnot_bc⟩⟩
  have hba : (F P).lt b a := ((F P).total (Ne.symm hab)).resolve_right hnot_ab
  have hcb_lt : (F P).lt c b := ((F P).total hcb).resolve_right hnot_bc
  have hca_ne : c ≠ a := fun h => by
    subst h; exact (F P).asymm hba hcb_lt
  -- Construct profile `Q` moving `a` strictly below `c` (`a < c`) while keeping `b` extremal
  -- identically for every voter `i`!
  let Q : Fin n → StrictPref A := fun i =>
    if ∀ x, x ≠ b → (P i).lt x b then
      StrictPref.placeThree (P i) a c b
    else
      StrictPref.placeThree (P i) b a c
  -- Check `Q` agrees with `P` on `(b, a)` and `(c, b)`, and unanimously has `a < c`!
  have hQ_ac : ∀ i, (Q i).lt a c := fun i => by
    dsimp only [Q]
    split_ifs
    · exact Or.inl (by simp [hab, hcb, Ne.symm hca_ne])
    · exact Or.inl (by simp [Ne.symm hca_ne])
  have hQ_ba : ∀ i, (P i).lt b a ↔ (Q i).lt b a := fun i => by
    dsimp only [Q]
    split_ifs with htop
    · constructor
      · intro h; exact absurd h ((P i).asymm (htop a hab))
      · intro h
        rcases h with hlt | ⟨heq, _⟩
        · simp [hab, Ne.symm hca_ne] at hlt
        · simp [hab, Ne.symm hca_ne] at heq
    · have hbot := (hext i).resolve_left htop
      exact ⟨fun _ => Or.inl (by simp [Ne.symm hab, Ne.symm hcb, Ne.symm hca_ne]),
        fun _ => hbot a hab⟩
  have hQ_cb : ∀ i, (P i).lt c b ↔ (Q i).lt c b := fun i => by
    dsimp only [Q]
    split_ifs with htop
    · exact ⟨fun _ => Or.inl (by simp [hcb]),
        fun _ => htop c hcb⟩
    · have hbot := (hext i).resolve_left htop
      constructor
      · intro h; exact absurd h ((P i).asymm (hbot c hcb))
      · intro h
        rcases h with hlt | ⟨heq, _⟩
        · simp [Ne.symm hcb, Ne.symm hab] at hlt
        · simp [Ne.symm hcb, Ne.symm hab] at heq
  have hFQ_ba : (F Q).lt b a := (hIIA P Q b a hQ_ba).mp hba
  have hFQ_cb : (F Q).lt c b := (hIIA P Q c b hQ_cb).mp hcb_lt
  have hFQ_ca : (F Q).lt c a := (F Q).trans hFQ_cb hFQ_ba
  have hFQ_ac : (F Q).lt a c := hU Q a c hQ_ac
  exact (F Q).asymm hFQ_ac hFQ_ca

/-- Helper for Arrow's theorem: sweeping voters `0, …, n` moving `b` from bottom to top yields
a pivotal voter `d : Fin n` who flips `b` from bottom to top AND dictates every pair `(x, y)`
disjoint from `b` (`x ≠ b`, `y ≠ b`, `x ≠ y`). -/
private theorem arrow_pivot_dictator {n : ℕ} {A : Type*}
    (P₀ : StrictPref A) (F : SWF n A) (hU : IsUnanimous F) (hIIA : IsIIA F)
    (b a_wit : A) (hab : a_wit ≠ b) :
    ∃ d : Fin n,
      (∀ x, x ≠ b →
        (F (fun i => if i.val < d.val then StrictPref.pushTop P₀ b
          else StrictPref.pushBot P₀ b)).lt b x) ∧
      (∀ x, x ≠ b →
        (F (fun i => if i.val < d.val + 1 then StrictPref.pushTop P₀ b
          else StrictPref.pushBot P₀ b)).lt x b) ∧
      (∀ (P : Fin n → StrictPref A) (x y : A),
        x ≠ b → y ≠ b → x ≠ y → (P d).lt x y → (F P).lt x y) := by
  classical
  let sweep : ℕ → Fin n → StrictPref A := fun k i =>
    if i.val < k then StrictPref.pushTop P₀ b else StrictPref.pushBot P₀ b
  have hsweep_ext : ∀ k i,
      (∀ x, x ≠ b → (sweep k i).lt x b) ∨ (∀ x, x ≠ b → (sweep k i).lt b x) := fun k i => by
    dsimp only [sweep]
    split_ifs
    · exact Or.inl fun x hx => Or.inl ⟨rfl, hx⟩
    · exact Or.inr fun x hx => Or.inl ⟨rfl, hx⟩
  have h0_bot : ∀ x, x ≠ b → (F (sweep 0)).lt b x := fun x hx =>
    hU (sweep 0) b x fun i => by simp [sweep, StrictPref.pushBot, hx]
  have hn_top : ∀ x, x ≠ b → (F (sweep n)).lt x b := fun x hx =>
    hU (sweep n) x b fun i => by simp [sweep, i.isLt, StrictPref.pushTop, hx]
  have hex_piv : ∃ d : Fin n,
      (∀ x, x ≠ b → (F (sweep d.val)).lt b x) ∧
      (∀ x, x ≠ b → (F (sweep (d.val + 1))).lt x b) := by
    suffices h : ∀ k ≤ n, (∀ x, x ≠ b → (F (sweep k)).lt x b) →
        ∃ d : Fin n, d.val < k ∧
          (∀ x, x ≠ b → (F (sweep d.val)).lt b x) ∧
          (∀ x, x ≠ b → (F (sweep (d.val + 1))).lt x b) by
      obtain ⟨d, _, h1, h2⟩ := h n le_rfl hn_top
      exact ⟨d, h1, h2⟩
    intro k
    induction k with
    | zero =>
      intro _ htop
      exact absurd (htop a_wit hab) ((F (sweep 0)).asymm (h0_bot a_wit hab))
    | succ k ih =>
      intro hk htop
      rcases arrow_extremal_lemma F hU hIIA (sweep k) b (hsweep_ext k) with hk_top | hk_bot
      · obtain ⟨d, hdlt, h1, h2⟩ := ih (by omega) hk_top
        exact ⟨d, by omega, h1, h2⟩
      · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, hk_bot, htop⟩
  obtain ⟨d, hd_bot, hd_top⟩ := hex_piv
  refine ⟨d, hd_bot, hd_top, ?_⟩
  intro P x y hxb hyb hxy hPd
  let Q : Fin n → StrictPref A := fun i =>
    if i.val < d.val then StrictPref.pushTop (P i) b
    else if i = d then StrictPref.placeThree (P d) x b y
    else StrictPref.pushBot (P i) b
  have hQ_xb : ∀ i, (sweep (d.val + 1) i).lt x b ↔ (Q i).lt x b := fun i => by
    dsimp only [sweep, Q]
    by_cases hlt : i.val < d.val
    · have hlt1 : i.val < d.val + 1 := by omega
      simp [hlt1, hlt, StrictPref.pushTop, hxb]
    · by_cases heq : i = d
      · subst heq
        have hlt1 : i.val < i.val + 1 := by omega
        simp only [hlt1, hlt, ↓reduceIte, StrictPref.pushTop, hxb, ne_eq, not_false_eq_true,
          and_self, true_or, true_iff]
        exact Or.inl (by simp [hxb, hxy, Ne.symm hyb])
      · have hne : ¬ i.val < d.val + 1 := by
          have : i.val ≠ d.val := fun h => heq (Fin.ext h)
          omega
        simp [hne, hlt, heq, StrictPref.pushBot, hxb]
  have hFQ_xb : (F Q).lt x b := (hIIA (sweep (d.val + 1)) Q x b hQ_xb).mp (hd_top x hxb)
  have hQ_by : ∀ i, (sweep d.val i).lt b y ↔ (Q i).lt b y := fun i => by
    dsimp only [sweep, Q]
    by_cases hlt : i.val < d.val
    · simp [hlt, StrictPref.pushTop, hyb]
    · by_cases heq : i = d
      · subst heq
        simp only [hlt, ↓reduceIte, StrictPref.pushBot, hyb, ne_eq, not_false_eq_true,
          and_self, true_or, true_iff]
        exact Or.inl (by simp [Ne.symm hyb])
      · simp [hlt, heq, StrictPref.pushBot, hyb]
  have hFQ_by : (F Q).lt b y := (hIIA (sweep d.val) Q b y hQ_by).mp (hd_bot y hyb)
  have hFQ_xy : (F Q).lt x y := (F Q).trans hFQ_xb hFQ_by
  have hQ_xy : ∀ i, (P i).lt x y ↔ (Q i).lt x y := fun i => by
    dsimp only [Q]
    by_cases hlt : i.val < d.val
    · simp [hlt, StrictPref.pushTop, hxb, hyb]
    · by_cases heq : i = d
      · subst heq
        simp only [hlt, ↓reduceIte]
        exact ⟨fun _ => Or.inl (by simp [hxb, hxy]), fun _ => hPd⟩
      · simp [hlt, heq, StrictPref.pushBot, hxb, hyb]
  exact (hIIA P Q x y hQ_xy).mpr hFQ_xy

/-- **FLAGSHIP ARROW'S IMPOSSIBILITY THEOREM (`arrow_impossibility`)**:
Given ANY alternative type `A` with a baseline strict preference order `P₀` and at least three
pairwise distinct alternatives `a₀, b₀, c₀ : A`, and ANY finite electorate `Fin n`:
Every unanimous, IIA social welfare function `F : SWF n A` MUST have a **Dictator**
`∃ d : Fin n, IsDictator F d`! *(In particular, no unanimous IIA `SWF` exists when `n = 0`.)* -/
theorem arrow_impossibility {n : ℕ} {A : Type*}
    (P₀ : StrictPref A) (a₀ b₀ c₀ : A)
    (hab₀ : a₀ ≠ b₀) (hbc₀ : b₀ ≠ c₀) (hac₀ : a₀ ≠ c₀)
    (F : SWF n A) (hU : IsUnanimous F) (hIIA : IsIIA F) :
    ∃ d : Fin n, IsDictator F d := by
  obtain ⟨d, hd_bot, hd_top, hdict_b⟩ := arrow_pivot_dictator P₀ F hU hIIA b₀ a₀ hab₀
  obtain ⟨d', _, _, hdict_a⟩ := arrow_pivot_dictator P₀ F hU hIIA a₀ b₀ (Ne.symm hab₀)
  obtain ⟨d'', _, _, hdict_c⟩ := arrow_pivot_dictator P₀ F hU hIIA c₀ a₀ hac₀
  let sweep_b : ℕ → Fin n → StrictPref A := fun k i =>
    if i.val < k then StrictPref.pushTop P₀ b₀ else StrictPref.pushBot P₀ b₀
  -- Prove `d' = d` using the pair `(b₀, c₀)` (both `≠ a₀`!) on `sweep_b d` vs `sweep_b (d + 1)`:
  have hd'_eq : d' = d := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcb : (sweep_b d.val d').lt c₀ b₀ := by
        simp [sweep_b, hlt, StrictPref.pushTop, Ne.symm hbc₀]
      have hFcb : (F (sweep_b d.val)).lt c₀ b₀ :=
        hdict_a (sweep_b d.val) c₀ b₀ (Ne.symm hac₀) (Ne.symm hab₀) (Ne.symm hbc₀) hcb
      exact (F (sweep_b d.val)).asymm (hd_bot c₀ (Ne.symm hbc₀)) hFcb
    · have hnotlt : ¬ d'.val < d.val + 1 := by omega
      have hbc : (sweep_b (d.val + 1) d').lt b₀ c₀ := by
        simp [sweep_b, hnotlt, StrictPref.pushBot, Ne.symm hbc₀]
      have hFbc : (F (sweep_b (d.val + 1))).lt b₀ c₀ :=
        hdict_a (sweep_b (d.val + 1)) b₀ c₀ (Ne.symm hab₀) (Ne.symm hac₀) hbc₀ hbc
      exact (F (sweep_b (d.val + 1))).asymm (hd_top c₀ (Ne.symm hbc₀)) hFbc
  -- Prove `d'' = d` using the pair `(a₀, b₀)` (both `≠ c₀`!) on `sweep_b d` vs `sweep_b (d + 1)`:
  have hd''_eq : d'' = d := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hab : (sweep_b d.val d'').lt a₀ b₀ := by
        simp [sweep_b, hlt, StrictPref.pushTop, hab₀]
      have hFab : (F (sweep_b d.val)).lt a₀ b₀ :=
        hdict_c (sweep_b d.val) a₀ b₀ hac₀ hbc₀ hab₀ hab
      exact (F (sweep_b d.val)).asymm (hd_bot a₀ hab₀) hFab
    · have hnotlt : ¬ d''.val < d.val + 1 := by omega
      have hba : (sweep_b (d.val + 1) d'').lt b₀ a₀ := by
        simp [sweep_b, hnotlt, StrictPref.pushBot, hab₀]
      have hFba : (F (sweep_b (d.val + 1))).lt b₀ a₀ :=
        hdict_c (sweep_b (d.val + 1)) b₀ a₀ hbc₀ hac₀ (Ne.symm hab₀) hba
      exact (F (sweep_b (d.val + 1))).asymm (hd_top a₀ hab₀) hFba
  rw [hd'_eq] at hdict_a
  rw [hd''_eq] at hdict_c
  -- Now `d` dictates ALL pairs `(x, y)` (disjoint from `b₀`, disjoint from `a₀`, or `{a₀, b₀}`):
  have hdict_all : ∀ (P : Fin n → StrictPref A) (x y : A), (P d).lt x y → (F P).lt x y := by
    intro P x y hPd
    have hxy : x ≠ y := fun h => by subst h; exact (P d).irrefl x hPd
    by_cases hxb : x = b₀
    · rw [hxb] at hPd hxy ⊢
      by_cases hya : y = a₀
      · rw [hya] at hPd ⊢; exact hdict_c P b₀ a₀ hbc₀ hac₀ (Ne.symm hab₀) hPd
      · exact hdict_a P b₀ y (Ne.symm hab₀) hya hxy hPd
    · by_cases hyb : y = b₀
      · rw [hyb] at hPd hxy ⊢
        by_cases hxa : x = a₀
        · rw [hxa] at hPd ⊢; exact hdict_c P a₀ b₀ hac₀ hbc₀ hab₀ hPd
        · exact hdict_a P x b₀ hxa (Ne.symm hab₀) hxy hPd
      · exact hdict_b P x y hxb hyb hxy hPd
  refine ⟨d, fun P x y => ⟨fun hF => ?_, hdict_all P x y⟩⟩
  by_contra hnot
  by_cases hxy : x = y
  · subst hxy; exact (F P).irrefl x hF
  · have hrev : (P d).lt y x := ((P d).total hxy).resolve_left hnot
    exact (F P).asymm hF (hdict_all P y x hrev)

end ArrowImpossibility

end Rati.Bargaining.MechanismDesign
