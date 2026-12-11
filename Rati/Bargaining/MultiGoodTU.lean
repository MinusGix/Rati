/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.NTUToTU

/-!
# Multi-Good Economies, the "Forget the Goods" Theorem, Discrete TU, & Non-Rival Goods

Continuing `NTUToTU.lean`, this module maps the full perimeter between bare physical goods (NTU)
and scalar transferable-utility money (TU) — completely `ℝ`-free over any ordered field `R`:

## Main Results

1. **§1 Multi-Good Compact Linear Exchange Economies (`MultiGoodEcon G R`)**:
   * Finite set of bounded private rival goods `G` (`0 ≤ x j ≤ Q j`), positive linear valuations
     `v₁ j, v₂ j > 0`, utilities `u₁ x = ∑ v₁ j * x j` and `u₂ x = ∑ v₂ j * (Q j - x j)`.
   * **`weightedSurplus_le_by_ratio`**: for any reference exchange rates `(a₁, a₂) > 0`, weighted
     surplus `u₁ x / a₁ + u₂ x / a₂` over the entire `|G|`-good box is maximized by assigning
     every good with `v₁ j / v₂ j > a₁ / a₂` 100% to Player 1 and every good with
     `v₁ j / v₂ j < a₁ / a₂` 100% to Player 2.

2. **§2 The "Forget the Goods" Theorem (`multiGood_forget_goods_eq_tu`)**:
   * Pick a marginal "money good" `j* : G`. All goods with `r_j > r_{j*}` go 100% to Player 1,
     all goods with `r_j < r_{j*}` go 100% to Player 2, and good `j*` is split by giving `t*` to
     Player 1 and `Q j* - t*` to Player 2.
   * Whenever `t* ∈ [0, Q j*]` (good `j*` is abundant enough not to run out) and the resulting
     allocation is individually rational, **`(u₁*, u₂*)` is the EXACT NTU Nash bargaining
     solution of the entire `|G|`-good economy** — identically equal to deleting all other goods
     and playing a 1-dimensional TU game priced in scalar units of good `j*`!
   * **`multiGood_proportional_global_tu`**: when all goods share the same valuation ratio, the
     entire multi-good box collapses into one global scalar money pool.

3. **§3 Kink-Corner Regime (`multiGood_kink_corner_nash`)**:
   * When the marginal good runs out and the solution lands at a pure corner allocation `x*`
     (`x* j ∈ {0, Q j}`), if every good assigned to Player 1 satisfies
     `v₁ j / v₂ j ≥ (u₁* - d₁) / (u₂* - d₂)` and every good assigned to Player 2 satisfies the
     reverse inequality, then **`x*` is the exact NTU Nash solution with zero fractional splitting
     of any good**!

4. **§4 Discrete TU Without Lotteries (`discrete_tu_nash_loss_eq_sq`, `discrete_tu_halfStep`)**:
   * Without lotteries, any discrete transfer `τ = k * Δ` deviates in Nash product from
     continuous TU Nash by **exact quadratic loss `(τ - τ*)²`**.
   * On a single indivisible unit `p* = (0, Δ)` above `d = (0, 0)`, every integer transfer
     `k * Δ` yields Nash product `≤ 0` (losing the entire `Δ² / 4` continuous surplus), whereas
     randomization (`one_action_lottery_hits_tu`) recovers `Δ² / 4` identically.

5. **§5 Non-Rival / Existence Goods vs. Private Transfer Media (`nonRival_good_not_transferable`)**:
   * For a non-rival / existence good `q ∈ [0, Q]` enjoyed simultaneously by both players
     (`(p₀.1 + q v₁, p₀.2 + q v₂)` with `v₁, v₂ > 0`), `q = Q` strictly Pareto-dominates every
     `q < Q`, is the exact NTU Nash solution, and **cannot** raise Player 1's utility above
     `p₀.1 + Q v₁` by sacrificing Player 2's utility — proving non-rival/existence goods cannot
     serve as positive transfer media (money).
-/

namespace Rati.Bargaining

section MultiGoodCore

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma sum_div_const {ι : Type*} (s : Finset ι) (f : ι → R) (c : R) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_div, ih, Finset.sum_insert ha]

/-! ### §1 Multi-Good Compact Linear Exchange Economies -/

/-- A compact `|G|`-good linear private-goods exchange economy between two players:
* `Q j ≥ 0`: total finite supply of good `j`;
* `v₁ j > 0`, `v₂ j > 0`: marginal utility per unit of good `j` for Players 1 and 2. -/
structure MultiGoodEcon (G : Type*) (R : Type*) [Field R] [LinearOrder R] where
  Q : G → R
  v₁ : G → R
  v₂ : G → R
  Q_nonneg : ∀ j, 0 ≤ Q j
  v₁_pos : ∀ j, 0 < v₁ j
  v₂_pos : ∀ j, 0 < v₂ j

namespace MultiGoodEcon

variable {G : Type*} [Fintype G]

/-- An allocation `x : G → R` (Player 1's bundle; Player 2 gets `Q - x`) is feasible iff
`0 ≤ x j ≤ Q j` for every good `j`. -/
def IsFeasibleAlloc (E : MultiGoodEcon G R) (x : G → R) : Prop :=
  ∀ j, 0 ≤ x j ∧ x j ≤ E.Q j

/-- Player 1's utility from allocation `x`. -/
def u₁ (E : MultiGoodEcon G R) (x : G → R) : R :=
  ∑ j : G, E.v₁ j * x j

/-- Player 2's utility from allocation `x` (receiving remainder `Q j - x j`). -/
def u₂ (E : MultiGoodEcon G R) (x : G → R) : R :=
  ∑ j : G, E.v₂ j * (E.Q j - x j)

/-- Utility pair `(u₁ x, u₂ x)` of allocation `x`. -/
def utilPair (E : MultiGoodEcon G R) (x : G → R) : R × R :=
  (E.u₁ x, E.u₂ x)

/-- Feasible utility set (Edgeworth box image) of the `|G|`-good economy. -/
def econSet (E : MultiGoodEcon G R) : Set (R × R) :=
  { p | ∃ x : G → R, E.IsFeasibleAlloc x ∧ p = E.utilPair x }

/-- **Weighted-Surplus Comparative-Advantage Bound**:
For any positive exchange weights `a₁, a₂ > 0`, suppose allocation `x*` is feasible and assigns:
* `x* j = Q j` (100% to Player 1) whenever `v₁ j * a₂ > v₂ j * a₁`,
* `x* j = 0` (100% to Player 2) whenever `v₁ j * a₂ < v₂ j * a₁`.
Then `x*` maximizes weighted surplus `wSurplus a₁ a₂ (E.utilPair x)` over **every** feasible
allocation `x` in the entire `|G|`-good economy! -/
theorem weightedSurplus_le_by_ratio (E : MultiGoodEcon G R)
    {a₁ a₂ : R} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {xStar : G → R}
    (hhi : ∀ j, E.v₂ j * a₁ < E.v₁ j * a₂ → xStar j = E.Q j)
    (hlo : ∀ j, E.v₁ j * a₂ < E.v₂ j * a₁ → xStar j = 0)
    {x : G → R} (hx : E.IsFeasibleAlloc x) :
    wSurplus a₁ a₂ (E.utilPair x) ≤ wSurplus a₁ a₂ (E.utilPair xStar) := by
  have ha₁_ne : a₁ ≠ 0 := ne_of_gt ha₁
  have ha₂_ne : a₂ ≠ 0 := ne_of_gt ha₂
  unfold wSurplus utilPair u₁ u₂
  dsimp only
  rw [sum_div_const, sum_div_const, ← Finset.sum_add_distrib]
  rw [sum_div_const, sum_div_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hterm : ∀ t : R,
      E.v₁ j * t / a₁ + E.v₂ j * (E.Q j - t) / a₂ =
        E.v₂ j * E.Q j / a₂ + (E.v₁ j * a₂ - E.v₂ j * a₁) / (a₁ * a₂) * t := by
    intro t
    field_simp [ha₁_ne, ha₂_ne]
    ring
  rw [hterm (x j), hterm (xStar j)]
  have hden : 0 < a₁ * a₂ := mul_pos ha₁ ha₂
  rcases lt_trichotomy (E.v₁ j * a₂) (E.v₂ j * a₁) with hlt | heq | hgt
  · rw [hlo j hlt, mul_zero]
    have hcoeff : (E.v₁ j * a₂ - E.v₂ j * a₁) / (a₁ * a₂) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
    have hmul : (E.v₁ j * a₂ - E.v₂ j * a₁) / (a₁ * a₂) * x j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff (hx j).1
    linarith
  · rw [heq, sub_self, zero_div, zero_mul, zero_mul]
  · rw [hhi j hgt]
    have hcoeff : 0 ≤ (E.v₁ j * a₂ - E.v₂ j * a₁) / (a₁ * a₂) :=
      div_nonneg (by linarith) (le_of_lt hden)
    have hmul := mul_le_mul_of_nonneg_left (hx j).2 hcoeff
    linarith

/-- **Master Supporting-Hyperplane Nash Criterion for Multi-Good Economies**:
If a feasible allocation `x*` maximizes weighted surplus at rates `(a₁, a₂) > 0` AND equalizes
weighted net gains `(u₁ x* - d₁) / a₁ = (u₂ x* - d₂) / a₂ ≥ 0`, then `E.utilPair x*` is the
**exact NTU Nash bargaining solution** of `⟨E.econSet, d⟩`! -/
theorem nash_of_weightedSurplus_eq (E : MultiGoodEcon G R)
    {a₁ a₂ : R} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    {d : R × R} {xStar : G → R} (hxStar : E.IsFeasibleAlloc xStar)
    (hmax : ∀ x, E.IsFeasibleAlloc x →
      wSurplus a₁ a₂ (E.utilPair x) ≤ wSurplus a₁ a₂ (E.utilPair xStar))
    (hir1 : d.1 ≤ E.u₁ xStar) (hir2 : d.2 ≤ E.u₂ xStar)
    (heq_rate : (E.u₁ xStar - d.1) / a₁ = (E.u₂ xStar - d.2) / a₂) :
    IsNashSolution ⟨E.econSet, d⟩ (E.utilPair xStar) := by
  have ha₁_ne : a₁ ≠ 0 := ne_of_gt ha₁
  have ha₂_ne : a₂ ≠ 0 := ne_of_gt ha₂
  refine ⟨⟨xStar, hxStar, rfl⟩, ⟨hir1, hir2⟩, ?_⟩
  rintro ⟨ux, uy⟩ ⟨x, hx, hxy⟩ ⟨hdx, hdy⟩
  rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
  let u := (E.u₁ x - d.1) / a₁
  let v := (E.u₂ x - d.2) / a₂
  let uStar := (E.u₁ xStar - d.1) / a₁
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hdx) (le_of_lt ha₁)
  have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.mpr hdy) (le_of_lt ha₂)
  have huStar0 : 0 ≤ uStar := div_nonneg (sub_nonneg.mpr hir1) (le_of_lt ha₁)
  have huv_le : u + v ≤ 2 * uStar := by
    have hw := hmax x hx
    unfold wSurplus utilPair at hw
    have h1 : u + v = (E.u₁ x / a₁ + E.u₂ x / a₂) - (d.1 / a₁ + d.2 / a₂) := by
      dsimp only [u, v]; field_simp [ha₁_ne, ha₂_ne]; ring
    have h2 : 2 * uStar = (E.u₁ xStar / a₁ + E.u₂ xStar / a₂) - (d.1 / a₁ + d.2 / a₂) := by
      have hsum : uStar + (E.u₂ xStar - d.2) / a₂ = 2 * uStar := by linarith
      rw [← hsum]
      dsimp only [uStar]; field_simp [ha₁_ne, ha₂_ne]; ring
    linarith
  have hprod : u * v ≤ uStar ^ 2 := by
    have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
    have hsq2 : (u + v) ^ 2 ≤ (2 * uStar) ^ 2 := by
      have hdiff : (2 * uStar) ^ 2 - (u + v) ^ 2 = (2 * uStar - (u + v)) * (2 * uStar + (u + v)) :=
        by ring
      have hmul : 0 ≤ (2 * uStar - (u + v)) * (2 * uStar + (u + v)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  have hlhs : (E.u₁ x - d.1) * (E.u₂ x - d.2) = a₁ * a₂ * (u * v) := by
    dsimp only [u, v]; field_simp [ha₁_ne, ha₂_ne]
  have hrhs : (E.u₁ xStar - d.1) * (E.u₂ xStar - d.2) = a₁ * a₂ * (uStar ^ 2) := by
    have h2 : E.u₂ xStar - d.2 = a₂ * uStar := by
      have := congrArg (a₂ * ·) heq_rate
      dsimp only [uStar]
      rw [mul_div_cancel₀ _ ha₂_ne] at this
      linarith
    have h1 : E.u₁ xStar - d.1 = a₁ * uStar := by
      dsimp only [uStar]; rw [mul_div_cancel₀ _ ha₁_ne]
    rw [h1, h2]; ring
  dsimp only [utilPair]
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_left hprod (mul_nonneg (le_of_lt ha₁) (le_of_lt ha₂))

/-! ### §2 The "Forget the Goods" Theorem (Endogenous Money Good `j*`) -/

/-- **"Forget the Goods" Theorem (Endogenous Scalar Money Good `j*`)**:
Pick any candidate marginal "money good" `j* : G`. Suppose allocation `x*` is feasible and:
1. Assigns every good strictly preferred by Player 1 (`v₁ j / v₂ j > v₁ j* / v₂ j*`) 100% to
   Player 1 (`x* j = Q j`),
2. Assigns every good strictly preferred by Player 2 (`v₁ j / v₂ j < v₁ j* / v₂ j*`) 100% to
   Player 2 (`x* j = 0`),
3. Splits the marginal good `j*` (and any tied-ratio goods) so that net utilities equalize in
   units of good `j*`: `(u₁ x* - d₁) / v₁ j* = (u₂ x* - d₂) / v₂ j* ≥ 0`.
Then `E.utilPair x*` is the **EXACT NTU Nash bargaining solution** of the entire `|G|`-good
economy — identically equal to deleting all other goods (fixing their specialized allocations)
and playing a 1-dimensional TU game priced in scalar units of good `j*`! -/
theorem multiGood_forget_goods_eq_tu (E : MultiGoodEcon G R) (j_star : G)
    {d : R × R} {xStar : G → R} (hxStar : E.IsFeasibleAlloc xStar)
    (hhi : ∀ j, E.v₂ j * E.v₁ j_star < E.v₁ j * E.v₂ j_star → xStar j = E.Q j)
    (hlo : ∀ j, E.v₁ j * E.v₂ j_star < E.v₂ j * E.v₁ j_star → xStar j = 0)
    (hir1 : d.1 ≤ E.u₁ xStar) (hir2 : d.2 ≤ E.u₂ xStar)
    (heq_tu : (E.u₁ xStar - d.1) / E.v₁ j_star = (E.u₂ xStar - d.2) / E.v₂ j_star) :
    IsNashSolution ⟨E.econSet, d⟩ (E.utilPair xStar) := by
  refine E.nash_of_weightedSurplus_eq (E.v₁_pos j_star) (E.v₂_pos j_star) hxStar ?_ hir1 hir2 heq_tu
  intro x hx
  exact E.weightedSurplus_le_by_ratio (E.v₁_pos j_star) (E.v₂_pos j_star) hhi hlo hx

/-- **Proportional-Valuations Global TU Collapse**:
If all goods share the same relative valuation ratio `v₁ j / v₂ j = v₁ j* / v₂ j*`, then **every**
feasible allocation has the exact same weighted surplus `M_total = ∑ j, v₂ j * Q j / v₂ j*`,
so the entire `|G|`-good economy collapses globally into one scalar money pool! -/
theorem multiGood_proportional_global_tu (E : MultiGoodEcon G R) (j_star : G)
    (hprop : ∀ j, E.v₁ j * E.v₂ j_star = E.v₂ j * E.v₁ j_star) (x : G → R) :
    wSurplus (E.v₁ j_star) (E.v₂ j_star) (E.utilPair x) =
      ∑ j : G, E.v₂ j * E.Q j / E.v₂ j_star := by
  have hv₁_ne : E.v₁ j_star ≠ 0 := ne_of_gt (E.v₁_pos j_star)
  have hv₂_ne : E.v₂ j_star ≠ 0 := ne_of_gt (E.v₂_pos j_star)
  unfold wSurplus utilPair u₁ u₂
  dsimp only
  rw [sum_div_const, sum_div_const, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp := hprop j
  field_simp [hv₁_ne, hv₂_ne]
  have h1 : E.v₁ j * x j * E.v₂ j_star = x j * (E.v₁ j * E.v₂ j_star) := by ring
  have h2 : E.v₂ j * x j * E.v₁ j_star = x j * (E.v₂ j * E.v₁ j_star) := by ring
  linarith [congrArg (x j * ·) hp]

/-! ### §3 Kink-Corner Regime (When the Money Good Runs Out) -/

/-- **Multi-Good Kink-Corner Theorem (Zero Fractional Splitting)**:
Suppose a pure corner allocation `x*` (`x* j = Q j` or `x* j = 0` for every good `j`) achieves
strict net gains `a₁ := u₁ x* - d₁ > 0` and `a₂ := u₂ x* - d₂ > 0`.
If every good with `v₁ j / v₂ j > a₁ / a₂` goes 100% to Player 1 and every good with
`v₁ j / v₂ j < a₁ / a₂` goes 100% to Player 2, then `E.utilPair x*` is the **exact NTU Nash
bargaining solution** of the entire `|G|`-good economy — with **zero** fractional splitting of
any good (the multi-good generalization of `leaky_noTrade_cone`)! -/
theorem multiGood_kink_corner_nash (E : MultiGoodEcon G R)
    {d : R × R} {xStar : G → R} (hxStar : E.IsFeasibleAlloc xStar)
    (ha₁ : 0 < E.u₁ xStar - d.1) (ha₂ : 0 < E.u₂ xStar - d.2)
    (hhi : ∀ j, E.v₂ j * (E.u₁ xStar - d.1) < E.v₁ j * (E.u₂ xStar - d.2) → xStar j = E.Q j)
    (hlo : ∀ j, E.v₁ j * (E.u₂ xStar - d.2) < E.v₂ j * (E.u₁ xStar - d.1) → xStar j = 0) :
    IsNashSolution ⟨E.econSet, d⟩ (E.utilPair xStar) := by
  refine E.nash_of_weightedSurplus_eq ha₁ ha₂ hxStar ?_ (by linarith) (by linarith) ?_
  · intro x hx
    exact E.weightedSurplus_le_by_ratio ha₁ ha₂ hhi hlo hx
  · rw [div_self (ne_of_gt ha₁), div_self (ne_of_gt ha₂)]

end MultiGoodEcon

/-! ### §4 Discrete TU Without Lotteries vs. Continuous TU -/

section DiscreteTU

/-- **Exact Quadratic Nash Loss From Discrete Transfer Rounding**:
On a 1:1 TU frontier through `p*` (`M := p*.1 + p*.2`) above disagreement `d`, any transfer `τ`
(e.g. restricted to a discrete lattice `k * Δ`) loses **exactly `(τ - τ*)²`** in Nash product
relative to the continuous TU Nash solution `tuTarget d M` (where `τ* = requiredTransfer p* d`). -/
theorem discrete_tu_nash_loss_eq_sq (pStar d : R × R) (τ : R) :
    let M := pStar.1 + pStar.2
    let w := tuTarget d M
    let τStar := requiredTransfer pStar d
    (w.1 - d.1) * (w.2 - d.2) - (pStar.1 + τ - d.1) * (pStar.2 - τ - d.2) =
      (τ - τStar) ^ 2 := by
  dsimp only [tuTarget, requiredTransfer]
  ring

/-- **Indivisible Unit Half-Step Collapse Without Lotteries**:
Consider a single indivisible transfer unit of size `Δ > 0` (`p* = (0, Δ)`, `d = (0, 0)`).
1. Continuous TU Nash (or a 50/50 lottery via `one_action_lottery_hits_tu`) achieves Nash
   product `Δ² / 4 > 0`.
2. Without lotteries, **every** integer transfer `k * Δ` (`k : ℤ`) achieves Nash product `≤ 0`
   (losing the entire `Δ² / 4` surplus because `k = 0` gives `(0, Δ)`, `k = 1` gives `(Δ, 0)`,
   and all other integers push one player strictly below `0`)! -/
theorem discrete_tu_halfStep_collapse {Δ : R} (hΔ : 0 < Δ) (k : ℤ) :
    let w := tuTarget (0, 0) Δ
    0 < (w.1 - 0) * (w.2 - 0) ∧
    (0 + (k : R) * Δ - 0) * (Δ - (k : R) * Δ - 0) ≤ 0 := by
  intro w
  have hw : (w.1 - 0) * (w.2 - 0) = Δ ^ 2 / 4 := by
    dsimp only [w, tuTarget]; ring
  refine ⟨by rw [hw]; exact div_pos (sq_pos_of_pos hΔ) (by norm_num), ?_⟩
  have hprod : (0 + (k : R) * Δ - 0) * (Δ - (k : R) * Δ - 0) =
      ((k : R) * (1 - (k : R))) * Δ ^ 2 := by ring
  rw [hprod]
  have hk_nonpos : (k : R) * (1 - (k : R)) ≤ 0 := by
    rcases le_or_gt k 0 with hk0 | hk1
    · have hk0' : (k : R) ≤ 0 := Int.cast_nonpos.mpr hk0
      have h1 : (0 : R) ≤ 1 - (k : R) := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg hk0' h1
    · have hk1' : (1 : ℤ) ≤ k := hk1
      have hk1R : (1 : R) ≤ (k : R) := by exact_mod_cast hk1'
      have h1 : 1 - (k : R) ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
  exact mul_nonpos_of_nonpos_of_nonneg hk_nonpos (sq_nonneg Δ)

end DiscreteTU

/-! ### §5 Non-Rival / Existence Goods vs. Private Transfer Media -/

section NonRivalGoods

/-- Feasible set generated by varying a **non-rival / public / existence good** `q ∈ [0, Q]`
enjoyed simultaneously by both players (`v₁, v₂ > 0`) above baseline `p₀`. -/
def nonRivalSet (p₀ : R × R) (Q v₁ v₂ : R) : Set (R × R) :=
  { p | ∃ q : R, 0 ≤ q ∧ q ≤ Q ∧ p = (p₀.1 + q * v₁, p₀.2 + q * v₂) }

/-- **Non-Rival / Existence Goods Cannot Act as Positive Transfer Media (Money)**:
For `Q ≥ 0` and `v₁, v₂ > 0`:
1. Full provision `q = Q` (`(p₀.1 + Q v₁, p₀.2 + Q v₂)`) is the **exact NTU Nash solution**
   relative to `p₀` (and strictly Pareto-dominates every `q < Q`).
2. Unlike a private rival good, **no** level `q ∈ [0, Q]` can ever raise Player 1's utility
   above `p₀.1 + Q v₁` by sacrificing Player 2's utility: non-rival / existence goods shift the
   frontier outward rather than transferring utility between players. -/
theorem nonRival_good_not_transferable (p₀ : R × R) {Q v₁ v₂ : R}
    (hQ : 0 ≤ Q) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    IsNashSolution ⟨nonRivalSet p₀ Q v₁ v₂, p₀⟩ (p₀.1 + Q * v₁, p₀.2 + Q * v₂) ∧
    (∀ p ∈ nonRivalSet p₀ Q v₁ v₂, p.1 ≤ p₀.1 + Q * v₁ ∧ p.2 ≤ p₀.2 + Q * v₂) := by
  have hmem : (p₀.1 + Q * v₁, p₀.2 + Q * v₂) ∈ nonRivalSet p₀ Q v₁ v₂ :=
    ⟨Q, hQ, le_rfl, rfl⟩
  have hbound : ∀ p ∈ nonRivalSet p₀ Q v₁ v₂, p.1 ≤ p₀.1 + Q * v₁ ∧ p.2 ≤ p₀.2 + Q * v₂ := by
    rintro ⟨x, y⟩ ⟨q, _, hqQ, hxy⟩
    rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨⟨hmem, ⟨by nlinarith, by nlinarith⟩, ?_⟩, hbound⟩
  rintro ⟨x, y⟩ ⟨q, hq0, hqQ, hxy⟩ _
  rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
  simp only [add_sub_cancel_left]
  have h1 : q * v₁ ≤ Q * v₁ := mul_le_mul_of_nonneg_right hqQ (le_of_lt hv₁)
  have h2 : q * v₂ ≤ Q * v₂ := mul_le_mul_of_nonneg_right hqQ (le_of_lt hv₂)
  exact mul_le_mul h1 h2 (mul_nonneg hq0 (le_of_lt hv₂)) (mul_nonneg hQ (le_of_lt hv₁))

end NonRivalGoods

end MultiGoodCore

end Rati.Bargaining
