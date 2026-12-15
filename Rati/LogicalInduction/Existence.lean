/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Features
import Rati.Math.Sperner

/-!
# Constructive `ℝ`-Free Existence of a Logical Inductor over `ℚ`

This module closes the loop on `Rati.LogicalInduction.Construction` (`arXiv:1609.03543` §5) and
`Rati.LogicalInduction.Features`, proving **end-to-end existence of a `[0, 1]`-valued Logical
Inductor `P : Market Φ ℚ`** for any `EfficiencyClass Φ ℚ` and any finite-projection `WorldStream`
(in particular, **every** Boolean-valued deductive stream `eval : World → Φ → {0, 1}` and **every**
finite-world `[0, 1]`-valued stream) — 100% `ℝ`-free, replacing Brouwer's Fixed-Point Theorem with
our constructive finite rational-grid Sperner theorem (`Rati.Math.Sperner.approx_brouwer_cube_rat`)!

## Main Results

1. **§1 Structural `ℚ`-Lipschitz Continuity & Finite Claim Support (`ExpressibleFeature`,
   `DayStrategy`)**:
   * `ExpressibleFeature.lip` & `ExpressibleFeature.abs_eval_sub_le`: Every expressible valuation
     feature has an explicit structural `ℚ`-Lipschitz constant on `[0, 1]`-valued markets
     (with `.safeInv` being 1-Lipschitz since `max 1 · ≥ 1`).
   * `DayStrategy.tradedClaims`, `DayStrategy.dayClaims`, `DayStrategy.lip`,
     `DayStrategy.abs_toPortfolio_sub_le`, and `DayStrategy.abs_profit_sub_le`.
2. **§2 Approximate Fixed-Point `MarketMaker` (`approx_fixedPoint_profit_le`,
   `exists_marketMaker_day`)**:
   * Generalizes `Construction.fixedPoint_nonpos_profit` from exact `0` to arbitrary tolerance
     `γ ≥ 0`: `|max 0 (min 1 (V φ + port φ)) - V φ| ≤ γ` on `S` implies
     `portfolioProfit ≤ S.card * max 1 B * γ` in every `[0, 1]`-valued world.
   * Combines with `Rati.Math.Sperner.approx_brouwer_cube_rat` to produce a `[0, 1]`-valued day-`n`
     price vector `V* : Φ → ℚ` achieving `portfolioProfit ≤ ε` in every `[0, 1]`-valued world!
3. **§3 Explicit Lipschitz `Budgeter` & `FiniteProjectionStream` (`lem:budgeter`)**:
   * `FiniteProjectionStream W eval`: finite day-`n` projection of plausible worlds onto any finite
     claim support `S : Finset Φ`, with automatic instances for **all Boolean-valued worlds**
     (`FiniteProjectionStream.ofBoolean`) and **all finite-world streams**
     (`FiniteProjectionStream.ofFiniteWorld`).
   * `budgeterPort`: exact `arXiv:1609.03543` §5.2 continuous budgeter, proved both
     **`IsBudgeted`** (`budgeter_isBudgeted`) and **explicitly `ℚ`-Lipschitz** in today's price
     vector `V` (`budgeterPort_lipschitz`).
4. **§4 End-to-End `ℝ`-Free Existence of `LIA` over `ℚ`**:
   * **`lia_exists_over_rat`**: For any `[DecidableEq Φ]`, any `FiniteProjectionStream W eval`
     with `[0, 1]`-valued worlds, and any `EfficiencyClass Φ ℚ`, there exists a `[0, 1]`-valued
     `P : Market Φ ℚ` satisfying `IsLogicalInductorStream W eval (E.toTraderClass P) P`!
   * **`lia_exists_boolean_worlds`** & **`lia_exists_finite_worlds`**: direct corollaries for
     arbitrary Boolean-valued (`{0, 1}`) and finite-world `[0, 1]`-valued `WorldStream`s!
-/

namespace Rati.LogicalInduction.Existence

open scoped BigOperators
open Rati.LogicalInduction Rati.LogicalInduction.Construction Rati.Math Rati.Math.Sperner

/-! ## §1 Structural `ℚ`-Lipschitz Continuity & Finite Claim Support -/

section StructuralLipschitz

variable {Φ : Type*}

/-- Elementary 1-Lipschitz inequality for `max`: `|max a b - max c d| ≤ max |a - c| |b - d|`. -/
theorem abs_max_sub_max_le (a b c d : ℚ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  have hac := abs_le.mp (le_refl |a - c|)
  have hbd := abs_le.mp (le_refl |b - d|)
  have hm1 : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
  have hm2 : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
  rw [abs_le]
  constructor
  · have h1 : c ≤ max a b + max |a - c| |b - d| := by linarith [le_max_left a b]
    have h2 : d ≤ max a b + max |a - c| |b - d| := by linarith [le_max_right a b]
    have h3 : max c d ≤ max a b + max |a - c| |b - d| := max_le h1 h2
    linarith
  · have h1 : a ≤ max c d + max |a - c| |b - d| := by linarith [le_max_left c d]
    have h2 : b ≤ max c d + max |a - c| |b - d| := by linarith [le_max_right c d]
    have h3 : max a b ≤ max c d + max |a - c| |b - d| := max_le h1 h2
    linarith

/-- Elementary 1-Lipschitz inequality for `min`: `|min a b - min c d| ≤ max |a - c| |b - d|`. -/
theorem abs_min_sub_min_le (a b c d : ℚ) :
    |min a b - min c d| ≤ max |a - c| |b - d| := by
  have hac := abs_le.mp (le_refl |a - c|)
  have hbd := abs_le.mp (le_refl |b - d|)
  have hm1 : |a - c| ≤ max |a - c| |b - d| := le_max_left _ _
  have hm2 : |b - d| ≤ max |a - c| |b - d| := le_max_right _ _
  rw [abs_le]
  constructor
  · have h1 : min c d - max |a - c| |b - d| ≤ a := by linarith [min_le_left c d]
    have h2 : min c d - max |a - c| |b - d| ≤ b := by linarith [min_le_right c d]
    have h3 : min c d - max |a - c| |b - d| ≤ min a b := le_min h1 h2
    linarith
  · have h1 : min a b - max |a - c| |b - d| ≤ c := by linarith [min_le_left a b]
    have h2 : min a b - max |a - c| |b - d| ≤ d := by linarith [min_le_right a b]
    have h3 : min a b - max |a - c| |b - d| ≤ min c d := le_min h1 h2
    linarith

/-- Clamping `x ↦ max 0 (min 1 x)` is 1-Lipschitz! -/
theorem abs_clamp01_sub_le (x y : ℚ) :
    |max (0 : ℚ) (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  have h1 : |min (1 : ℚ) x - min 1 y| ≤ |x - y| := by
    calc |min (1 : ℚ) x - min 1 y|
        ≤ max |(1 : ℚ) - 1| |x - y| := abs_min_sub_min_le 1 x 1 y
      _ = |x - y| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))]
  calc |max (0 : ℚ) (min 1 x) - max 0 (min 1 y)|
      ≤ max |(0 : ℚ) - 0| |min 1 x - min 1 y| := abs_max_sub_max_le 0 (min 1 x) 0 (min 1 y)
    _ = |min 1 x - min 1 y| := by
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min (1 : ℚ) x - min 1 y))]
    _ ≤ |x - y| := h1

/-- Safe reciprocation `x ↦ 1 / max 1 x` is 1-Lipschitz everywhere on `ℚ`! -/
theorem abs_safeInv_sub_le (x y : ℚ) :
    |1 / max (1 : ℚ) x - 1 / max 1 y| ≤ |x - y| := by
  set a := max (1 : ℚ) x
  set b := max (1 : ℚ) y
  have ha : 1 ≤ a := le_max_left 1 x
  have hb : 1 ≤ b := le_max_left 1 y
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hbp : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hab : 1 ≤ a * b := by nlinarith
  have heq : 1 / a - 1 / b = (b - a) / (a * b) := by
    field_simp [ne_of_gt hap, ne_of_gt hbp]
  rw [heq, abs_div, abs_of_pos (mul_pos hap hbp)]
  have hdiv : |b - a| / (a * b) ≤ |b - a| := by
    rw [div_le_iff₀ (mul_pos hap hbp)]
    have hnn := abs_nonneg (b - a)
    nlinarith
  have hmax : |b - a| ≤ |x - y| := by
    rw [abs_sub_comm]
    calc |a - b| ≤ max |(1 : ℚ) - 1| |x - y| := abs_max_sub_max_le 1 x 1 y
      _ = |x - y| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))]
  exact le_trans hdiv hmax

/-- Finite `inf'` is 1-Lipschitz in `ℓ_∞`: `|inf' f - inf' g| ≤ δ` whenever
`∀ x ∈ s, |f x - g x| ≤ δ`. -/
theorem abs_inf'_sub_inf'_le {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℚ) {δ : ℚ} (hδ : ∀ x ∈ s, |f x - g x| ≤ δ) :
    |s.inf' hs f - s.inf' hs g| ≤ δ := by
  rw [abs_le]
  constructor
  · obtain ⟨x, hx, hgx⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hgx]
    have h1 := Finset.inf'_le g hx
    have h2 := (abs_le.mp (hδ x hx)).1
    linarith
  · obtain ⟨x, hx, hgx⟩ := Finset.exists_mem_eq_inf' hs g
    rw [hgx]
    have h1 := Finset.inf'_le f hx
    have h2 := (abs_le.mp (hδ x hx)).2
    linarith

/-- Structural `ℚ`-Lipschitz constant of an `ExpressibleFeature Φ ℚ` on `[0, 1]`-valued markets. -/
def _root_.Rati.LogicalInduction.ExpressibleFeature.lip : ExpressibleFeature Φ ℚ → ℚ
  | .const _ => 0
  | .price _ _ => 1
  | .add f g => f.lip + g.lip
  | .mul f g => f.bound * g.lip + g.bound * f.lip
  | .max f g => max f.lip g.lip
  | .safeInv f => f.lip

theorem _root_.Rati.LogicalInduction.ExpressibleFeature.lip_nonneg (f : ExpressibleFeature Φ ℚ) :
    0 ≤ f.lip := by
  induction f with
  | const _ => exact le_rfl
  | price _ _ => exact zero_le_one
  | add f g ihf ihg => exact add_nonneg ihf ihg
  | mul f g ihf ihg =>
    exact add_nonneg (mul_nonneg f.bound_nonneg ihg) (mul_nonneg g.bound_nonneg ihf)
  | max f g ihf _ => exact le_trans ihf (le_max_left _ _)
  | safeInv f ihf => exact ihf

/-- Finite set of claims queried on day `n` by an `ExpressibleFeature`. -/
def _root_.Rati.LogicalInduction.ExpressibleFeature.dayClaims [DecidableEq Φ] (n : ℕ) :
    ExpressibleFeature Φ ℚ → Finset Φ
  | .const _ => ∅
  | .price d φ => if d = n then {φ} else ∅
  | .add f g => f.dayClaims n ∪ g.dayClaims n
  | .mul f g => f.dayClaims n ∪ g.dayClaims n
  | .max f g => f.dayClaims n ∪ g.dayClaims n
  | .safeInv f => f.dayClaims n

/-- **Structural Lipschitz Theorem for `ExpressibleFeature`**:
If `P` and `Q` are `[0, 1]`-valued markets agreeing on days `< n` and within `δ ≥ 0` on day `n`
for every claim in `f.dayClaims n` (with `f.rank ≤ n`), then `|f.eval P - f.eval Q| ≤ f.lip * δ`! -/
theorem _root_.Rati.LogicalInduction.ExpressibleFeature.abs_eval_sub_le [DecidableEq Φ]
    (f : ExpressibleFeature Φ ℚ) (n : ℕ) {P Q : Market Φ ℚ}
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (hQ : ∀ d φ, 0 ≤ Q d φ ∧ Q d φ ≤ 1)
    (hrank : f.rank ≤ n)
    (hpast : ∀ d < n, P d = Q d)
    {δ : ℚ} (hδ0 : 0 ≤ δ) (hday : ∀ φ ∈ f.dayClaims n, |P n φ - Q n φ| ≤ δ) :
    |f.eval P - f.eval Q| ≤ f.lip * δ := by
  induction f with
  | const c => simp [ExpressibleFeature.eval, ExpressibleFeature.lip]
  | price d φ =>
    simp only [ExpressibleFeature.eval, ExpressibleFeature.lip, one_mul]
    by_cases hdn : d = n
    · subst hdn
      exact hday φ (by simp [ExpressibleFeature.dayClaims])
    · have hlt : d < n := lt_of_le_of_ne hrank hdn
      rw [congrFun (hpast d hlt) φ, sub_self, abs_zero]
      exact hδ0
  | add f g ihf ihg =>
    simp only [ExpressibleFeature.rank, max_le_iff] at hrank
    have hf := ihf hrank.1 fun φ hφ => hday φ (Finset.mem_union_left _ hφ)
    have hg := ihg hrank.2 fun φ hφ => hday φ (Finset.mem_union_right _ hφ)
    simp only [ExpressibleFeature.eval, ExpressibleFeature.lip]
    have hsplit : (f.eval P + g.eval P) - (f.eval Q + g.eval Q) =
        (f.eval P - f.eval Q) + (g.eval P - g.eval Q) := by ring
    rw [hsplit]
    calc |(f.eval P - f.eval Q) + (g.eval P - g.eval Q)|
        ≤ |f.eval P - f.eval Q| + |g.eval P - g.eval Q| := abs_add_le _ _
      _ ≤ f.lip * δ + g.lip * δ := add_le_add hf hg
      _ = (f.lip + g.lip) * δ := by ring
  | mul f g ihf ihg =>
    simp only [ExpressibleFeature.rank, max_le_iff] at hrank
    have hf := ihf hrank.1 fun φ hφ => hday φ (Finset.mem_union_left _ hφ)
    have hg := ihg hrank.2 fun φ hφ => hday φ (Finset.mem_union_right _ hφ)
    have hbf := f.abs_eval_le_bound hP
    have hbg := g.abs_eval_le_bound hQ
    simp only [ExpressibleFeature.eval, ExpressibleFeature.lip]
    have hsplit : f.eval P * g.eval P - f.eval Q * g.eval Q =
        f.eval P * (g.eval P - g.eval Q) + (f.eval P - f.eval Q) * g.eval Q := by ring
    rw [hsplit]
    calc |f.eval P * (g.eval P - g.eval Q) + (f.eval P - f.eval Q) * g.eval Q|
        ≤ |f.eval P * (g.eval P - g.eval Q)| + |(f.eval P - f.eval Q) * g.eval Q| := abs_add_le _ _
      _ = |f.eval P| * |g.eval P - g.eval Q| + |f.eval P - f.eval Q| * |g.eval Q| := by
          rw [abs_mul, abs_mul]
      _ ≤ f.bound * (g.lip * δ) + (f.lip * δ) * g.bound :=
          add_le_add
            (mul_le_mul hbf hg (abs_nonneg _) f.bound_nonneg)
            (mul_le_mul hf hbg (abs_nonneg _) (mul_nonneg f.lip_nonneg hδ0))
      _ = (f.bound * g.lip + g.bound * f.lip) * δ := by ring
  | max f g ihf ihg =>
    simp only [ExpressibleFeature.rank, max_le_iff] at hrank
    have hf := ihf hrank.1 fun φ hφ => hday φ (Finset.mem_union_left _ hφ)
    have hg := ihg hrank.2 fun φ hφ => hday φ (Finset.mem_union_right _ hφ)
    simp only [ExpressibleFeature.eval, ExpressibleFeature.lip]
    calc |max (f.eval P) (g.eval P) - max (f.eval Q) (g.eval Q)|
        ≤ max |f.eval P - f.eval Q| |g.eval P - g.eval Q| := abs_max_sub_max_le ..
      _ ≤ max (f.lip * δ) (g.lip * δ) := max_le_max hf hg
      _ ≤ max f.lip g.lip * δ :=
          max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0)
  | safeInv f ihf =>
    have hf := ihf hrank hday
    simp only [ExpressibleFeature.eval, ExpressibleFeature.lip]
    exact le_trans (abs_safeInv_sub_le (f.eval P) (f.eval Q)) hf

/-- Finite set of claims traded by a `DayStrategy`. -/
def _root_.Rati.LogicalInduction.DayStrategy.tradedClaims [DecidableEq Φ]
    (s : DayStrategy Φ ℚ) : Finset Φ :=
  (s.orders.map Prod.fst).toFinset

/-- Finite set of all claims touched on day `n` by a `DayStrategy` (traded + queried). -/
def _root_.Rati.LogicalInduction.DayStrategy.dayClaims [DecidableEq Φ] (n : ℕ)
    (s : DayStrategy Φ ℚ) : Finset Φ :=
  s.tradedClaims ∪ s.orders.foldr (fun p acc => p.2.dayClaims n ∪ acc) ∅

/-- Structural `ℓ_1` Lipschitz constant of a `DayStrategy`. -/
def _root_.Rati.LogicalInduction.DayStrategy.lip (s : DayStrategy Φ ℚ) : ℚ :=
  s.orders.foldr (fun p acc => p.2.lip + acc) 0

theorem _root_.Rati.LogicalInduction.DayStrategy.lip_nonneg (s : DayStrategy Φ ℚ) :
    0 ≤ s.lip := by
  rcases s with ⟨orders⟩
  unfold DayStrategy.lip
  induction orders with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg p.2.lip_nonneg ih

/-- Every claim in the support of `s.toPortfolio P` lies in `s.tradedClaims`. -/
theorem _root_.Rati.LogicalInduction.DayStrategy.toPortfolio_support_subset [DecidableEq Φ]
    (s : DayStrategy Φ ℚ) (P : Market Φ ℚ) :
    (s.toPortfolio P).support ⊆ s.tradedClaims := by
  rcases s with ⟨orders⟩
  unfold DayStrategy.toPortfolio DayStrategy.tradedClaims
  induction orders with
  | nil => simp
  | cons p ps ih =>
    intro φ hφ
    simp only [List.foldr_cons] at hφ
    have hadd := Finsupp.support_add hφ
    simp only [Finset.mem_union] at hadd
    simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
    rcases hadd with h1 | h2
    · left
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    · right
      exact ih h2

/-- Pointwise bound on every coordinate of `s.toPortfolio P` on `[0, 1]`-markets. -/
theorem _root_.Rati.LogicalInduction.DayStrategy.abs_toPortfolio_le_l1Bound
    (s : DayStrategy Φ ℚ) {P : Market Φ ℚ}
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) (φ : Φ) :
    |s.toPortfolio P φ| ≤ s.l1Bound := by
  rcases s with ⟨orders⟩
  unfold DayStrategy.toPortfolio DayStrategy.l1Bound
  induction orders with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, Finsupp.coe_add, Pi.add_apply]
    have h1 : |Finsupp.single p.1 (p.2.eval P) φ| ≤ p.2.bound := by
      by_cases hφ : p.1 = φ
      · subst hφ; simp [p.2.abs_eval_le_bound hP]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hφ), p.2.bound_nonneg]
    exact (abs_add_le _ _).trans (add_le_add h1 ih)

/-- Pointwise Lipschitz bound on `s.toPortfolio P φ` as day-`n` prices vary! -/
theorem _root_.Rati.LogicalInduction.DayStrategy.abs_toPortfolio_sub_le [DecidableEq Φ]
    (s : DayStrategy Φ ℚ) (n : ℕ) {P Q : Market Φ ℚ}
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (hQ : ∀ d φ, 0 ≤ Q d φ ∧ Q d φ ≤ 1)
    (hrank : s.rank ≤ n)
    (hpast : ∀ d < n, P d = Q d)
    {δ : ℚ} (hδ0 : 0 ≤ δ) (hday : ∀ φ ∈ s.dayClaims n, |P n φ - Q n φ| ≤ δ) (φ : Φ) :
    |s.toPortfolio P φ - s.toPortfolio Q φ| ≤ s.lip * δ := by
  rcases s with ⟨orders⟩
  unfold DayStrategy.toPortfolio DayStrategy.lip
  unfold DayStrategy.rank at hrank
  unfold DayStrategy.dayClaims DayStrategy.tradedClaims at hday
  induction orders with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, max_le_iff] at hrank
    simp only [List.foldr_cons, Finsupp.coe_add, Pi.add_apply]
    have hday_p : ∀ ψ ∈ p.2.dayClaims n, |P n ψ - Q n ψ| ≤ δ := fun ψ hψ =>
      hday ψ (Finset.mem_union_right _ (Finset.mem_union_left _ hψ))
    have hday_ps : ∀ ψ ∈ (ps.map Prod.fst).toFinset ∪
        ps.foldr (fun q acc => q.2.dayClaims n ∪ acc) ∅, |P n ψ - Q n ψ| ≤ δ := by
      intro ψ hψ
      rcases Finset.mem_union.mp hψ with h1 | h2
      · exact hday ψ (Finset.mem_union_left _ (by simp [List.map_cons, List.toFinset_cons, h1]))
      · exact hday ψ (Finset.mem_union_right _ (Finset.mem_union_right _ h2))
    have h1 : |Finsupp.single p.1 (p.2.eval P) φ - Finsupp.single p.1 (p.2.eval Q) φ| ≤
        p.2.lip * δ := by
      by_cases hφ : p.1 = φ
      · subst hφ
        simp only [Finsupp.single_eq_same]
        exact p.2.abs_eval_sub_le n hP hQ hrank.1 hpast hδ0 hday_p
      · simp only [Finsupp.single_eq_of_ne (Ne.symm hφ), sub_self, abs_zero]
        exact mul_nonneg p.2.lip_nonneg hδ0
    have h2 := ih hrank.2 hday_ps
    set tailP : Portfolio Φ ℚ :=
      List.foldr (fun (q : Φ × ExpressibleFeature Φ ℚ) acc =>
        Finsupp.single q.1 (q.2.eval P) + acc) 0 ps
    set tailQ : Portfolio Φ ℚ :=
      List.foldr (fun (q : Φ × ExpressibleFeature Φ ℚ) acc =>
        Finsupp.single q.1 (q.2.eval Q) + acc) 0 ps
    have hsplit : (Finsupp.single p.1 (p.2.eval P) φ + tailP φ) -
        (Finsupp.single p.1 (p.2.eval Q) φ + tailQ φ) =
        (Finsupp.single p.1 (p.2.eval P) φ - Finsupp.single p.1 (p.2.eval Q) φ) +
        (tailP φ - tailQ φ) := by ring
    rw [hsplit]
    calc _ ≤ |Finsupp.single p.1 (p.2.eval P) φ - Finsupp.single p.1 (p.2.eval Q) φ| +
              |tailP φ - tailQ φ| := abs_add_le _ _
      _ ≤ p.2.lip * δ + (List.foldr (fun q acc => q.2.lip + acc) 0 ps) * δ := add_le_add h1 h2
      _ = (p.2.lip + List.foldr (fun q acc => q.2.lip + acc) 0 ps) * δ := by ring

/-- **Profit Lipschitz Bound for `DayStrategy`**:
For any `[0, 1]`-valued world valuation `v : Φ → ℚ`, the day-`n` profit of `s` is
`(s.lip + s.l1Bound)`-Lipschitz in today's prices on `s.dayClaims n`! -/
theorem _root_.Rati.LogicalInduction.DayStrategy.abs_profit_sub_le [DecidableEq Φ]
    (s : DayStrategy Φ ℚ) (n : ℕ) {P Q : Market Φ ℚ} (v : Φ → ℚ)
    (hv : ∀ φ, 0 ≤ v φ ∧ v φ ≤ 1)
    (hP : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1)
    (hQ : ∀ d φ, 0 ≤ Q d φ ∧ Q d φ ≤ 1)
    (hrank : s.rank ≤ n)
    (hpast : ∀ d < n, P d = Q d)
    {δ : ℚ} (hδ0 : 0 ≤ δ) (hday : ∀ φ ∈ s.dayClaims n, |P n φ - Q n φ| ≤ δ) :
    |portfolioProfit P (fun _ : Unit => v) (s.toPortfolio P) () n -
      portfolioProfit Q (fun _ : Unit => v) (s.toPortfolio Q) () n| ≤
      (s.lip + s.l1Bound) * δ := by
  rcases s with ⟨orders⟩
  unfold DayStrategy.toPortfolio DayStrategy.lip DayStrategy.l1Bound
  unfold DayStrategy.rank at hrank
  unfold DayStrategy.dayClaims DayStrategy.tradedClaims at hday
  induction orders with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldr_cons, max_le_iff] at hrank
    simp only [List.foldr_cons, portfolioProfit_add, portfolioProfit_single]
    have hday_p : ∀ ψ ∈ p.2.dayClaims n, |P n ψ - Q n ψ| ≤ δ := fun ψ hψ =>
      hday ψ (Finset.mem_union_right _ (Finset.mem_union_left _ hψ))
    have hday_p1 : |P n p.1 - Q n p.1| ≤ δ :=
      hday p.1 (Finset.mem_union_left _ (by simp [List.map_cons, List.toFinset_cons]))
    have hday_ps : ∀ ψ ∈ (ps.map Prod.fst).toFinset ∪
        ps.foldr (fun q acc => q.2.dayClaims n ∪ acc) ∅, |P n ψ - Q n ψ| ≤ δ := by
      intro ψ hψ
      rcases Finset.mem_union.mp hψ with h1 | h2
      · exact hday ψ (Finset.mem_union_left _ (by simp [List.map_cons, List.toFinset_cons, h1]))
      · exact hday ψ (Finset.mem_union_right _ (Finset.mem_union_right _ h2))
    have h1 : |p.2.eval P * (v p.1 - P n p.1) - p.2.eval Q * (v p.1 - Q n p.1)| ≤
        (p.2.lip + p.2.bound) * δ := by
      have hsplit : p.2.eval P * (v p.1 - P n p.1) - p.2.eval Q * (v p.1 - Q n p.1) =
          (p.2.eval P - p.2.eval Q) * (v p.1 - P n p.1) +
          p.2.eval Q * (Q n p.1 - P n p.1) := by ring
      rw [hsplit]
      have hvp : |v p.1 - P n p.1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hv p.1).1, (hv p.1).2, (hP n p.1).1, (hP n p.1).2]
      have hqp : |Q n p.1 - P n p.1| ≤ δ := by rw [abs_sub_comm]; exact hday_p1
      calc |(p.2.eval P - p.2.eval Q) * (v p.1 - P n p.1) + p.2.eval Q * (Q n p.1 - P n p.1)|
          ≤ |(p.2.eval P - p.2.eval Q) * (v p.1 - P n p.1)| +
            |p.2.eval Q * (Q n p.1 - P n p.1)| := abs_add_le _ _
        _ = |p.2.eval P - p.2.eval Q| * |v p.1 - P n p.1| +
            |p.2.eval Q| * |Q n p.1 - P n p.1| := by rw [abs_mul, abs_mul]
        _ ≤ (p.2.lip * δ) * 1 + p.2.bound * δ :=
            add_le_add
              (mul_le_mul (p.2.abs_eval_sub_le n hP hQ hrank.1 hpast hδ0 hday_p)
                hvp (abs_nonneg _) (mul_nonneg p.2.lip_nonneg hδ0))
              (mul_le_mul (p.2.abs_eval_le_bound hQ) hqp (abs_nonneg _) p.2.bound_nonneg)
        _ = (p.2.lip + p.2.bound) * δ := by ring
    have h2 := ih hrank.2 hday_ps
    have hsplit :
        (p.2.eval P * (v p.1 - P n p.1) +
          portfolioProfit P (fun _ : Unit => v)
            (List.foldr (fun q acc => Finsupp.single q.1 (q.2.eval P) + acc) 0 ps) () n) -
        (p.2.eval Q * (v p.1 - Q n p.1) +
          portfolioProfit Q (fun _ : Unit => v)
            (List.foldr (fun q acc => Finsupp.single q.1 (q.2.eval Q) + acc) 0 ps) () n) =
        (p.2.eval P * (v p.1 - P n p.1) - p.2.eval Q * (v p.1 - Q n p.1)) +
        (portfolioProfit P (fun _ : Unit => v)
            (List.foldr (fun q acc => Finsupp.single q.1 (q.2.eval P) + acc) 0 ps) () n -
          portfolioProfit Q (fun _ : Unit => v)
            (List.foldr (fun q acc => Finsupp.single q.1 (q.2.eval Q) + acc) 0 ps) () n) := by
      ring
    rw [hsplit]
    calc _ ≤ |p.2.eval P * (v p.1 - P n p.1) - p.2.eval Q * (v p.1 - Q n p.1)| +
              |portfolioProfit P (fun _ : Unit => v)
                  (List.foldr (fun q acc => Finsupp.single q.1 (q.2.eval P) + acc) 0 ps) () n -
                portfolioProfit Q (fun _ : Unit => v)
                  (List.foldr (fun q acc => Finsupp.single q.1 (q.2.eval Q) + acc) 0 ps) () n| :=
            abs_add_le _ _
      _ ≤ (p.2.lip + p.2.bound) * δ +
            (List.foldr (fun q acc => q.2.lip + acc) 0 ps +
              List.foldr (fun q acc => q.2.bound + acc) 0 ps) * δ := add_le_add h1 h2
      _ = (p.2.lip + List.foldr (fun q acc => q.2.lip + acc) 0 ps +
            (p.2.bound + List.foldr (fun q acc => q.2.bound + acc) 0 ps)) * δ := by ring

end StructuralLipschitz

/-! ## §2 Approximate Fixed-Point `MarketMaker` Lemma (via `Rati.Math.Sperner`) -/

section ApproxMarketMaker

variable {Φ World : Type*}

/-- **Approximate Fixed-Point Lemma (Generalizing `fixedPoint_nonpos_profit`)**:
If `V : Φ → ℚ` is `[0, 1]`-valued, `port` is supported on `S : Finset Φ` with `|port φ| ≤ B`,
and `|max 0 (min 1 (V φ + port φ)) - V φ| ≤ γ` for all `φ ∈ S` (`γ ≥ 0`), then in EVERY
`[0, 1]`-valued world `w`, `port` earns at most `S.card * max 1 B * γ`! -/
theorem approx_fixedPoint_profit_le (eval : World → Φ → ℚ)
    (V : Φ → ℚ) (port : Portfolio Φ ℚ) (S : Finset Φ) (B γ : ℚ) (w : World) (n : ℕ)
    (hV : ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1)
    (hsupp : port.support ⊆ S)
    (hB : ∀ φ ∈ S, |port φ| ≤ B)
    (hγ : 0 ≤ γ)
    (hfix : ∀ φ ∈ S, |max (0 : ℚ) (min 1 (V φ + port φ)) - V φ| ≤ γ)
    (hw : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    portfolioProfit (fun _ => V) eval port w n ≤ (S.card : ℚ) * max 1 B * γ := by
  classical
  have hM1 : (1 : ℚ) ≤ max 1 B := le_max_left 1 B
  have hMB : B ≤ max 1 B := le_max_right 1 B
  have hM0 : (0 : ℚ) ≤ max 1 B := le_trans zero_le_one hM1
  have hsum_eq : portfolioProfit (fun _ => V) eval port w n =
      ∑ φ ∈ S, port φ * (eval w φ - V φ) := by
    unfold portfolioProfit Finsupp.sum
    refine Finset.sum_subset hsupp fun φ _ hnot => ?_
    have hz : port φ = 0 := Finsupp.notMem_support_iff.mp hnot
    simp [hz]
  rw [hsum_eq]
  have hterm : ∀ φ ∈ S, port φ * (eval w φ - V φ) ≤ max 1 B * γ := by
    intro φ hφ
    have hVφ := hV φ
    have hwφ := hw φ
    have hfixφ := abs_le.mp (hfix φ hφ)
    have hBφ := abs_le.mp (hB φ hφ)
    rcases lt_trichotomy (port φ) 0 with hneg | hzero | hpos
    · -- Selling (`port φ < 0`):
      have hmin : min (1 : ℚ) (V φ + port φ) = V φ + port φ :=
        min_eq_right (by linarith)
      rw [hmin] at hfixφ
      rcases le_total 0 (V φ + port φ) with hge0 | hle0
      · rw [max_eq_right hge0] at hfixφ
        -- `-port φ ≤ γ`, `V φ - eval w φ ≤ 1`.
        have h1 : -port φ ≤ γ := by linarith [hfixφ.1]
        have h2 : V φ - eval w φ ≤ 1 := by linarith
        have h3 : 0 ≤ -port φ := by linarith
        nlinarith
      · rw [max_eq_left hle0] at hfixφ
        -- `V φ ≤ γ`, `V φ - eval w φ ≤ V φ ≤ γ`, `-port φ ≤ B ≤ max 1 B`.
        have h1 : V φ ≤ γ := by linarith [hfixφ.1]
        have h2 : V φ - eval w φ ≤ γ := by linarith
        have h3 : 0 ≤ -port φ := by linarith
        have h4 : -port φ ≤ max 1 B := by linarith [hBφ.1]
        nlinarith
    · rw [hzero, zero_mul]
      exact mul_nonneg hM0 hγ
    · -- Buying (`port φ > 0`):
      have hmax : max (0 : ℚ) (min 1 (V φ + port φ)) = min 1 (V φ + port φ) :=
        max_eq_right (le_min zero_le_one (by linarith))
      rw [hmax] at hfixφ
      rcases le_total (V φ + port φ) 1 with hle1 | hge1
      · rw [min_eq_right hle1] at hfixφ
        -- `port φ ≤ γ`, `eval w φ - V φ ≤ 1`.
        have h1 : port φ ≤ γ := by linarith [hfixφ.2]
        have h2 : eval w φ - V φ ≤ 1 := by linarith
        nlinarith
      · rw [min_eq_left hge1] at hfixφ
        -- `1 - V φ ≤ γ`, `eval w φ - V φ ≤ 1 - V φ ≤ γ`, `port φ ≤ B ≤ max 1 B`.
        have h1 : 1 - V φ ≤ γ := by linarith [hfixφ.2]
        have h2 : eval w φ - V φ ≤ γ := by linarith
        have h3 : port φ ≤ max 1 B := by linarith [hBφ.2]
        nlinarith
  calc ∑ φ ∈ S, port φ * (eval w φ - V φ)
      ≤ ∑ _φ ∈ S, (max 1 B * γ) := Finset.sum_le_sum hterm
    _ = (S.card : ℚ) * max 1 B * γ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Constructive Single-Day `MarketMaker` Existence Theorem (100% `ℝ`-Free via Sperner)**:
For ANY finite claim support `S : Finset Φ`, ANY bounded `L`-Lipschitz portfolio function
`F : (Φ → ℚ) → Portfolio Φ ℚ` supported on `S`, and ANY rational tolerance `ε > 0`,
there exists a `[0, 1]`-valued day-`n` price vector `V* : Φ → ℚ` such that `F V*` earns at most `ε`
in **EVERY** `[0, 1]`-valued world! -/
theorem exists_marketMaker_day (eval : World → Φ → ℚ)
    (S : Finset Φ) (F : (Φ → ℚ) → Portfolio Φ ℚ)
    (B L : ℚ) (hL : 0 ≤ L)
    (hsupp : ∀ V, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → (F V).support ⊆ S)
    (hbound : ∀ V, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) → ∀ φ ∈ S, |F V φ| ≤ B)
    (hlip : ∀ V₁ V₂, (∀ φ, 0 ≤ V₁ φ ∧ V₁ φ ≤ 1) → (∀ φ, 0 ≤ V₂ φ ∧ V₂ φ ≤ 1) →
      ∀ δ : ℚ, 0 ≤ δ → (∀ φ ∈ S, |V₁ φ - V₂ φ| ≤ δ) → ∀ φ ∈ S, |F V₁ φ - F V₂ φ| ≤ L * δ)
    (ε : ℚ) (hε : 0 < ε) (n : ℕ) :
    ∃ V : Φ → ℚ, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) ∧
      ∀ w : World, (∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) →
        portfolioProfit (fun _ => V) eval (F V) w n ≤ ε := by
  classical
  let d := S.card
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let lift : (Fin d → ℚ) → (Φ → ℚ) := fun x φ =>
    if h : φ ∈ S then x (e.symm ⟨φ, h⟩) else 0
  have hlift_01 : ∀ x : Fin d → ℚ, InCube x → ∀ φ, 0 ≤ lift x φ ∧ lift x φ ≤ 1 := by
    intro x hx φ
    unfold lift
    split_ifs with h
    · exact hx _
    · exact ⟨le_rfl, zero_le_one⟩
  let H : (Fin d → ℚ) → (Fin d → ℚ) := fun x i =>
    max 0 (min 1 (x i + F (lift x) (e i).1))
  have hH_map : ∀ x, InCube x → InCube (H x) := fun x _ i =>
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hH_lip : ∀ x₁ x₂, InCube x₁ → InCube x₂ → ∀ δ : ℚ,
      (∀ i, |x₁ i - x₂ i| ≤ δ) → ∀ i, |H x₁ i - H x₂ i| ≤ (1 + L) * δ := by
    intro x₁ x₂ hx₁ hx₂ δ hδ i
    have hδ0 : 0 ≤ δ := by
      by_cases hd : d = 0
      · exfalso; exact Fin.elim0 (hd ▸ i)
      · exact le_trans (abs_nonneg _) (hδ ⟨0, Nat.pos_of_ne_zero hd⟩)
    have hlift_d : ∀ φ ∈ S, |lift x₁ φ - lift x₂ φ| ≤ δ := by
      intro φ hφ
      simp only [lift, hφ, ↓reduceDIte]
      exact hδ (e.symm ⟨φ, hφ⟩)
    have hFi := hlip (lift x₁) (lift x₂) (hlift_01 x₁ hx₁) (hlift_01 x₂ hx₂) δ hδ0 hlift_d
      (e i).1 (e i).2
    calc |H x₁ i - H x₂ i|
        ≤ |(x₁ i + F (lift x₁) (e i).1) - (x₂ i + F (lift x₂) (e i).1)| := abs_clamp01_sub_le ..
      _ = |(x₁ i - x₂ i) + (F (lift x₁) (e i).1 - F (lift x₂) (e i).1)| := by ring_nf
      _ ≤ |x₁ i - x₂ i| + |F (lift x₁) (e i).1 - F (lift x₂) (e i).1| := abs_add_le _ _
      _ ≤ δ + L * δ := add_le_add (hδ i) hFi
      _ = (1 + L) * δ := by ring
  let M : ℚ := max 1 B
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have hdenom_pos : 0 < ((d : ℚ) + 1) * M := mul_pos (by positivity) hM_pos
  let γ : ℚ := ε / (((d : ℚ) + 1) * M)
  have hγ_pos : 0 < γ := div_pos hε hdenom_pos
  obtain ⟨xStar, hxStar, hfix⟩ :=
    approx_brouwer_cube_rat d H hH_map (1 + L) (by linarith) hH_lip γ hγ_pos
  refine ⟨lift xStar, hlift_01 xStar hxStar, fun w hw => ?_⟩
  have hfixS : ∀ φ ∈ S, |max (0 : ℚ) (min 1 (lift xStar φ + F (lift xStar) φ)) - lift xStar φ| ≤
      γ := by
    intro φ hφ
    let i : Fin d := e.symm ⟨φ, hφ⟩
    have hei : (e i).1 = φ := by simp [i]
    have hli : lift xStar φ = xStar i := by simp [lift, hφ, i]
    have hi := hfix i
    unfold H at hi
    rwa [hei, ← hli] at hi
  have hprof := approx_fixedPoint_profit_le eval (lift xStar) (F (lift xStar)) S B γ w n
    (hlift_01 xStar hxStar) (hsupp _ (hlift_01 xStar hxStar)) (hbound _ (hlift_01 xStar hxStar))
    hγ_pos.le hfixS hw
  have hle_eps : (d : ℚ) * M * γ ≤ ε := by
    have h1 : (d : ℚ) * M * γ = ((d : ℚ) * M / (((d : ℚ) + 1) * M)) * ε := by
      unfold γ; ring
    rw [h1]
    have hfrac : (d : ℚ) * M / (((d : ℚ) + 1) * M) ≤ 1 := by
      rw [div_le_one hdenom_pos]
      nlinarith
    nlinarith
  exact le_trans hprof hle_eps

end ApproxMarketMaker

/-! ## §3 Explicit Lipschitz `Budgeter` & `FiniteProjectionStream` (`lem:budgeter`) -/

section ConstructiveBudgeter

variable {Φ World : Type*}

/-- Splicing a candidate day-`n` price vector `V` onto a history `hist : ℕ → (Φ → ℚ)`. -/
def spliceMarket (hist : ℕ → (Φ → ℚ)) (n : ℕ) (V : Φ → ℚ) : Market Φ ℚ :=
  fun d => if d = n then V else hist d

theorem spliceMarket_eq_of_lt (hist : ℕ → (Φ → ℚ)) (n : ℕ) (V : Φ → ℚ) {d : ℕ} (hd : d < n) :
    spliceMarket hist n V d = hist d := by
  simp [spliceMarket, Nat.ne_of_lt hd]

theorem spliceMarket_self (hist : ℕ → (Φ → ℚ)) (n : ℕ) (V : Φ → ℚ) :
    spliceMarket hist n V n = V := by
  simp [spliceMarket]

theorem spliceMarket_01 {hist : ℕ → (Φ → ℚ)} {n : ℕ} {V : Φ → ℚ}
    (hhist : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1)
    (hV : ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) :
    ∀ d φ, 0 ≤ spliceMarket hist n V d φ ∧ spliceMarket hist n V d φ ≤ 1 := by
  intro d φ
  unfold spliceMarket
  split_ifs
  · exact hV φ
  · exact hhist d φ

/-- A `WorldStream` has **finite projections** if on each day `n` and finite claim set `S`,
the restrictions of plausible worlds `W.atDay n` to `S` are captured by a finite set of rational
valuations `proj n S : Finset (Φ → ℚ)`.
(Automatic for EVERY Boolean-valued deductive stream and EVERY finite-world stream!) -/
structure FiniteProjectionStream (W : WorldStream World) (eval : World → Φ → ℚ) where
  proj : ℕ → Finset Φ → Finset (Φ → ℚ)
  proj_sound : ∀ n S, ∀ v ∈ proj n S, ∃ w ∈ W.atDay n, ∀ φ ∈ S, eval w φ = v φ
  proj_complete : ∀ n S, ∀ w ∈ W.atDay n, ∃ v ∈ proj n S, ∀ φ ∈ S, eval w φ = v φ

/-- Every Boolean-valued `WorldStream` (`eval w φ ∈ {0, 1}`) has finite projections! -/
noncomputable def FiniteProjectionStream.ofBoolean
    {W : WorldStream World} {eval : World → Φ → ℚ}
    (hbool : ∀ w ∈ W.atDay 0, ∀ φ, eval w φ = 0 ∨ eval w φ = 1) :
    FiniteProjectionStream W eval := by
  classical
  let valOfBool (S : Finset Φ) (b : S → Bool) : Φ → ℚ :=
    fun φ => if h : φ ∈ S then (if b ⟨φ, h⟩ then 1 else 0) else 0
  refine
    { proj := fun n S =>
        (Finset.univ.filter fun b : S → Bool =>
          ∃ w ∈ W.atDay n, ∀ φ ∈ S, eval w φ = valOfBool S b φ).image (valOfBool S)
      proj_sound := ?_
      proj_complete := ?_ }
  · intro n S v hv
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    exact (Finset.mem_filter.mp hb).2
  · intro n S w hw
    let b : S → Bool := fun φ => decide (eval w φ.1 = 1)
    have heq : ∀ φ ∈ S, eval w φ = valOfBool S b φ := by
      intro φ hφ
      simp only [valOfBool, hφ, ↓reduceDIte, b]
      rcases hbool w (W.anti (Nat.zero_le n) hw) φ with h0 | h1
      · simp [h0]
      · simp [h1]
    refine ⟨valOfBool S b, ?_, heq⟩
    refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, w, hw, heq⟩, rfl⟩

/-- Every finite-world `WorldStream` (`[Fintype World]`) has finite projections! -/
noncomputable def FiniteProjectionStream.ofFiniteWorld [Fintype World]
    (W : WorldStream World) (eval : World → Φ → ℚ) :
    FiniteProjectionStream W eval := by
  classical
  refine
    { proj := fun n S =>
        (Finset.univ.filter fun w : World => w ∈ W.atDay n).image
          (fun w φ => if φ ∈ S then eval w φ else 0)
      proj_sound := ?_
      proj_complete := ?_ }
  · intro n S v hv
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    exact ⟨w, (Finset.mem_filter.mp hw).2, fun φ hφ => by simp [hφ]⟩
  · intro n S w hw
    refine ⟨fun φ => if φ ∈ S then eval w φ else 0, ?_, fun φ hφ => by simp [hφ]⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, rfl⟩

theorem portfolioProfit_eq_of_eq_on_support {P : Market Φ ℚ} {eval : World → Φ → ℚ}
    {port : Portfolio Φ ℚ} {T : Finset Φ} (hsupp : port.support ⊆ T)
    {w : World} {v : Φ → ℚ} (heq : ∀ φ ∈ T, eval w φ = v φ) (n : ℕ) :
    portfolioProfit P eval port w n = portfolioProfit P (fun _ : Unit => v) port () n := by
  unfold portfolioProfit Finsupp.sum
  refine Finset.sum_congr rfl fun φ hφ => ?_
  dsimp only
  rw [heq φ (hsupp hφ)]

variable [DecidableEq Φ]

/-- Finite union of claims traded by strategy `S` on days `0..n`. -/
def strategySupportUpTo (S : ExprStrategy Φ ℚ) (n : ℕ) : Finset Φ :=
  (Finset.range (n + 1)).biUnion fun i => (S.day i).tradedClaims

/-- Cumulative profit of `shiftTrader k (S.toTrader hist)` through day `m` under valuation `v`. -/
noncomputable def evalWorldProfit (S : ExprStrategy Φ ℚ) (k : ℕ)
    (hist : Market Φ ℚ) (v : Φ → ℚ) (m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (m + 1),
    if k ≤ i then
      portfolioProfit hist (fun _ : Unit => v) ((S.day i).toPortfolio hist) () i
    else 0

theorem evalWorldProfit_eq_worldProfit (S : ExprStrategy Φ ℚ) (k : ℕ)
    (hist : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) (v : Φ → ℚ) (m n : ℕ) (hmn : m ≤ n)
    (heq : ∀ φ ∈ strategySupportUpTo S n, eval w φ = v φ) :
    worldProfit hist eval (shiftTrader k (S.toTrader hist)) w m =
      evalWorldProfit S k hist v m := by
  unfold worldProfit evalWorldProfit dayProfit shiftTrader ExprStrategy.toTrader
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hin : i < n + 1 := Nat.lt_succ_of_le (le_trans him hmn)
  split_ifs with hki
  · refine portfolioProfit_eq_of_eq_on_support ?_ heq i
    exact Finset.Subset.trans ((S.day i).toPortfolio_support_subset hist)
      (Finset.subset_biUnion_of_mem (fun j => (S.day j).tradedClaims) (Finset.mem_range.mpr hin))
  · simp

/-- Past-violation predicate on days `< n` (depends ONLY on `hist`, independent of day `n`!). -/
def violatedBefore {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    (hist : Market Φ ℚ) (n : ℕ) : Prop :=
  ∃ m < n, ∃ v ∈ FP.proj m (strategySupportUpTo S n),
    evalWorldProfit S k hist v m ≤ -b

/-- Exact equivalence between `violatedBefore` (on finite projections) and actual world
violations. -/
theorem violatedBefore_iff {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    (hist : Market Φ ℚ) (n : ℕ) :
    violatedBefore FP S k b hist n ↔
      ∃ m < n, ∃ w ∈ W.atDay m,
        worldProfit hist eval (shiftTrader k (S.toTrader hist)) w m ≤ -b := by
  constructor
  · rintro ⟨m, hmn, v, hv, hle⟩
    obtain ⟨w, hw, heq⟩ := FP.proj_sound m (strategySupportUpTo S n) v hv
    refine ⟨m, hmn, w, hw, ?_⟩
    rwa [evalWorldProfit_eq_worldProfit S k hist eval w v m n (le_of_lt hmn) heq]
  · rintro ⟨m, hmn, w, hw, hle⟩
    obtain ⟨v, hv, heq⟩ := FP.proj_complete m (strategySupportUpTo S n) w hw
    refine ⟨m, hmn, v, hv, ?_⟩
    rwa [← evalWorldProfit_eq_worldProfit S k hist eval w v m n (le_of_lt hmn) heq]

/-- Remaining budget before day `n` under valuation `v`: `b + ∑_{i < n} profit_i(v)`. -/
noncomputable def remBudget (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (v : Φ → ℚ) : ℚ :=
  b + match n with
    | 0 => 0
    | m + 1 => evalWorldProfit S k hist v m

theorem remBudget_pos_of_not_violated {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ) {b : ℚ} (hb : 0 < b)
    (hist : Market Φ ℚ) (n : ℕ) (hnv : ¬ violatedBefore FP S k b hist n)
    {v : Φ → ℚ} (hv : v ∈ FP.proj n (strategySupportUpTo S n)) :
    0 < remBudget S k b hist n v := by
  cases n with
  | zero => simp [remBudget, hb]
  | succ m =>
    unfold remBudget
    obtain ⟨w, hw, heq⟩ := FP.proj_sound (m + 1) (strategySupportUpTo S (m + 1)) v hv
    have hwm : w ∈ W.atDay m := W.anti (Nat.le_succ m) hw
    have hnot : ¬ (worldProfit hist eval (shiftTrader k (S.toTrader hist)) w m ≤ -b) := by
      intro hle
      exact hnv ((violatedBefore_iff FP S k b hist (m + 1)).mpr
        ⟨m, Nat.lt_succ_self m, w, hwm, hle⟩)
    have hgt : -b < worldProfit hist eval (shiftTrader k (S.toTrader hist)) w m :=
      lt_of_not_ge hnot
    rw [evalWorldProfit_eq_worldProfit S k hist eval w v m (m + 1) (Nat.le_succ m) heq] at hgt
    linarith

omit [DecidableEq Φ] in
theorem remBudget_add_dayProfit (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    (P : Market Φ ℚ) (v : Φ → ℚ) {n : ℕ} (hkn : k ≤ n) :
    remBudget S k b P n v +
        portfolioProfit P (fun _ : Unit => v) ((S.day n).toPortfolio P) () n =
      b + evalWorldProfit S k P v n := by
  cases n with
  | zero =>
    simp [remBudget, evalWorldProfit, hkn]
  | succ m =>
    simp [remBudget, evalWorldProfit, Finset.sum_range_succ, hkn, add_assoc]

/-- Per-world day-`n` damping factor `1 / max 1 (-dayProfit(v, V) / remBudget(v))` (`∈ (0, 1]`). -/
noncomputable def budgeterFactor (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (v : Φ → ℚ) (V : Φ → ℚ) : ℚ :=
  1 / max (1 : ℚ)
    ((-portfolioProfit (spliceMarket hist n V) (fun _ : Unit => v)
        ((S.day n).toPortfolio (spliceMarket hist n V)) () n) /
      remBudget S k b hist n v)

/-- Day-`n` scaling factor `α(V) ∈ [0, 1]` of the continuous `arXiv:1609.03543` §5.2 `Budgeter`. -/
noncomputable def budgeterScale {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V : Φ → ℚ) : ℚ :=
  by
    classical
    exact
      if n < k ∨ violatedBefore FP S k b hist n then 0
      else if hne : (FP.proj n (strategySupportUpTo S n)).Nonempty then
        (FP.proj n (strategySupportUpTo S n)).inf' hne (fun v => budgeterFactor S k b hist n v V)
      else 1

/-- Day-`n` budgeted portfolio `α(V) • S_n(V)`. -/
noncomputable def budgeterPort {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V : Φ → ℚ) : Portfolio Φ ℚ :=
  budgeterScale FP S k b hist n V • (S.day n).toPortfolio (spliceMarket hist n V)

theorem budgeterScale_bounds {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V : Φ → ℚ) :
    0 ≤ budgeterScale FP S k b hist n V ∧ budgeterScale FP S k b hist n V ≤ 1 := by
  classical
  unfold budgeterScale
  split_ifs with h1 hne
  · exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · rw [Finset.le_inf'_iff]
      intro v _
      unfold budgeterFactor
      exact div_nonneg zero_le_one (le_trans zero_le_one (le_max_left 1 _))
    · obtain ⟨v, hv⟩ := hne
      refine le_trans (Finset.inf'_le _ hv) ?_
      unfold budgeterFactor
      exact (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))).mpr (le_max_left 1 _)
  · exact ⟨zero_le_one, le_rfl⟩

/-- `budgeterPort` agrees with the full-market call whenever `hist` matches `P` on days `< n`
and `V = P n`. -/
theorem budgeterPort_causal {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    {hist₁ hist₂ : Market Φ ℚ} (n : ℕ) (V : Φ → ℚ)
    (hpast : ∀ d < n, hist₁ d = hist₂ d) :
    budgeterPort FP S k b hist₁ n V = budgeterPort FP S k b hist₂ n V := by
  have hsplice : ∀ d ≤ n, spliceMarket hist₁ n V d = spliceMarket hist₂ n V d := by
    intro d hd
    by_cases hdn : d = n
    · subst hdn; simp [spliceMarket]
    · rw [spliceMarket_eq_of_lt _ _ _ (lt_of_le_of_ne hd hdn),
        spliceMarket_eq_of_lt _ _ _ (lt_of_le_of_ne hd hdn), hpast d (lt_of_le_of_ne hd hdn)]
  have hport : (S.day n).toPortfolio (spliceMarket hist₁ n V) =
      (S.day n).toPortfolio (spliceMarket hist₂ n V) :=
    (S.day n).toPortfolio_causal (fun d hd => hsplice d (le_trans hd (S.causal n)))
  have hwp : ∀ m < n, ∀ v, evalWorldProfit S k hist₁ v m = evalWorldProfit S k hist₂ v m := by
    intro m hmn v
    unfold evalWorldProfit
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hin : i < n := lt_of_le_of_lt him hmn
    split_ifs
    · have hpi : (S.day i).toPortfolio hist₁ = (S.day i).toPortfolio hist₂ :=
        (S.day i).toPortfolio_causal
          (fun d hd => hpast d (lt_of_le_of_lt (le_trans hd (S.causal i)) hin))
      rw [hpi]
      unfold portfolioProfit Finsupp.sum
      refine Finset.sum_congr rfl fun φ _ => ?_
      dsimp only
      rw [congrFun (hpast i hin) φ]
    · rfl
  have hviol : violatedBefore FP S k b hist₁ n ↔ violatedBefore FP S k b hist₂ n := by
    unfold violatedBefore
    constructor <;> rintro ⟨m, hmn, v, hv, hle⟩ <;> refine ⟨m, hmn, v, hv, ?_⟩
    · rwa [← hwp m hmn v]
    · rwa [hwp m hmn v]
  have hrem : ∀ v, remBudget S k b hist₁ n v = remBudget S k b hist₂ n v := by
    intro v
    cases n with
    | zero => rfl
    | succ m =>
      dsimp only [remBudget]
      rw [hwp m (Nat.lt_succ_self m) v]
  have hfac : ∀ v, budgeterFactor S k b hist₁ n v V = budgeterFactor S k b hist₂ n v V := by
    intro v
    have hdp_eq :
        portfolioProfit (spliceMarket hist₁ n V) (fun _ : Unit => v)
          ((S.day n).toPortfolio (spliceMarket hist₁ n V)) () n =
        portfolioProfit (spliceMarket hist₂ n V) (fun _ : Unit => v)
          ((S.day n).toPortfolio (spliceMarket hist₂ n V)) () n := by
      rw [hport]
      unfold portfolioProfit Finsupp.sum
      refine Finset.sum_congr rfl fun φ _ => ?_
      dsimp only
      simp [spliceMarket]
    unfold budgeterFactor
    rw [hdp_eq, hrem v]
  unfold budgeterPort
  rw [hport]
  congr 1
  classical
  unfold budgeterScale
  simp only [hviol]
  split_ifs with h1 hne
  · rfl
  · have hfeq :
        (fun v => budgeterFactor S k b hist₁ n v V) =
        (fun v => budgeterFactor S k b hist₂ n v V) := funext hfac
    rw [hfeq]
  · rfl

/-- Realize `budgeterPort` as a full `Trader Φ ℚ` against a market `P`. -/
noncomputable def budgeterTrader {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    (P : Market Φ ℚ) : Trader Φ ℚ :=
  fun n => budgeterPort FP S k b P n (P n)

theorem budgeterTrader_zero_of_lt {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ) (b : ℚ)
    (P : Market Φ ℚ) {n : ℕ} (hnk : n < k) :
    budgeterTrader FP S k b P n = 0 := by
  classical
  unfold budgeterTrader budgeterPort budgeterScale
  simp [hnk]

/-- **Budgeter Properties (`lem:budgeter` Parts 1–2)**:
`budgeterTrader` satisfies `IsBudgeted W eval P b (shiftTrader k (S.toTrader P))` for EVERY
`b > 0` and EVERY market `P`! -/
theorem budgeter_isBudgeted {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ) {b : ℚ} (hb : 0 < b)
    (P : Market Φ ℚ) :
    IsBudgeted W eval P b (shiftTrader k (S.toTrader P)) (budgeterTrader FP S k b P) := by
  have hsp : ∀ n, spliceMarket P n (P n) = P := fun n => by
    funext d; unfold spliceMarket; split_ifs with h <;> simp [h]
  -- Part 1 (`eq_of_gt`):
  have heq_of_gt : ∀ n,
      (∀ m ≤ n, ∀ w ∈ W.atDay m,
        -b < worldProfit P eval (shiftTrader k (S.toTrader P)) w m) →
      budgeterTrader FP S k b P n = shiftTrader k (S.toTrader P) n := by
    intro n hgt
    classical
    by_cases hnk : n < k
    · rw [budgeterTrader_zero_of_lt FP S k b P hnk]
      simp [shiftTrader, not_le.mpr hnk]
    · have hkn : k ≤ n := not_lt.mp hnk
      have hnv : ¬ violatedBefore FP S k b P n := by
        rw [violatedBefore_iff]
        rintro ⟨m, hmn, w, hw, hle⟩
        linarith [hgt m (le_of_lt hmn) w hw]
      have hscale : budgeterScale FP S k b P n (P n) = 1 := by
        unfold budgeterScale
        simp only [hnk, hnv, or_self, ↓reduceIte]
        split_ifs with hne
        · apply le_antisymm
          · obtain ⟨v, hv⟩ := hne
            refine le_trans (Finset.inf'_le _ hv) ?_
            unfold budgeterFactor
            exact (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))).mpr
              (le_max_left 1 _)
          · rw [Finset.le_inf'_iff]
            intro v hv
            unfold budgeterFactor
            rw [hsp n]
            have hrem_pos := remBudget_pos_of_not_violated FP S k hb P n hnv hv
            obtain ⟨w, hw, heq⟩ := FP.proj_sound n (strategySupportUpTo S n) v hv
            have hw_gt := hgt n le_rfl w hw
            rw [evalWorldProfit_eq_worldProfit S k P eval w v n n le_rfl heq] at hw_gt
            have hsum := remBudget_add_dayProfit S k b P v hkn
            have hlt1 : (-portfolioProfit P (fun _ : Unit => v) ((S.day n).toPortfolio P) () n) /
                remBudget S k b P n v ≤ 1 := by
              rw [div_le_one hrem_pos]
              linarith
            rw [max_eq_left hlt1, div_one]
        · rfl
      unfold budgeterTrader budgeterPort
      rw [hscale, one_smul, hsp n]
      simp [shiftTrader, hkn, ExprStrategy.toTrader]
  -- Part 2 (`bounded_below`): by induction on `N`!
  have hbounded : ∀ N, ∀ w ∈ W.atDay N,
      -b ≤ worldProfit P eval (budgeterTrader FP S k b P) w N := by
    intro N
    induction N with
    | zero =>
      intro w hw
      by_cases h0k : 0 < k
      · unfold worldProfit dayProfit
        simp [budgeterTrader_zero_of_lt FP S k b P h0k, hb.le]
      · have hk0 : k = 0 := by omega
        subst hk0
        obtain ⟨v, hv, heq⟩ := FP.proj_complete 0 (strategySupportUpTo S 0) w hw
        have hnv : ¬ violatedBefore FP S 0 b P 0 := by
          rintro ⟨m, hm, _⟩; omega
        have hne : (FP.proj 0 (strategySupportUpTo S 0)).Nonempty := ⟨v, hv⟩
        have hα_le : budgeterScale FP S 0 b P 0 (P 0) ≤
            budgeterFactor S 0 b P 0 v (P 0) := by
          classical
          unfold budgeterScale
          simp only [lt_irrefl, hnv, or_self, ↓reduceIte, hne, ↓reduceDIte]
          exact Finset.inf'_le _ hv
        have hα_nn := (budgeterScale_bounds FP S 0 b P 0 (P 0)).1
        have hdp_eq :
            dayProfit P eval (budgeterTrader FP S 0 b P) w 0 =
              budgeterScale FP S 0 b P 0 (P 0) *
                portfolioProfit P (fun _ : Unit => v) ((S.day 0).toPortfolio P) () 0 := by
          unfold dayProfit budgeterTrader budgeterPort
          rw [hsp 0, portfolioProfit_smul]
          congr 1
          refine portfolioProfit_eq_of_eq_on_support ?_ heq 0
          exact Finset.Subset.trans ((S.day 0).toPortfolio_support_subset P)
            (Finset.subset_biUnion_of_mem (fun j => (S.day j).tradedClaims)
              (Finset.mem_range.mpr (Nat.lt_succ_self 0)))
        unfold worldProfit
        rw [Finset.sum_range_one, hdp_eq]
        set dp := portfolioProfit P (fun _ : Unit => v) ((S.day 0).toPortfolio P) () 0
        by_cases hdp : 0 ≤ dp
        · linarith [mul_nonneg hα_nn hdp]
        · have hneg : 0 < -dp := by linarith
          have hfac : budgeterFactor S 0 b P 0 v (P 0) ≤ b / (-dp) := by
            unfold budgeterFactor remBudget
            rw [hsp 0, add_zero]
            have hmax : (-dp) / b ≤ max (1 : ℚ) ((-dp) / b) := le_max_right _ _
            have hpos1 : 0 < (-dp) / b := div_pos hneg hb
            calc 1 / max (1 : ℚ) ((-dp) / b)
                ≤ 1 / ((-dp) / b) := one_div_le_one_div_of_le hpos1 hmax
              _ = b / (-dp) := by field_simp [ne_of_gt hb, ne_of_gt hneg]
          have h1 : budgeterScale FP S 0 b P 0 (P 0) * (-dp) ≤ b := by
            calc budgeterScale FP S 0 b P 0 (P 0) * (-dp)
                ≤ (b / (-dp)) * (-dp) :=
                  mul_le_mul_of_nonneg_right (le_trans hα_le hfac) hneg.le
              _ = b := div_mul_cancel₀ b (ne_of_gt hneg)
          linarith
    | succ m ih =>
      intro w hw
      have hwm : w ∈ W.atDay m := W.anti (Nat.le_succ m) hw
      have hsplit : worldProfit P eval (budgeterTrader FP S k b P) w (m + 1) =
          worldProfit P eval (budgeterTrader FP S k b P) w m +
          dayProfit P eval (budgeterTrader FP S k b P) w (m + 1) := by
        unfold worldProfit; rw [Finset.sum_range_succ]
      rw [hsplit]
      by_cases hstop : m + 1 < k ∨ violatedBefore FP S k b P (m + 1)
      · have hzero : budgeterTrader FP S k b P (m + 1) = 0 := by
          classical
          unfold budgeterTrader budgeterPort budgeterScale
          simp [hstop]
        rw [dayProfit, hzero, portfolioProfit_zero, add_zero]
        exact ih w hwm
      · push Not at hstop
        rcases hstop with ⟨hkm, hnv⟩
        -- Since `¬ violatedBefore (m + 1)`, every earlier day `i ≤ m` had `B i = shift k S i`.
        have hgt_prev : ∀ i ≤ m, ∀ w' ∈ W.atDay i,
            -b < worldProfit P eval (shiftTrader k (S.toTrader P)) w' i := by
          intro i him w' hw'
          by_contra hle
          push Not at hle
          exact hnv ((violatedBefore_iff FP S k b P (m + 1)).mpr
            ⟨i, Nat.lt_succ_of_le him, w', hw', hle⟩)
        have hB_prev : ∀ i ≤ m,
            budgeterTrader FP S k b P i = shiftTrader k (S.toTrader P) i :=
          fun i him => heq_of_gt i (fun j hji => hgt_prev j (le_trans hji him))
        have hwp_prev :
            worldProfit P eval (budgeterTrader FP S k b P) w m =
              worldProfit P eval (shiftTrader k (S.toTrader P)) w m := by
          unfold worldProfit dayProfit
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hB_prev i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
        obtain ⟨v, hv, heq⟩ := FP.proj_complete (m + 1) (strategySupportUpTo S (m + 1)) w hw
        have hne : (FP.proj (m + 1) (strategySupportUpTo S (m + 1))).Nonempty := ⟨v, hv⟩
        have hrem_pos := remBudget_pos_of_not_violated FP S k hb P (m + 1) hnv hv
        have hrem_eq : remBudget S k b P (m + 1) v =
            b + worldProfit P eval (budgeterTrader FP S k b P) w m := by
          rw [hwp_prev, evalWorldProfit_eq_worldProfit S k P eval w v m (m + 1) (Nat.le_succ m) heq]
          rfl
        have hα_le : budgeterScale FP S k b P (m + 1) (P (m + 1)) ≤
            budgeterFactor S k b P (m + 1) v (P (m + 1)) := by
          classical
          unfold budgeterScale
          have hnotlt : ¬ m + 1 < k := not_lt.mpr hkm
          simp only [hnotlt, hnv, or_self, ↓reduceIte, hne, ↓reduceDIte]
          exact Finset.inf'_le _ hv
        have hα_nn := (budgeterScale_bounds FP S k b P (m + 1) (P (m + 1))).1
        have hdp_eq :
            dayProfit P eval (budgeterTrader FP S k b P) w (m + 1) =
              budgeterScale FP S k b P (m + 1) (P (m + 1)) *
                portfolioProfit P (fun _ : Unit => v)
                  ((S.day (m + 1)).toPortfolio P) () (m + 1) := by
          unfold dayProfit budgeterTrader budgeterPort
          rw [hsp (m + 1), portfolioProfit_smul]
          congr 1
          refine portfolioProfit_eq_of_eq_on_support ?_ heq (m + 1)
          exact Finset.Subset.trans ((S.day (m + 1)).toPortfolio_support_subset P)
            (Finset.subset_biUnion_of_mem (fun j => (S.day j).tradedClaims)
              (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1))))
        rw [hdp_eq]
        set dp := portfolioProfit P (fun _ : Unit => v) ((S.day (m + 1)).toPortfolio P) () (m + 1)
        by_cases hdp : 0 ≤ dp
        · linarith [mul_nonneg hα_nn hdp, ih w hwm]
        · have hneg : 0 < -dp := by linarith
          have hfac : budgeterFactor S k b P (m + 1) v (P (m + 1)) ≤
              remBudget S k b P (m + 1) v / (-dp) := by
            unfold budgeterFactor
            rw [hsp (m + 1)]
            have hmax : (-dp) / remBudget S k b P (m + 1) v ≤
                max (1 : ℚ) ((-dp) / remBudget S k b P (m + 1) v) := le_max_right _ _
            have hpos1 : 0 < (-dp) / remBudget S k b P (m + 1) v := div_pos hneg hrem_pos
            calc 1 / max (1 : ℚ) ((-dp) / remBudget S k b P (m + 1) v)
                ≤ 1 / ((-dp) / remBudget S k b P (m + 1) v) :=
                  one_div_le_one_div_of_le hpos1 hmax
              _ = remBudget S k b P (m + 1) v / (-dp) := by
                  field_simp [ne_of_gt hrem_pos, ne_of_gt hneg]
          have h1 : budgeterScale FP S k b P (m + 1) (P (m + 1)) * (-dp) ≤
              remBudget S k b P (m + 1) v := by
            calc budgeterScale FP S k b P (m + 1) (P (m + 1)) * (-dp)
                ≤ (remBudget S k b P (m + 1) v / (-dp)) * (-dp) :=
                  mul_le_mul_of_nonneg_right (le_trans hα_le hfac) hneg.le
              _ = remBudget S k b P (m + 1) v := div_mul_cancel₀ _ (ne_of_gt hneg)
          linarith [hrem_eq]
  exact ⟨heq_of_gt, hbounded⟩

/-- **Explicit `ℚ`-Lipschitz Continuity of `budgeterPort`** in today's price vector `V`! -/
theorem budgeterPort_lipschitz {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (S : ExprStrategy Φ ℚ) (k : ℕ) {b : ℚ} (hb : 0 < b)
    (hist : Market Φ ℚ) (hhist : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1) (n : ℕ) :
    ∃ L : ℚ, 0 ≤ L ∧
      ∀ V₁ V₂ : Φ → ℚ, (∀ φ, 0 ≤ V₁ φ ∧ V₁ φ ≤ 1) → (∀ φ, 0 ≤ V₂ φ ∧ V₂ φ ≤ 1) →
      ∀ δ : ℚ, 0 ≤ δ → (∀ φ ∈ (S.day n).dayClaims n, |V₁ φ - V₂ φ| ≤ δ) →
      ∀ φ : Φ, |budgeterPort FP S k b hist n V₁ φ - budgeterPort FP S k b hist n V₂ φ| ≤ L * δ := by
  classical
  -- First show `budgeterScale` is Lipschitz with some constant `L_α ≥ 0`.
  have hscale_lip : ∃ Lα : ℚ, 0 ≤ Lα ∧
      ∀ V₁ V₂ : Φ → ℚ, (∀ φ, 0 ≤ V₁ φ ∧ V₁ φ ≤ 1) → (∀ φ, 0 ≤ V₂ φ ∧ V₂ φ ≤ 1) →
      ∀ δ : ℚ, 0 ≤ δ → (∀ φ ∈ (S.day n).dayClaims n, |V₁ φ - V₂ φ| ≤ δ) →
      |budgeterScale FP S k b hist n V₁ - budgeterScale FP S k b hist n V₂| ≤ Lα * δ := by
    by_cases hstop : n < k ∨ violatedBefore FP S k b hist n
    · refine ⟨0, le_rfl, fun V₁ V₂ _ _ δ _ _ => ?_⟩
      simp [budgeterScale, hstop]
    · push Not at hstop
      rcases hstop with ⟨hkn, hnv⟩
      by_cases hne : (FP.proj n (strategySupportUpTo S n)).Nonempty
      · let rMin : ℚ := (FP.proj n (strategySupportUpTo S n)).inf' hne (remBudget S k b hist n)
        have hrMin_pos : 0 < rMin := by
          rw [Finset.lt_inf'_iff]
          intro v hv
          exact remBudget_pos_of_not_violated FP S k hb hist n hnv hv
        let Lα : ℚ := ((S.day n).lip + (S.day n).l1Bound) / rMin
        have hLα_nn : 0 ≤ Lα := div_nonneg
          (add_nonneg (S.day n).lip_nonneg (S.day n).l1Bound_nonneg) hrMin_pos.le
        refine ⟨Lα, hLα_nn, fun V₁ V₂ hV₁ hV₂ δ hδ0 hday => ?_⟩
        unfold budgeterScale
        have hnotlt : ¬ n < k := not_lt.mpr hkn
        simp only [hnotlt, hnv, or_self, ↓reduceIte, hne, ↓reduceDIte]
        refine abs_inf'_sub_inf'_le _ hne _ _ fun v hv => ?_
        unfold budgeterFactor
        have hr_le : rMin ≤ remBudget S k b hist n v := Finset.inf'_le _ hv
        have hr_pos : 0 < remBudget S k b hist n v := lt_of_lt_of_le hrMin_pos hr_le
        -- Replace `v` by a `[0, 1]`-valued witness `eval w` agreeing with `v` on the support.
        obtain ⟨w, hw, heq⟩ := FP.proj_sound n (strategySupportUpTo S n) v hv
        have hv_eq : ∀ P : Market Φ ℚ,
            portfolioProfit P (fun _ : Unit => v) ((S.day n).toPortfolio P) () n =
            portfolioProfit P (fun _ : Unit => eval w) ((S.day n).toPortfolio P) () n := fun P => by
          symm
          exact portfolioProfit_eq_of_eq_on_support
            (Finset.Subset.trans ((S.day n).toPortfolio_support_subset P)
              (Finset.subset_biUnion_of_mem (fun j => (S.day j).tradedClaims)
                (Finset.mem_range.mpr (Nat.lt_succ_self n)))) heq n
        rw [hv_eq (spliceMarket hist n V₁), hv_eq (spliceMarket hist n V₂)]
        have hdp_lip := (S.day n).abs_profit_sub_le n (eval w) (hW0 w (W.anti (Nat.zero_le n) hw))
          (spliceMarket_01 hhist hV₁) (spliceMarket_01 hhist hV₂) (S.causal n)
          (fun d hd => by rw [spliceMarket_eq_of_lt _ _ _ hd, spliceMarket_eq_of_lt _ _ _ hd])
          hδ0 (by simpa [spliceMarket] using hday)
        calc |1 / max (1 : ℚ)
                ((-portfolioProfit (spliceMarket hist n V₁) (fun _ : Unit => eval w)
                  ((S.day n).toPortfolio (spliceMarket hist n V₁)) () n) /
                    remBudget S k b hist n v) -
              1 / max (1 : ℚ)
                ((-portfolioProfit (spliceMarket hist n V₂) (fun _ : Unit => eval w)
                  ((S.day n).toPortfolio (spliceMarket hist n V₂)) () n) /
                    remBudget S k b hist n v)|
            ≤ |((-portfolioProfit (spliceMarket hist n V₁) (fun _ : Unit => eval w)
                  ((S.day n).toPortfolio (spliceMarket hist n V₁)) () n) /
                    remBudget S k b hist n v) -
              ((-portfolioProfit (spliceMarket hist n V₂) (fun _ : Unit => eval w)
                  ((S.day n).toPortfolio (spliceMarket hist n V₂)) () n) /
                    remBudget S k b hist n v)| :=
              abs_safeInv_sub_le ..
          _ = |portfolioProfit (spliceMarket hist n V₁) (fun _ : Unit => eval w)
                ((S.day n).toPortfolio (spliceMarket hist n V₁)) () n -
              portfolioProfit (spliceMarket hist n V₂) (fun _ : Unit => eval w)
                ((S.day n).toPortfolio (spliceMarket hist n V₂)) () n| /
              remBudget S k b hist n v := by
              have hsub : ∀ a c r : ℚ, (-a / r) - (-c / r) = -(a - c) / r := fun a c r => by ring
              rw [hsub, abs_div, abs_neg, abs_of_pos hr_pos]
          _ ≤ (((S.day n).lip + (S.day n).l1Bound) * δ) / remBudget S k b hist n v :=
              div_le_div_of_nonneg_right hdp_lip hr_pos.le
          _ ≤ (((S.day n).lip + (S.day n).l1Bound) * δ) / rMin :=
              div_le_div_of_nonneg_left
                (mul_nonneg (add_nonneg (S.day n).lip_nonneg (S.day n).l1Bound_nonneg) hδ0)
                hrMin_pos hr_le
          _ = Lα * δ := by unfold Lα; ring
      · refine ⟨0, le_rfl, fun V₁ V₂ _ _ δ _ _ => ?_⟩
        unfold budgeterScale
        have hnotlt : ¬ n < k := not_lt.mpr hkn
        simp [hnotlt, hnv, hne]
  rcases hscale_lip with ⟨Lα, hLα_nn, hLα⟩
  refine ⟨Lα * (S.day n).l1Bound + (S.day n).lip,
    add_nonneg (mul_nonneg hLα_nn (S.day n).l1Bound_nonneg) (S.day n).lip_nonneg,
    fun V₁ V₂ hV₁ hV₂ δ hδ0 hday φ => ?_⟩
  unfold budgeterPort
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  set α₁ := budgeterScale FP S k b hist n V₁
  set α₂ := budgeterScale FP S k b hist n V₂
  set p₁ := (S.day n).toPortfolio (spliceMarket hist n V₁) φ
  set p₂ := (S.day n).toPortfolio (spliceMarket hist n V₂) φ
  have hα₂_b : |α₂| ≤ 1 := by
    have hb2 := budgeterScale_bounds FP S k b hist n V₂
    rw [abs_of_nonneg hb2.1]; exact hb2.2
  have hp₁_b : |p₁| ≤ (S.day n).l1Bound :=
    (S.day n).abs_toPortfolio_le_l1Bound (spliceMarket_01 hhist hV₁) φ
  have hdp : |p₁ - p₂| ≤ (S.day n).lip * δ :=
    (S.day n).abs_toPortfolio_sub_le n (spliceMarket_01 hhist hV₁) (spliceMarket_01 hhist hV₂)
      (S.causal n)
      (fun d hd => by rw [spliceMarket_eq_of_lt _ _ _ hd, spliceMarket_eq_of_lt _ _ _ hd])
      hδ0 (by simpa [spliceMarket] using hday) φ
  have hsplit : α₁ * p₁ - α₂ * p₂ = (α₁ - α₂) * p₁ + α₂ * (p₁ - p₂) := by ring
  rw [hsplit]
  calc |(α₁ - α₂) * p₁ + α₂ * (p₁ - p₂)|
      ≤ |(α₁ - α₂) * p₁| + |α₂ * (p₁ - p₂)| := abs_add_le _ _
    _ = |α₁ - α₂| * |p₁| + |α₂| * |p₁ - p₂| := by rw [abs_mul, abs_mul]
    _ ≤ (Lα * δ) * (S.day n).l1Bound + 1 * ((S.day n).lip * δ) :=
        add_le_add
          (mul_le_mul (hLα V₁ V₂ hV₁ hV₂ δ hδ0 hday) hp₁_b (abs_nonneg _) (mul_nonneg hLα_nn hδ0))
          (mul_le_mul hα₂_b hdp (abs_nonneg _) zero_le_one)
    _ = (Lα * (S.day n).l1Bound + (S.day n).lip) * δ := by ring

end ConstructiveBudgeter

/-! ## §4 End-to-End `ℝ`-Free Existence of `LIA` over `ℚ` -/

section LIAExistence

variable {Φ World : Type*} [DecidableEq Φ]

/-- Finite set of all claims touched by `tradingFirmDay` on day `n`. -/
def tradingFirmClaims (enum : ℕ → ExprStrategy Φ ℚ) (n : ℕ) : Finset Φ :=
  (Finset.range (n + 1)).biUnion fun k => ((enum k).day n).dayClaims n

/-- Day-`n` `TradingFirm` portfolio as an explicit function of past prices `hist` and candidate
day-`n` price vector `V : Φ → ℚ`. -/
noncomputable def tradingFirmDay {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V : Φ → ℚ) : Portfolio Φ ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    ((∑ b ∈ Finset.range (EfficiencyClass.l1Cutoff enum n + 1),
        (((1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1))) •
          budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V) +
      (((1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (EfficiencyClass.l1Cutoff enum n + 1))) •
        ((enum k).day n).toPortfolio (spliceMarket hist n V))

/-- Support of `tradingFirmDay` is contained in `tradingFirmClaims enum n`. -/
theorem tradingFirmDay_support_subset {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V : Φ → ℚ) :
    (tradingFirmDay FP enum hist n V).support ⊆ tradingFirmClaims enum n := by
  have hsum_supp : ∀ (s : Finset ℕ) (f : ℕ → Portfolio Φ ℚ) (T : Finset Φ),
      (∀ i ∈ s, (f i).support ⊆ T) → (∑ i ∈ s, f i).support ⊆ T := by
    intro s f T hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact Finset.Subset.trans Finsupp.support_add
        (Finset.union_subset (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
  unfold tradingFirmDay
  refine hsum_supp _ _ _ fun k hk => ?_
  have hsub_k : ((enum k).day n).tradedClaims ⊆ tradingFirmClaims enum n :=
    Finset.Subset.trans Finset.subset_union_left
      (Finset.subset_biUnion_of_mem (fun j => ((enum j).day n).dayClaims n) hk)
  refine Finset.Subset.trans Finsupp.support_add (Finset.union_subset ?_ ?_)
  · refine hsum_supp _ _ _ fun b _ => ?_
    refine Finset.Subset.trans Finsupp.support_smul ?_
    unfold budgeterPort
    exact Finset.Subset.trans Finsupp.support_smul
      (Finset.Subset.trans (((enum k).day n).toPortfolio_support_subset _) hsub_k)
  · exact Finset.Subset.trans Finsupp.support_smul
      (Finset.Subset.trans (((enum k).day n).toPortfolio_support_subset _) hsub_k)

/-- Pointwise bound on `tradingFirmDay` over `[0, 1]`-valued histories and day-`n` prices. -/
theorem tradingFirmDay_bounded {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (hhist : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1) (n : ℕ) :
    ∃ B : ℚ, ∀ V : Φ → ℚ, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) →
      ∀ φ ∈ tradingFirmClaims enum n, |tradingFirmDay FP enum hist n V φ| ≤ B := by
  set C := EfficiencyClass.l1Cutoff enum n with hC
  refine ⟨∑ k ∈ Finset.range (n + 1),
      ((C + 2 : ℕ) : ℚ) * ((enum k).day n).l1Bound, fun V hV φ _ => ?_⟩
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Portfolio Φ ℚ),
      (∑ i ∈ s, f i) φ = ∑ i ∈ s, f i φ := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  unfold tradingFirmDay
  rw [← hC, hsum_apply]
  calc |∑ k ∈ Finset.range (n + 1), _|
      ≤ ∑ k ∈ Finset.range (n + 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ((C + 2 : ℕ) : ℚ) * ((enum k).day n).l1Bound := by
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [Finsupp.coe_add, Pi.add_apply, hsum_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        have hport_b : |((enum k).day n).toPortfolio (spliceMarket hist n V) φ| ≤
            ((enum k).day n).l1Bound :=
          ((enum k).day n).abs_toPortfolio_le_l1Bound (spliceMarket_01 hhist hV) φ
        have hhalf_le : ∀ m : ℕ, (0 : ℚ) ≤ (1 / 2 : ℚ) ^ m ∧ (1 / 2 : ℚ) ^ m ≤ 1 := fun m =>
          ⟨pow_nonneg (by norm_num) m, pow_le_one₀ (by norm_num) (by norm_num)⟩
        have hwt_le : ∀ m₁ m₂ : ℕ,
            |(1 / 2 : ℚ) ^ m₁ * (1 / 2 : ℚ) ^ m₂| ≤ 1 := fun m₁ m₂ => by
          rw [abs_of_nonneg (mul_nonneg (hhalf_le m₁).1 (hhalf_le m₂).1)]
          exact le_trans
            (mul_le_mul (hhalf_le m₁).2 (hhalf_le m₂).2 (hhalf_le m₂).1 zero_le_one) (by norm_num)
        have hleft :
            |∑ b ∈ Finset.range (C + 1),
              (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V φ| ≤
            ((C + 1 : ℕ) : ℚ) * ((enum k).day n).l1Bound := by
          calc _ ≤ ∑ b ∈ Finset.range (C + 1),
                |(1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                  budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V φ| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _b ∈ Finset.range (C + 1), ((enum k).day n).l1Bound := by
                refine Finset.sum_le_sum fun b _ => ?_
                unfold budgeterPort
                simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
                conv_lhs => rw [abs_mul]; rhs; rw [abs_mul]
                have hα := budgeterScale_bounds FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V
                have hα1 : |budgeterScale FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V| ≤ 1 := by
                  rw [abs_of_nonneg hα.1]; exact hα.2
                calc |(1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1)| *
                      (|budgeterScale FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V| *
                        |((enum k).day n).toPortfolio (spliceMarket hist n V) φ|)
                    ≤ 1 * (1 * ((enum k).day n).l1Bound) :=
                      mul_le_mul (hwt_le _ _)
                        (mul_le_mul hα1 hport_b (abs_nonneg _) zero_le_one)
                        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
                  _ = ((enum k).day n).l1Bound := by ring
            _ = ((C + 1 : ℕ) : ℚ) * ((enum k).day n).l1Bound := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hright :
            |(1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (C + 1) *
              ((enum k).day n).toPortfolio (spliceMarket hist n V) φ| ≤
            ((enum k).day n).l1Bound := by
          rw [abs_mul]
          calc |(1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (C + 1)| *
                |((enum k).day n).toPortfolio (spliceMarket hist n V) φ|
              ≤ 1 * ((enum k).day n).l1Bound :=
                mul_le_mul (hwt_le _ _) hport_b (abs_nonneg _) zero_le_one
            _ = ((enum k).day n).l1Bound := one_mul _
        calc _ ≤ |∑ b ∈ Finset.range (C + 1),
                  (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                    budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V φ| +
                |(1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (C + 1) *
                  ((enum k).day n).toPortfolio (spliceMarket hist n V) φ| := abs_add_le _ _
          _ ≤ ((C + 1 : ℕ) : ℚ) * ((enum k).day n).l1Bound + ((enum k).day n).l1Bound :=
              add_le_add hleft hright
          _ = ((C + 2 : ℕ) : ℚ) * ((enum k).day n).l1Bound := by push_cast; ring

/-- Lipschitz continuity of `tradingFirmDay` in today's price vector `V` on
`tradingFirmClaims enum n`! -/
theorem tradingFirmDay_lipschitz {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (hhist : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1) (n : ℕ) :
    ∃ L : ℚ, 0 ≤ L ∧
      ∀ V₁ V₂ : Φ → ℚ, (∀ φ, 0 ≤ V₁ φ ∧ V₁ φ ≤ 1) → (∀ φ, 0 ≤ V₂ φ ∧ V₂ φ ≤ 1) →
      ∀ δ : ℚ, 0 ≤ δ → (∀ φ ∈ tradingFirmClaims enum n, |V₁ φ - V₂ φ| ≤ δ) →
      ∀ φ ∈ tradingFirmClaims enum n,
        |tradingFirmDay FP enum hist n V₁ φ - tradingFirmDay FP enum hist n V₂ φ| ≤ L * δ := by
  set C := EfficiencyClass.l1Cutoff enum n with hC
  -- Collect Lipschitz constants for each `(k, b)` term.
  have hlip_kb : ∀ k b : ℕ, ∃ Lkb : ℚ, 0 ≤ Lkb ∧
      ∀ V₁ V₂ : Φ → ℚ, (∀ φ, 0 ≤ V₁ φ ∧ V₁ φ ≤ 1) → (∀ φ, 0 ≤ V₂ φ ∧ V₂ φ ≤ 1) →
      ∀ δ : ℚ, 0 ≤ δ → (∀ φ ∈ ((enum k).day n).dayClaims n, |V₁ φ - V₂ φ| ≤ δ) →
      ∀ φ : Φ,
        |budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₁ φ -
          budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₂ φ| ≤ Lkb * δ :=
    fun k b => budgeterPort_lipschitz FP hW0 (enum k) k (by positivity) hist hhist n
  choose Lkb hLkb_nn hLkb using hlip_kb
  let L : ℚ := ∑ k ∈ Finset.range (n + 1),
    ((∑ b ∈ Finset.range (C + 1), Lkb k b) + ((enum k).day n).lip)
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun k _ =>
    add_nonneg (Finset.sum_nonneg fun b _ => hLkb_nn k b) ((enum k).day n).lip_nonneg
  refine ⟨L, hL_nn, fun V₁ V₂ hV₁ hV₂ δ hδ0 hday φ _ => ?_⟩
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → Portfolio Φ ℚ),
      (∑ i ∈ s, f i) φ = ∑ i ∈ s, f i φ := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  unfold tradingFirmDay
  rw [← hC, hsum_apply, hsum_apply, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range (n + 1), _|
      ≤ ∑ k ∈ Finset.range (n + 1), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          ((∑ b ∈ Finset.range (C + 1), Lkb k b) + ((enum k).day n).lip) * δ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hday_k : ∀ ψ ∈ ((enum k).day n).dayClaims n, |V₁ ψ - V₂ ψ| ≤ δ := fun ψ hψ =>
          hday ψ (Finset.mem_biUnion.mpr ⟨k, hk, hψ⟩)
        simp only [Finsupp.coe_add, Pi.add_apply, hsum_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        have hsplit :
            ((∑ b ∈ Finset.range (C + 1), (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₁ φ) +
              (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (C + 1) *
                ((enum k).day n).toPortfolio (spliceMarket hist n V₁) φ) -
            ((∑ b ∈ Finset.range (C + 1), (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₂ φ) +
              (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (C + 1) *
                ((enum k).day n).toPortfolio (spliceMarket hist n V₂) φ) =
            (∑ b ∈ Finset.range (C + 1), (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
              (budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₁ φ -
                budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₂ φ)) +
            (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (C + 1) *
              (((enum k).day n).toPortfolio (spliceMarket hist n V₁) φ -
                ((enum k).day n).toPortfolio (spliceMarket hist n V₂) φ) := by
          have hsub_in : ∀ b ∈ Finset.range (C + 1),
              (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₁ φ -
              (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₂ φ =
              (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                (budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₁ φ -
                  budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₂ φ) := fun _ _ => by ring
          calc _ =
                (∑ b ∈ Finset.range (C + 1), (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                    budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₁ φ -
                  ∑ b ∈ Finset.range (C + 1), (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                    budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₂ φ) +
                ((1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (C + 1) *
                    ((enum k).day n).toPortfolio (spliceMarket hist n V₁) φ -
                  (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (C + 1) *
                    ((enum k).day n).toPortfolio (spliceMarket hist n V₂) φ) := by ring
            _ = _ := by rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hsub_in]; ring
        rw [hsplit]
        have hwt_le : ∀ m₁ m₂ : ℕ, |(1 / 2 : ℚ) ^ m₁ * (1 / 2 : ℚ) ^ m₂| ≤ 1 := fun m₁ m₂ => by
          have h1 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ m₁ := pow_nonneg (by norm_num) _
          have h2 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ m₂ := pow_nonneg (by norm_num) _
          rw [abs_of_nonneg (mul_nonneg h1 h2)]
          exact le_trans
            (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
              (pow_le_one₀ (by norm_num) (by norm_num)) h2 zero_le_one) (by norm_num)
        have hleft :
            |∑ b ∈ Finset.range (C + 1), (1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
              (budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₁ φ -
                budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₂ φ)| ≤
            (∑ b ∈ Finset.range (C + 1), Lkb k b) * δ := by
          rw [Finset.sum_mul]
          calc _ ≤ ∑ b ∈ Finset.range (C + 1),
                |(1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1) *
                  (budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₁ φ -
                    budgeterPort FP (enum k) k ((b + 1 : ℕ) : ℚ) hist n V₂ φ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ b ∈ Finset.range (C + 1), Lkb k b * δ := by
                refine Finset.sum_le_sum fun b _ => ?_
                rw [abs_mul]
                calc _ ≤ 1 * (Lkb k b * δ) :=
                      mul_le_mul (hwt_le _ _) (hLkb k b V₁ V₂ hV₁ hV₂ δ hδ0 hday_k φ)
                        (abs_nonneg _) zero_le_one
                  _ = Lkb k b * δ := one_mul _
        have hright :
            |(1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (C + 1) *
              (((enum k).day n).toPortfolio (spliceMarket hist n V₁) φ -
                ((enum k).day n).toPortfolio (spliceMarket hist n V₂) φ)| ≤
            ((enum k).day n).lip * δ := by
          rw [abs_mul]
          have hdp := ((enum k).day n).abs_toPortfolio_sub_le n
            (spliceMarket_01 hhist hV₁) (spliceMarket_01 hhist hV₂) ((enum k).causal n)
            (fun d hd => by rw [spliceMarket_eq_of_lt _ _ _ hd, spliceMarket_eq_of_lt _ _ _ hd])
            hδ0 (by simpa [spliceMarket] using hday_k) φ
          calc _ ≤ 1 * (((enum k).day n).lip * δ) :=
                mul_le_mul (hwt_le _ _) hdp (abs_nonneg _) zero_le_one
            _ = ((enum k).day n).lip * δ := one_mul _
        calc _ ≤ _ + _ := abs_add_le _ _
          _ ≤ (∑ b ∈ Finset.range (C + 1), Lkb k b) * δ + ((enum k).day n).lip * δ :=
              add_le_add hleft hright
          _ = ((∑ b ∈ Finset.range (C + 1), Lkb k b) + ((enum k).day n).lip) * δ := by ring
    _ = L * δ := by rw [← Finset.sum_mul]

/-- Single-day existence step: given any `[0, 1]`-valued history `hist`, there exists a
`[0, 1]`-valued day-`n` price vector `V` capping `tradingFirmDay`'s profit at `≤ (1/2)^(n+1)`
across EVERY `[0, 1]`-valued world! -/
theorem exists_lia_step {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (hhist : ∀ d φ, 0 ≤ hist d φ ∧ hist d φ ≤ 1) (n : ℕ) :
    ∃ V : Φ → ℚ, (∀ φ, 0 ≤ V φ ∧ V φ ≤ 1) ∧
      ∀ w : World, (∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) →
        portfolioProfit (fun _ => V) eval (tradingFirmDay FP enum hist n V) w n ≤
          ((1 / 2 : ℚ)) ^ (n + 1) := by
  obtain ⟨B, hB⟩ := tradingFirmDay_bounded FP enum hist hhist n
  obtain ⟨L, hL_nn, hL⟩ := tradingFirmDay_lipschitz FP hW0 enum hist hhist n
  exact exists_marketMaker_day eval (tradingFirmClaims enum n) (tradingFirmDay FP enum hist n)
    B L hL_nn (fun V _ => tradingFirmDay_support_subset FP enum hist n V) hB hL
    ((1 / 2 : ℚ) ^ (n + 1)) (pow_pos (by norm_num) _) n

/-- History market built from `prev : ∀ d < n, ...` (0 outside `< n`). -/
def stepHist (n : ℕ) (prev : ∀ d, d < n → { V : Φ → ℚ // ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1 }) :
    Market Φ ℚ :=
  fun d => if h : d < n then (prev d h).1 else fun _ => 0

omit [DecidableEq Φ] in
theorem stepHist_01 (n : ℕ) (prev : ∀ d, d < n → { V : Φ → ℚ // ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1 }) :
    ∀ d φ, 0 ≤ stepHist n prev d φ ∧ stepHist n prev d φ ≤ 1 := fun d φ => by
  unfold stepHist
  split_ifs with h
  · exact (prev d h).2 φ
  · exact ⟨le_rfl, zero_le_one⟩

/-- Single recursion step of `buildLIA`, factored out so `WellFounded.fix_eq` unfolds cleanly. -/
noncomputable def stepLIA {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (enum : ℕ → ExprStrategy Φ ℚ)
    (n : ℕ) (prev : ∀ d, d < n → { V : Φ → ℚ // ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1 }) :
    { V : Φ → ℚ // ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1 } :=
  let hex := exists_lia_step FP hW0 enum (stepHist n prev) (stepHist_01 n prev) n
  ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

theorem stepLIA_spec {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (enum : ℕ → ExprStrategy Φ ℚ)
    (n : ℕ) (prev : ∀ d, d < n → { V : Φ → ℚ // ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1 })
    (w : World) (hw : ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    portfolioProfit (fun _ => (stepLIA FP hW0 enum n prev).1) eval
      (tradingFirmDay FP enum (stepHist n prev) n (stepLIA FP hW0 enum n prev).1) w n ≤
      ((1 / 2 : ℚ)) ^ (n + 1) := by
  dsimp only [stepLIA]
  exact (Classical.choose_spec
    (exists_lia_step FP hW0 enum (stepHist n prev) (stepHist_01 n prev) n)).2 w hw

/-- Causal bridge: `tradingFirmTrader` against a full market `P` agrees on day `n` with
`tradingFirmDay` on any history `hist` matching `P` on days `< n`. -/
theorem tradingFirmTrader_eq_tradingFirmDay {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval) (enum : ℕ → ExprStrategy Φ ℚ)
    (P hist : Market Φ ℚ) (n : ℕ) (hpast : ∀ d < n, hist d = P d) :
    tradingFirmTrader (fun j => shiftTrader j ((enum j).toTrader P))
      (fun k b => budgeterTrader FP (enum k) k ((b + 1 : ℕ) : ℚ) P)
      (EfficiencyClass.l1Cutoff enum) n =
    tradingFirmDay FP enum hist n (P n) := by
  unfold tradingFirmTrader tradingFirmDay
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun b _ => ?_
    refine congrArg (((1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (b + 1)) • ·) ?_
    unfold budgeterTrader
    exact (budgeterPort_causal FP (enum k) k ((b + 1 : ℕ) : ℚ) n (P n) hpast).symm
  · refine congrArg
      (((1 / 2 : ℚ) ^ (k + 1) * (1 / 2 : ℚ) ^ (EfficiencyClass.l1Cutoff enum n + 1)) • ·) ?_
    simp only [shiftTrader, hkn, ↓reduceIte, ExprStrategy.toTrader]
    refine ((enum k).day n).toPortfolio_causal fun d hd => ?_
    have hdn : d ≤ n := le_trans hd ((enum k).causal n)
    by_cases heq : d = n
    · subst heq; simp [spliceMarket]
    · rw [spliceMarket_eq_of_lt _ _ _ (lt_of_le_of_ne hdn heq),
        hpast d (lt_of_le_of_ne hdn heq)]

/-- Day-by-day recursive construction of the `[0, 1]`-valued `LIA` market over `ℚ`! -/
noncomputable def buildLIA {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (enum : ℕ → ExprStrategy Φ ℚ) (n : ℕ) :
    { V : Φ → ℚ // ∀ φ, 0 ≤ V φ ∧ V φ ≤ 1 } :=
  WellFounded.fix Nat.lt_wfRel.wf (stepLIA FP hW0 enum) n

end LIAExistence

section PublicTheorems

variable {Φ World : Type*}

/-- **FLAGSHIP THEOREM (`lia_exists_over_rat`, 100% `ℝ`-Free Existence of `LIA` over `ℚ`)**:
For ANY claim type `Φ`, ANY `WorldStream` with `[0, 1]`-valued worlds admitting finite
projections (`FiniteProjectionStream W eval`), and ANY `EfficiencyClass Φ ℚ`, there exists a
`[0, 1]`-valued rational market `P : Market Φ ℚ` that is a **Logical Inductor** against every
strategy in `E` (`IsLogicalInductorStream W eval (E.toTraderClass P) P`)! -/
theorem lia_exists_over_rat {W : WorldStream World} {eval : World → Φ → ℚ}
    (FP : FiniteProjectionStream W eval)
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (E : EfficiencyClass Φ ℚ) :
    ∃ P : Market Φ ℚ,
      (∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) ∧
      IsLogicalInductorStream W eval (E.toTraderClass P) P := by
  classical
  obtain ⟨enum, hcover⟩ := E.countable_cover
  let recP := buildLIA FP hW0 enum
  let P : Market Φ ℚ := fun n => (recP n).1
  have hP01 : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1 := fun d φ => (recP d).2 φ
  refine ⟨P, hP01, ?_⟩
  let B : ℕ → ℕ → Trader Φ ℚ := fun k b => budgeterTrader FP (enum k) k ((b + 1 : ℕ) : ℚ) P
  refine E.lia_is_logical_inductor_of_efficiencyClass_clean enum hcover hP01 hW0 B
    (fun k b => budgeter_isBudgeted FP (enum k) k (by positivity) P)
    (fun k b n hnk => budgeterTrader_zero_of_lt FP (enum k) k ((b + 1 : ℕ) : ℚ) P hnk)
    ?_
  -- Verify the `MarketMaker` bound on day `n`:
  intro n w hw
  have hspec :
      portfolioProfit (fun _ => P n) eval
        (tradingFirmDay FP enum (stepHist n (fun d _ => recP d)) n (P n)) w n ≤
        ((1 / 2 : ℚ)) ^ (n + 1) := by
    have hunfold : recP n = stepLIA FP hW0 enum n (fun d _ => recP d) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf (stepLIA FP hW0 enum) n
    have hPn : P n = (stepLIA FP hW0 enum n (fun d _ => recP d)).1 :=
      congrArg Subtype.val hunfold
    rw [hPn]
    exact stepLIA_spec FP hW0 enum n (fun d _ => recP d) w (hW0 w (W.anti (Nat.zero_le n) hw))
  have hpast : ∀ d < n, stepHist n (fun d _ => recP d) d = P d := fun d hd => by
    simp [stepHist, hd, P]
  have htf_eq := tradingFirmTrader_eq_tradingFirmDay FP enum P
    (stepHist n (fun d _ => recP d)) n hpast
  have hprof_eq :
      dayProfit P eval
        (tradingFirmTrader (fun j => shiftTrader j ((enum j).toTrader P)) B
          (EfficiencyClass.l1Cutoff enum)) w n =
      portfolioProfit (fun _ => P n) eval
        (tradingFirmDay FP enum (stepHist n (fun d _ => recP d)) n (P n)) w n := by
    unfold dayProfit
    rw [htf_eq]
    rfl
  rw [hprof_eq]
  exact hspec

/-- **Boolean-World Corollary (`lia_exists_boolean_worlds`)**:
For ANY Boolean-valued `WorldStream` (`eval w φ ∈ {0, 1}`, covering all propositional deductive
processes `PC(D_n)`, `NatKripke`, `DiagPropWorld`, `DiagDecProof`, etc.) and ANY
`EfficiencyClass Φ ℚ`, there exists a `[0, 1]`-valued rational Logical Inductor `P : Market Φ ℚ`! -/
theorem lia_exists_boolean_worlds {W : WorldStream World} {eval : World → Φ → ℚ}
    (hbool : ∀ w ∈ W.atDay 0, ∀ φ, eval w φ = 0 ∨ eval w φ = 1)
    (E : EfficiencyClass Φ ℚ) :
    ∃ P : Market Φ ℚ,
      (∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) ∧
      IsLogicalInductorStream W eval (E.toTraderClass P) P := by
  have hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1 := by
    intro w hw φ
    rcases hbool w hw φ with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  exact lia_exists_over_rat (FiniteProjectionStream.ofBoolean hbool) hW0 E

/-- **Finite-World Corollary (`lia_exists_finite_worlds`)**:
For ANY finite-world `[0, 1]`-valued `WorldStream` (`[Finite World]`) and ANY
`EfficiencyClass Φ ℚ`, there exists a `[0, 1]`-valued rational Logical Inductor `P : Market Φ ℚ`! -/
theorem lia_exists_finite_worlds [Finite World] {W : WorldStream World} {eval : World → Φ → ℚ}
    (hW0 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (E : EfficiencyClass Φ ℚ) :
    ∃ P : Market Φ ℚ,
      (∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) ∧
      IsLogicalInductorStream W eval (E.toTraderClass P) P :=
  lia_exists_over_rat (@FiniteProjectionStream.ofFiniteWorld _ _ (Fintype.ofFinite World) W eval)
    hW0 E

end PublicTheorems

end Rati.LogicalInduction.Existence
