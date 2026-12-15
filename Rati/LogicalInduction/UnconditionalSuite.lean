/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.BudgetedOnline
import Rati.LogicalInduction.Polish

/-!
# Full Unconditional Garrabrant §4 Suite inside `ExprStrategy` (`UnconditionalSuite.lean`)

This module implements **#2** of the post-§2.6 roadmap, lifting the remaining Section 4 properties
of Garrabrant et al. (`arXiv:1609.03543`) — **Kelly Feedback Unbiasedness, Calibration,
Pseudorandom Frequency Learning, Self-Trust / No Expected Net Update, Preemptive Learning, and
Persistence of Knowledge** — natively into continuous stateful `ExprStrategy`s over `ℚ` (zero
`Option ℕ`, zero `decide`, zero `ℝ`) and combining them with `completeEfficiencyClass` and
`lossBudgeted` into an **unconditional end-to-end Full-§4 Logical Induction Existence Theorem**:

## Main Results

1. **§1 Continuous Kelly Feedback, Calibration, & Pseudorandom Frequencies (`ExprStrategy`)**:
   * `kellyWealthFeat`, `kellyBetFeat`, **`ctsKellyStrategy`** & dual **`ctsKellyNegStrategy`**:
     exact polynomial `ExpressibleFeature` realizations of `Polish.kellyTrader`
     (`ctsKellyStrategy_toTrader_eq`, `ctsKellyNegStrategy_toTrader_eq`).
   * **`expr_kelly_unbiasedness_lower`**, **`expr_kelly_unbiasedness_upper`**,
     **`expr_kelly_unbiasedness`** (two-sided `|weightedBias| < δ`), **`ctsCalibBandFeat`** &
     **`expr_calibration_from_feedback`**, and **`expr_learning_pseudorandom_frequencies_lower`**.

2. **§2 Continuous Self-Trust / No Expected Net Update (`ctsSelfTrustStrategy`)**:
   * Continuous open-stake semaphore `stStakeFeat` with
     `open_n = ∑_{k < n, n ≤ max (f k) (reveal k)} α_k` and
     `α_n = max 0 (1 - open_n) * ctsIndGt (ε/2) (P n (futExp n) - P n (X n)) (ε/2)`.
   * Proves `stOpen_le_one`, universal `-2` downside safety, and
     **`expr_no_expected_net_update_upper`**, **`expr_no_expected_net_update_lower`**, and
     **`expr_no_expected_net_update`** (`|P n (X n) - P n (futExp n)| < ε` eventually) purely inside
     `ExprStrategy`!

3. **§3 Continuous Preemptive Learning (`ctsPreemptStrategy`)**:
   * Continuous diagonal holding semaphore (`preemptRemFeat`) tracking open holdings `rem_j(n)`
     across all `j < n` natively inside `ExpressibleFeature` (`∑ rem_j ≤ 1` always, universal `-1`
     downside safety in every `[0, 1]` world).
   * Proves **`expr_preemptive_learning_lower`** and **`expr_preemptive_learning_upper`** purely
     inside `ExprStrategy`!

4. **§4 Continuous Persistence of Knowledge (`ctsPersistStrategy`)**:
   * Continuous greedy-fold semaphore across `k ≤ n` (`persistRemFeat`, `persistShortFold`) with
     universal `-1` downside safety in every `[0, 1]` world.
   * Proves **`expr_persistence_of_knowledge_upper`**, **`expr_persistence_of_knowledge_lower`**,
     and **`expr_persistence_of_knowledge`** (`∀ m ≥ n, |P m (φ n) - p n| < ε` eventually) purely
     inside `ExprStrategy`!

5. **§5 `lossBudgeted` Safety Bridge & Unconditional Full-§4 `LIA` Existence**:
   * `lossBudgeted_not_exploits_of_isLI`: `lossBudgeted B S` automatically stays unexploitable and
     inherits `-B` universal downside safety.
   * `CountableSection4Pool Φ`, **`fullSection4EfficiencyClass pool`**,
     **`SatisfiesFullSection4LIA`**, and **`unconditional_full_section4_lia_exists`** /
     **`unconditional_full_section4_lia_exists_boolean`**:
     produces a SINGLE rational market `P : Market Φ ℚ` satisfying ALL 10 properties of
     `SatisfiesCompleteLIA` PLUS Preemptive Learning, Persistence of Knowledge, Self-Trust / No
     Expected Net Update, Kelly Feedback Unbiasedness, Calibration, and Pseudorandom Frequency
     Learning — with ZERO trader-membership hypotheses and ZERO `ℝ`!
-/

namespace Rati.LogicalInduction.UnconditionalSuite

open scoped BigOperators
open Rati.Math Rati.LogicalInduction Rati.LogicalInduction.Existence
open Rati.LogicalInduction.Complete Rati.LogicalInduction.BudgetedOnline

/-! ## §0 List-to-Portfolio Helper Lemmas -/

section ListPortfolioHelpers

variable {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
theorem dayStrategy_toPortfolio_append (P : Market Φ R)
    (l₁ l₂ : List (Φ × ExpressibleFeature Φ R)) :
    (DayStrategy.mk (l₁ ++ l₂)).toPortfolio P =
      (DayStrategy.mk l₁).toPortfolio P + (DayStrategy.mk l₂).toPortfolio P := by
  induction l₁ with
  | nil => simp [DayStrategy.toPortfolio]
  | cons p ps ih =>
    simp only [List.cons_append, DayStrategy.toPortfolio, List.foldr_cons] at ih ⊢
    rw [ih, add_assoc]

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem dayStrategy_rank_append (l₁ l₂ : List (Φ × ExpressibleFeature Φ R)) :
    (DayStrategy.mk (l₁ ++ l₂)).rank =
      max (DayStrategy.mk l₁).rank (DayStrategy.mk l₂).rank := by
  induction l₁ with
  | nil => simp [DayStrategy.rank]
  | cons p ps ih =>
    simp only [List.cons_append, DayStrategy.rank, List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem dayStrategy_rank_le_of_forall (l : List (Φ × ExpressibleFeature Φ R)) (n : ℕ)
    (h : ∀ p ∈ l, p.2.rank ≤ n) : (DayStrategy.mk l).rank ≤ n := by
  induction l with
  | nil => simp [DayStrategy.rank]
  | cons p ps ih =>
    simp only [DayStrategy.rank, List.foldr_cons, max_le_iff]
    exact ⟨h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

omit [IsStrictOrderedRing R] in
theorem dayStrategy_toPortfolio_flatMap_range (P : Market Φ R) (m : ℕ)
    (g : ℕ → List (Φ × ExpressibleFeature Φ R)) :
    (DayStrategy.mk ((List.range m).flatMap g)).toPortfolio P =
      ∑ i ∈ Finset.range m, (DayStrategy.mk (g i)).toPortfolio P := by
  induction m with
  | zero => simp [DayStrategy.toPortfolio]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, dayStrategy_toPortfolio_append, ih,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Finset.sum_range_succ]

omit [IsStrictOrderedRing R] in
theorem dayStrategy_toPortfolio_single (P : Market Φ R) (φ : Φ) (f : ExpressibleFeature Φ R) :
    (DayStrategy.mk [(φ, f)]).toPortfolio P = Finsupp.single φ (f.eval P) := by
  simp [DayStrategy.toPortfolio]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem portfolioProfit_finset_sum {World ι : Type*} (P : Market Φ R) (eval : World → Φ → R)
    (s : Finset ι) (g : ι → Portfolio Φ R) (w : World) (n : ℕ) :
    portfolioProfit P eval (∑ i ∈ s, g i) w n = ∑ i ∈ s, portfolioProfit P eval (g i) w n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [portfolioProfit_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, portfolioProfit_add, ih, Finset.sum_insert ha]

theorem mem_of_mem_zipWith {α β γ : Type*} {f : α → β → γ} {l₁ : List α} {l₂ : List β} {c : γ}
    (h : c ∈ List.zipWith f l₁ l₂) : ∃ a ∈ l₁, ∃ b ∈ l₂, f a b = c := by
  induction l₁ generalizing l₂ with
  | nil => cases h
  | cons x xs ih =>
    cases l₂ with
    | nil => cases h
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h'
      · exact ⟨x, List.mem_cons_self, y, List.mem_cons_self, rfl⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := ih h'
        exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab⟩

theorem mem_of_mem_zipIdx {α : Type*} {ls : List α} {off : ℕ} {a : α} {i : ℕ}
    (h : (a, i) ∈ ls.zipIdx off) : a ∈ ls := by
  induction ls generalizing off with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with h1 | h2
    · cases h1; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h2)

theorem ctsIndLt_eq_one_of_le {δ x c : R} (hδ : 0 < δ) (h : x ≤ c - δ) :
    ctsIndLt δ x c = 1 := by
  unfold ctsIndLt
  exact ctsIndGt_eq_one_of_ge hδ (by linarith)

theorem ctsIndLt_eq_zero_of_ge {δ x c : R} (hδ : 0 < δ) (h : c ≤ x) :
    ctsIndLt δ x c = 0 := by
  unfold ctsIndLt
  exact ctsIndGt_eq_zero_of_le hδ (by linarith)

omit [IsStrictOrderedRing R] in
theorem list_map_eval_sum_eq_finset_sum (P : Market Φ R) (ls : List (ExpressibleFeature Φ R))
    {m : ℕ} (hm : ls.length = m) :
    (ls.map fun f => f.eval P).sum =
      ∑ j ∈ Finset.range m, if h : j < m then (ls[j]'(hm.symm ▸ h)).eval P else 0 := by
  subst hm
  induction ls with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
      Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    rw [ih, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl

/-- Sum of a `List (ExpressibleFeature Φ R)` as a single `ExpressibleFeature Φ R`. -/
def sumFeat : List (ExpressibleFeature Φ R) → ExpressibleFeature Φ R
  | [] => .const 0
  | f :: fs => .add f (sumFeat fs)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sumFeat_rank_le (ls : List (ExpressibleFeature Φ R)) {n : ℕ}
    (h : ∀ f ∈ ls, f.rank ≤ n) : (sumFeat ls).rank ≤ n := by
  induction ls with
  | nil => simp [sumFeat, ExpressibleFeature.rank]
  | cons f fs ih =>
    simp only [sumFeat, ExpressibleFeature.rank, max_le_iff]
    exact ⟨h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

omit [IsStrictOrderedRing R] in
theorem sumFeat_eval (P : Market Φ R) (ls : List (ExpressibleFeature Φ R)) :
    (sumFeat ls).eval P = (ls.map fun f => f.eval P).sum := by
  induction ls with
  | nil => simp [sumFeat, ExpressibleFeature.eval]
  | cons f fs ih => simp [sumFeat, ExpressibleFeature.eval, ih]

/-- Continuous `[a, b]`-band indicator feature `ctsIndGt δ x (a - δ) * ctsIndLt δ x (b + δ)`:
lies in `[0, 1]`, equals `1` on `[a, b]`, and equals `0` outside `(a - δ, b + δ)`! -/
def ctsIndBandFeat (a b δ : R) (x : ExpressibleFeature Φ R) : ExpressibleFeature Φ R :=
  .mul (ExpressibleFeature.ctsIndGtFeature δ x (.const (a - δ)))
    (ExpressibleFeature.ctsIndLtFeature δ x (.const (b + δ)))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem ctsIndBandFeat_rank_le (a b δ : R) (x : ExpressibleFeature Φ R) {n : ℕ}
    (hx : x.rank ≤ n) : (ctsIndBandFeat a b δ x).rank ≤ n := by
  simp only [ctsIndBandFeat, ExpressibleFeature.rank, ExpressibleFeature.ctsIndLtFeature,
    ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
  omega

theorem ctsIndBandFeat_eval (P : Market Φ R) (a b δ : R) (x : ExpressibleFeature Φ R) :
    (ctsIndBandFeat a b δ x).eval P =
      ctsIndGt δ (x.eval P) (a - δ) * ctsIndLt δ (x.eval P) (b + δ) := by
  simp [ctsIndBandFeat, ExpressibleFeature.eval, ExpressibleFeature.ctsIndLtFeature,
    ExpressibleFeature.eval_ctsIndGtFeature, ctsIndLt]

theorem ctsIndBandFeat_bounds (P : Market Φ R) (a b δ : R) (x : ExpressibleFeature Φ R) :
    0 ≤ (ctsIndBandFeat a b δ x).eval P ∧ (ctsIndBandFeat a b δ x).eval P ≤ 1 := by
  rw [ctsIndBandFeat_eval]
  have h1 := ctsIndGt_nonneg δ (x.eval P) (a - δ)
  have h2 := ctsIndGt_le_one δ (x.eval P) (a - δ)
  have h3 : 0 ≤ ctsIndLt δ (x.eval P) (b + δ) := ctsIndGt_nonneg ..
  have h4 : ctsIndLt δ (x.eval P) (b + δ) ≤ 1 := ctsIndGt_le_one ..
  exact ⟨mul_nonneg h1 h3, by nlinarith⟩

theorem ctsIndBandFeat_eq_one_of_mem (P : Market Φ R) {a b δ : R} (hδ : 0 < δ)
    {x : ExpressibleFeature Φ R} (hlo : a ≤ x.eval P) (hhi : x.eval P ≤ b) :
    (ctsIndBandFeat a b δ x).eval P = 1 := by
  rw [ctsIndBandFeat_eval,
    ctsIndGt_eq_one_of_ge hδ (by linarith),
    ctsIndLt_eq_one_of_le hδ (by linarith), one_mul]

/-- Tail divergence helper: if `0 ≤ a k` for all `k` and `∀ M, ∃ K, M < ∑_{k < K} a k` fails,
then `∃ B, ∀ K, ∑_{k < K} a k ≤ B` and for every `η > 0` there is `K₀` whose tail sums `< η`. -/
theorem exists_tail_lt_of_bounded [Archimedean R] {a : ℕ → R}
    (hbdd : ∃ B : R, ∀ K : ℕ, ∑ k ∈ Finset.range K, a k ≤ B) {η : R} (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∑ k ∈ Finset.Ico K₀ K, a k < η := by
  rcases hbdd with ⟨B, hB⟩
  by_contra hnot
  push Not at hnot
  have hstep : ∀ n : ℕ, ∃ K : ℕ, (n : R) * η ≤ ∑ k ∈ Finset.range K, a k := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rcases ih with ⟨K, hK⟩
      obtain ⟨K', hKK', htail⟩ := hnot K
      refine ⟨K', ?_⟩
      have hsplit : ∑ k ∈ Finset.range K', a k =
          (∑ k ∈ Finset.range K, a k) + ∑ k ∈ Finset.Ico K K', a k :=
        (Finset.sum_range_add_sum_Ico a hKK').symm
      rw [hsplit, Nat.cast_succ, add_mul, one_mul]
      linarith
  obtain ⟨m, hm⟩ := Archimedean.arch (max B 0 + 1) hη
  obtain ⟨K, hK⟩ := hstep m
  have hm' : max B 0 + 1 ≤ (m : R) * η := by simpa [nsmul_eq_mul] using hm
  linarith [hB K, le_max_left B 0]

end ListPortfolioHelpers

/-! ## §1 Continuous Kelly Feedback, Calibration, & Pseudorandom Frequencies (`ExprStrategy`) -/

section ContinuousKelly

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Expressible polynomial realization of `Polish.kellyWealth`. -/
def kellyWealthFeat (φ : ℕ → Φ) (f : ℕ → ℕ) (wt : ℕ → ExpressibleFeature Φ R) (ε : R) :
    ℕ → ExpressibleFeature Φ R
  | 0 => .const 1
  | i + 1 =>
    .mul (kellyWealthFeat φ f wt ε i)
      (.add (.const 1)
        (.mul (.mul (.const ε) (wt i))
          (ExpressibleFeature.sub (.price (f (i + 1)) (φ (f i))) (.price (f i) (φ (f i))))))

/-- Dual negated-market Kelly wealth feature for `Pneg = 1 - P`:
`Pneg(f(i+1)) - Pneg(f i) = P(f i) - P(f(i+1))`. -/
def kellyWealthNegFeat (φ : ℕ → Φ) (f : ℕ → ℕ) (wt : ℕ → ExpressibleFeature Φ R) (ε : R) :
    ℕ → ExpressibleFeature Φ R
  | 0 => .const 1
  | i + 1 =>
    .mul (kellyWealthNegFeat φ f wt ε i)
      (.add (.const 1)
        (.mul (.mul (.const ε) (wt i))
          (ExpressibleFeature.sub (.price (f i) (φ (f i))) (.price (f (i + 1)) (φ (f i))))))

def kellyBetFeat (φ : ℕ → Φ) (f : ℕ → ℕ) (wt : ℕ → ExpressibleFeature Φ R) (ε : R) (i : ℕ) :
    ExpressibleFeature Φ R :=
  .mul (.mul (.const ε) (kellyWealthFeat φ f wt ε i)) (wt i)

def kellyBetNegFeat (φ : ℕ → Φ) (f : ℕ → ℕ) (wt : ℕ → ExpressibleFeature Φ R) (ε : R) (i : ℕ) :
    ExpressibleFeature Φ R :=
  .mul (.mul (.const ε) (kellyWealthNegFeat φ f wt ε i)) (wt i)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem kellyWealthFeat_rank_le (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f)
    (wt : ℕ → ExpressibleFeature Φ R) (hwt_r : ∀ i, (wt i).rank ≤ f i) (ε : R) (i : ℕ) :
    (kellyWealthFeat φ f wt ε i).rank ≤ f i := by
  induction i with
  | zero => simp [kellyWealthFeat, ExpressibleFeature.rank]
  | succ i ih =>
    have hlt : f i < f (i + 1) := hf (Nat.lt_succ_self i)
    have hrw := hwt_r i
    simp only [kellyWealthFeat, ExpressibleFeature.rank, ExpressibleFeature.rank_sub, max_le_iff]
    omega

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem kellyWealthNegFeat_rank_le (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f)
    (wt : ℕ → ExpressibleFeature Φ R) (hwt_r : ∀ i, (wt i).rank ≤ f i) (ε : R) (i : ℕ) :
    (kellyWealthNegFeat φ f wt ε i).rank ≤ f i := by
  induction i with
  | zero => simp [kellyWealthNegFeat, ExpressibleFeature.rank]
  | succ i ih =>
    have hlt : f i < f (i + 1) := hf (Nat.lt_succ_self i)
    have hrw := hwt_r i
    simp only [kellyWealthNegFeat, ExpressibleFeature.rank, ExpressibleFeature.rank_sub, max_le_iff]
    omega

omit [IsStrictOrderedRing R] in
theorem kellyWealthFeat_eval (P : Market Φ R) (φ : ℕ → Φ) (f : ℕ → ℕ)
    (wt : ℕ → ExpressibleFeature Φ R) (ε : R) (i : ℕ) :
    (kellyWealthFeat φ f wt ε i).eval P = kellyWealth P φ f (fun j => (wt j).eval P) ε i := by
  induction i with
  | zero => simp [kellyWealthFeat, kellyWealth, ExpressibleFeature.eval]
  | succ i ih =>
    simp [kellyWealthFeat, kellyWealth, ExpressibleFeature.eval, ExpressibleFeature.eval_sub, ih]

omit [IsStrictOrderedRing R] in
theorem kellyWealthNegFeat_eval (P : Market Φ R) (φ : ℕ → Φ) (f : ℕ → ℕ)
    (wt : ℕ → ExpressibleFeature Φ R) (ε : R) (i : ℕ) :
    (kellyWealthNegFeat φ f wt ε i).eval P =
      kellyWealth (fun m χ => 1 - P m χ) φ f (fun j => (wt j).eval P) ε i := by
  induction i with
  | zero => simp [kellyWealthNegFeat, kellyWealth, ExpressibleFeature.eval]
  | succ i ih =>
    simp only [kellyWealthNegFeat, kellyWealth, ExpressibleFeature.eval,
      ExpressibleFeature.eval_sub, ih]
    ring

/-- **Continuous Stateful Kelly Feedback `ExprStrategy` (`ctsKellyStrategy`)**:
Evaluates identically to `Polish.kellyTrader` on every day `n`! -/
def ctsKellyStrategy (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f)
    (wt : ℕ → ExpressibleFeature Φ R) (hwt_r : ∀ i, (wt i).rank ≤ f i) (ε : R) :
    ExprStrategy Φ R where
  day n :=
    ⟨((List.range (n + 1)).flatMap fun i =>
        if f i = n then [(φ (f i), kellyBetFeat φ f wt ε i)] else []) ++
     ((List.range (n + 1)).flatMap fun i =>
        if f (i + 1) = n then [(φ (f i), .mul (.const (-1)) (kellyBetFeat φ f wt ε i))] else [])⟩
  causal n := by
    rw [dayStrategy_rank_append, max_le_iff]
    constructor
    · refine dayStrategy_rank_le_of_forall _ n fun p hp => ?_
      rcases List.mem_flatMap.mp hp with ⟨i, _, hp'⟩
      split_ifs at hp' with hfi
      · rcases List.mem_singleton.mp hp' with rfl
        have hr1 := kellyWealthFeat_rank_le φ f hf wt hwt_r ε i
        have hr2 := hwt_r i
        simp only [kellyBetFeat, ExpressibleFeature.rank, max_le_iff]; omega
      · cases hp'
    · refine dayStrategy_rank_le_of_forall _ n fun p hp => ?_
      rcases List.mem_flatMap.mp hp with ⟨i, _, hp'⟩
      split_ifs at hp' with hfi1
      · rcases List.mem_singleton.mp hp' with rfl
        have hr1 := kellyWealthFeat_rank_le φ f hf wt hwt_r ε i
        have hr2 := hwt_r i
        have hlt : f i < f (i + 1) := hf (Nat.lt_succ_self i)
        simp only [kellyBetFeat, ExpressibleFeature.rank, max_le_iff]; omega
      · cases hp'

/-- Dual negated-market Kelly `ExprStrategy` (`ctsKellyNegStrategy`) for upper unbiasedness. -/
def ctsKellyNegStrategy (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f)
    (wt : ℕ → ExpressibleFeature Φ R) (hwt_r : ∀ i, (wt i).rank ≤ f i) (ε : R) :
    ExprStrategy Φ R where
  day n :=
    ⟨((List.range (n + 1)).flatMap fun i =>
        if f i = n then [(φ (f i), .mul (.const (-1)) (kellyBetNegFeat φ f wt ε i))] else []) ++
     ((List.range (n + 1)).flatMap fun i =>
        if f (i + 1) = n then [(φ (f i), kellyBetNegFeat φ f wt ε i)] else [])⟩
  causal n := by
    rw [dayStrategy_rank_append, max_le_iff]
    constructor
    · refine dayStrategy_rank_le_of_forall _ n fun p hp => ?_
      rcases List.mem_flatMap.mp hp with ⟨i, _, hp'⟩
      split_ifs at hp' with hfi
      · rcases List.mem_singleton.mp hp' with rfl
        have hr1 := kellyWealthNegFeat_rank_le φ f hf wt hwt_r ε i
        have hr2 := hwt_r i
        simp only [kellyBetNegFeat, ExpressibleFeature.rank, max_le_iff]; omega
      · cases hp'
    · refine dayStrategy_rank_le_of_forall _ n fun p hp => ?_
      rcases List.mem_flatMap.mp hp with ⟨i, _, hp'⟩
      split_ifs at hp' with hfi1
      · rcases List.mem_singleton.mp hp' with rfl
        have hr1 := kellyWealthNegFeat_rank_le φ f hf wt hwt_r ε i
        have hr2 := hwt_r i
        have hlt : f i < f (i + 1) := hf (Nat.lt_succ_self i)
        simp only [kellyBetNegFeat, ExpressibleFeature.rank, max_le_iff]; omega
      · cases hp'

theorem ctsKellyStrategy_toTrader_eq (P : Market Φ R) (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f)
    (wt : ℕ → ExpressibleFeature Φ R) (hwt_r : ∀ i, (wt i).rank ≤ f i) (ε : R) :
    (ctsKellyStrategy φ f hf wt hwt_r ε).toTrader P =
      kellyTrader P φ f (fun i => (wt i).eval P) ε := by
  funext n
  unfold ExprStrategy.toTrader ctsKellyStrategy kellyTrader
  dsimp only
  rw [dayStrategy_toPortfolio_append, dayStrategy_toPortfolio_flatMap_range,
    dayStrategy_toPortfolio_flatMap_range]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [dayStrategy_toPortfolio_single]
      simp [kellyBetFeat, kellyBet, ExpressibleFeature.eval, kellyWealthFeat_eval]
    · simp [DayStrategy.toPortfolio]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [dayStrategy_toPortfolio_single]
      simp [kellyBetFeat, kellyBet, ExpressibleFeature.eval, kellyWealthFeat_eval]
    · simp [DayStrategy.toPortfolio]

theorem ctsKellyNegStrategy_toTrader_eq (P : Market Φ R) (φ : ℕ → Φ) (f : ℕ → ℕ)
    (hf : StrictMono f) (wt : ℕ → ExpressibleFeature Φ R) (hwt_r : ∀ i, (wt i).rank ≤ f i)
    (ε : R) :
    (ctsKellyNegStrategy φ f hf wt hwt_r ε).toTrader P =
      fun n => -(kellyTrader (fun m χ => 1 - P m χ) φ f (fun i => (wt i).eval P) ε n) := by
  funext n
  unfold ExprStrategy.toTrader ctsKellyNegStrategy kellyTrader
  dsimp only
  rw [dayStrategy_toPortfolio_append, dayStrategy_toPortfolio_flatMap_range,
    dayStrategy_toPortfolio_flatMap_range, neg_add, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [dayStrategy_toPortfolio_single, ← Finsupp.single_neg]
      simp [kellyBetNegFeat, kellyBet, ExpressibleFeature.eval, kellyWealthNegFeat_eval]
    · simp [DayStrategy.toPortfolio]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [dayStrategy_toPortfolio_single, ← Finsupp.single_neg, neg_neg]
      simp [kellyBetNegFeat, kellyBet, ExpressibleFeature.eval, kellyWealthNegFeat_eval]
    · simp [DayStrategy.toPortfolio]

/-- **Kelly Feedback Unbiasedness (Two-Sided) inside `ExprStrategy` (`expr_kelly_unbiasedness`)**:
Under good feedback along schedule `f`, `|∑_{j < k} wt_j * (P (f j) (φ (f j)) - truth (f j))| <
δ * ∑_{j < k} wt_j` eventually! -/
theorem expr_kelly_unbiasedness [FloorRing R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f)
    (wt : ℕ → ExpressibleFeature Φ R) (hwt_r : ∀ i, (wt i).rank ≤ f i)
    (truth : ℕ → R)
    (hwt : ∀ j, 0 ≤ (wt j).eval P ∧ (wt j).eval P ≤ 1)
    (hdiv : ∀ M : R, ∃ K : ℕ, M < ∑ j ∈ Finset.range K, (wt j).eval P)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (htruth : ∀ n, 0 ≤ truth n ∧ truth n ≤ 1)
    {δ : R} (hδ : 0 < δ)
    (hfb : ∃ J : ℕ, ∀ j ≥ J, |P (f (j + 1)) (φ (f j)) - truth (f j)| ≤ min (δ / 4) (1 / 4))
    (hmem_lo : ctsKellyStrategy φ f hf wt hwt_r (min (δ / 4) (1 / 4)) ∈ E.strategies)
    (hmem_hi : ctsKellyNegStrategy φ f hf wt hwt_r (min (δ / 4) (1 / 4)) ∈ E.strategies) :
    ∃ K : ℕ, ∀ k ≥ K,
      |∑ j ∈ Finset.range k, (wt j).eval P * (P (f j) (φ (f j)) - truth (f j))| <
        δ * ∑ j ∈ Finset.range k, (wt j).eval P := by
  have hmem₁ : kellyTrader P φ f (fun j => (wt j).eval P) (min (δ / 4) (1 / 4)) ∈
      E.toTraderClass P :=
    ⟨ctsKellyStrategy φ f hf wt hwt_r (min (δ / 4) (1 / 4)), hmem_lo,
      (ctsKellyStrategy_toTrader_eq P φ f hf wt hwt_r (min (δ / 4) (1 / 4))).symm⟩
  have hmem₂ : (fun n => -(kellyTrader (fun m χ => 1 - P m χ) φ f
      (fun j => (wt j).eval P) (min (δ / 4) (1 / 4)) n)) ∈ E.toTraderClass P :=
    ⟨ctsKellyNegStrategy φ f hf wt hwt_r (min (δ / 4) (1 / 4)), hmem_hi,
      (ctsKellyNegStrategy_toTrader_eq P φ f hf wt hwt_r (min (δ / 4) (1 / 4))).symm⟩
  rcases hfb with ⟨J, hJ⟩
  obtain ⟨K₁, hK₁⟩ := kelly_unbiasedness_from_feedback_lower hW hLI φ f hf
    (fun j => (wt j).eval P) truth hwt hdiv hP hbounds htruth hδ
    ⟨J, fun j hj => by linarith [(abs_le.mp (hJ j hj)).1]⟩ hmem₁
  obtain ⟨K₂, hK₂⟩ := kelly_unbiasedness_from_feedback_upper hW hLI φ f hf
    (fun j => (wt j).eval P) truth hwt hdiv hP hbounds htruth hδ
    ⟨J, fun j hj => by linarith [(abs_le.mp (hJ j hj)).2]⟩ hmem₂
  refine ⟨max K₁ K₂, fun k hk => abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith [hK₁ k (le_trans (le_max_left K₁ K₂) hk)]
  · exact hK₂ k (le_trans (le_max_right K₁ K₂) hk)

/-- **Continuous Band Calibration inside `ExprStrategy` (`expr_calibration_from_feedback`)**:
Instantiates `expr_kelly_unbiasedness` with the continuous `[a, b]`-band weight feature
`wt j = ctsIndBandFeat a b r (.price (f j) (φ (f j)))`! -/
theorem expr_calibration_from_feedback [FloorRing R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f) (truth : ℕ → R)
    (a b r : R)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (htruth : ∀ n, 0 ≤ truth n ∧ truth n ≤ 1)
    {δ : R} (hδ : 0 < δ)
    (hfb : ∃ J : ℕ, ∀ j ≥ J, |P (f (j + 1)) (φ (f j)) - truth (f j)| ≤ min (δ / 4) (1 / 4))
    (hdiv : ∀ M : R, ∃ K : ℕ, M < ∑ j ∈ Finset.range K,
      (ctsIndBandFeat a b r (.price (f j) (φ (f j)))).eval P)
    (hmem_lo : ctsKellyStrategy φ f hf
      (fun j => ctsIndBandFeat a b r (.price (f j) (φ (f j))))
      (fun _ => ctsIndBandFeat_rank_le a b r _ le_rfl) (min (δ / 4) (1 / 4)) ∈ E.strategies)
    (hmem_hi : ctsKellyNegStrategy φ f hf
      (fun j => ctsIndBandFeat a b r (.price (f j) (φ (f j))))
      (fun _ => ctsIndBandFeat_rank_le a b r _ le_rfl) (min (δ / 4) (1 / 4)) ∈ E.strategies) :
    ∃ K : ℕ, ∀ k ≥ K,
      |∑ j ∈ Finset.range k,
        (ctsIndBandFeat a b r (.price (f j) (φ (f j)))).eval P *
          (P (f j) (φ (f j)) - truth (f j))| <
        δ * ∑ j ∈ Finset.range k,
          (ctsIndBandFeat a b r (.price (f j) (φ (f j)))).eval P :=
  expr_kelly_unbiasedness hW hLI φ f hf
    (fun j => ctsIndBandFeat a b r (.price (f j) (φ (f j))))
    (fun _ => ctsIndBandFeat_rank_le a b r _ le_rfl)
    truth (fun _ => ctsIndBandFeat_bounds P a b r _) hdiv hP hbounds htruth hδ hfb hmem_lo hmem_hi

/-- **Learning Pseudorandom Frequencies inside `ExprStrategy`**:
Lifts `Polish.learning_pseudorandom_frequencies_lower` directly into `ExprStrategy`! -/
theorem expr_learning_pseudorandom_frequencies_lower [FloorRing R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (φ : ℕ → Φ) (f : ℕ → ℕ) (hf : StrictMono f)
    (truth : ℕ → R) (p η : R) (hη : 0 < η)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (htruth : ∀ n, 0 ≤ truth n ∧ truth n ≤ 1)
    (hfb : ∃ J : ℕ, ∀ j ≥ J,
      truth (f j) - min (η / 16) (1 / 4) ≤ P (f (j + 1)) (φ (f j)))
    (hfreq :
      (∀ M : R, ∃ K : ℕ, M < ∑ j ∈ Finset.range K,
          ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2)) →
      ∀ K : ℕ, ∃ k ≥ K,
        (p - η / 4) * (∑ j ∈ Finset.range k,
            ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2)) ≤
          ∑ j ∈ Finset.range k,
            ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2) * truth (f j))
    (hmem : ctsKellyStrategy φ f hf
      (fun j => ExpressibleFeature.ctsIndLtFeature (η / 2) (.price (f j) (φ (f j)))
        (.const (p - η / 2)))
      (fun j => by
        simp only [ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.rank_ctsIndGtFeature,
          ExpressibleFeature.rank, max_le_iff]; omega)
      (min (η / 16) (1 / 4)) ∈ E.strategies) :
    ∃ K : ℕ, ∀ j ≥ K, p - η < P (f j) (φ (f j)) := by
  let wtF : ℕ → ExpressibleFeature Φ R := fun j =>
    ExpressibleFeature.ctsIndLtFeature (η / 2) (.price (f j) (φ (f j))) (.const (p - η / 2))
  have hwt_eval : (fun j => (wtF j).eval P) =
      fun j => ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2) := by
    funext j
    simp [wtF, ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.eval_ctsIndGtFeature,
      ExpressibleFeature.eval, ctsIndLt]
  have hmem_T : kellyTrader P φ f
      (fun j => ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2))
      (min (η / 16) (1 / 4)) ∈ E.toTraderClass P := by
    refine ⟨ctsKellyStrategy φ f hf wtF _ (min (η / 16) (1 / 4)), hmem, ?_⟩
    rw [ctsKellyStrategy_toTrader_eq, hwt_eval]
  exact learning_pseudorandom_frequencies_lower hW hLI φ f hf truth p η hη hP hbounds htruth
    hfb hfreq hmem_T

end ContinuousKelly

/-! ## §2 Continuous Self-Trust / No Expected Net Update (`ctsSelfTrustStrategy`) -/

section ContinuousSelfTrust

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Continuous open-stake semaphore for Self-Trust (`stStakeFeat`):
`open_n = ∑_{k < n, n ≤ max (f k) (reveal k)} α_k`,
`α_n = max 0 (1 - open_n) * ctsIndGt (ε / 2) (P n (futExp n) - P n (X n)) (ε / 2)`.
Guarantees total open unsettled stake `≤ 1` on EVERY day `N`! -/
def stStakeFeat (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) (n : ℕ) :
    ExpressibleFeature Φ R :=
  let openF := (List.finRange n).foldr
    (fun k acc =>
      if n ≤ max (f k.1) (reveal k.1) then
        .add (stStakeFeat X futExp f reveal ε k.1) acc
      else acc)
    (.const 0)
  .mul (.max (.const 0) (ExpressibleFeature.sub (.const 1) openF))
    (ExpressibleFeature.ctsIndGtFeature (ε / 2)
      (ExpressibleFeature.sub (.price n (futExp n)) (.price n (X n)))
      (.const (ε / 2)))
termination_by n
decreasing_by exact k.isLt

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem stStakeFeat_rank_le (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) (n : ℕ) :
    (stStakeFeat X futExp f reveal ε n).rank ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [stStakeFeat]
    have hopen :
        ((List.finRange n).foldr
          (fun (k : Fin n) (acc : ExpressibleFeature Φ R) =>
            if n ≤ max (f k.1) (reveal k.1) then
              ExpressibleFeature.add (stStakeFeat X futExp f reveal ε k.1) acc
            else acc)
          (ExpressibleFeature.const (0 : R))).rank ≤ n := by
      have haux : ∀ (ls : List (Fin n)),
          (ls.foldr
            (fun (k : Fin n) (acc : ExpressibleFeature Φ R) =>
              if n ≤ max (f k.1) (reveal k.1) then
                ExpressibleFeature.add (stStakeFeat X futExp f reveal ε k.1) acc
              else acc)
            (ExpressibleFeature.const (0 : R))).rank ≤ n := by
        intro ls
        induction ls with
        | nil => simp [ExpressibleFeature.rank]
        | cons k ks ihk =>
          simp only [List.foldr_cons]
          split_ifs
          · simp only [ExpressibleFeature.rank, max_le_iff]
            exact ⟨le_trans (ih k.1 k.isLt) (Nat.le_of_lt k.isLt), ihk⟩
          · exact ihk
      exact haux (List.finRange n)
    simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_sub,
      ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
    omega

/-- Evaluated continuous self-trust stake `α_n(P) = (stStakeFeat ... n).eval P`. -/
def stStake (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) (n : ℕ) : R :=
  (stStakeFeat X futExp f reveal ε n).eval P

/-- Sum of currently-unsettled earlier stakes at the start of day `n`. -/
def stOpen (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range n,
    if n ≤ max (f k) (reveal k) then stStake P X futExp f reveal ε k else 0

theorem stStake_eq (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) (n : ℕ) :
    stStake P X futExp f reveal ε n =
      max 0 (1 - stOpen P X futExp f reveal ε n) *
        ctsIndGt (ε / 2) (P n (futExp n) - P n (X n)) (ε / 2) := by
  unfold stStake
  conv_lhs => rw [stStakeFeat]
  simp only [ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
    ExpressibleFeature.eval_ctsIndGtFeature]
  have hopen_eq :
      ((List.finRange n).foldr
        (fun (k : Fin n) (acc : ExpressibleFeature Φ R) =>
          if n ≤ max (f k.1) (reveal k.1) then
            ExpressibleFeature.add (stStakeFeat X futExp f reveal ε k.1) acc
          else acc)
        (ExpressibleFeature.const (0 : R))).eval P = stOpen P X futExp f reveal ε n := by
    have hfold : ∀ (ls : List (Fin n)),
        (ls.foldr
          (fun (k : Fin n) (acc : ExpressibleFeature Φ R) =>
            if n ≤ max (f k.1) (reveal k.1) then
              ExpressibleFeature.add (stStakeFeat X futExp f reveal ε k.1) acc
            else acc)
          (ExpressibleFeature.const (0 : R))).eval P =
        (ls.map fun k =>
          if n ≤ max (f k.1) (reveal k.1) then stStake P X futExp f reveal ε k.1 else 0).sum := by
      intro ls
      induction ls with
      | nil => simp [ExpressibleFeature.eval]
      | cons k ks ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        split_ifs
        · simp only [ExpressibleFeature.eval, stStake, ih]
        · simp only [zero_add, ih]
    rw [hfold]
    unfold stOpen
    rw [← Fin.sum_univ_eq_sum_range]
    have hfin : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)).mpr ?_
      intro x; simp
    let F : Fin n → R := fun k =>
      if n ≤ max (f k.1) (reveal k.1) then stStake P X futExp f reveal ε k.1 else 0
    calc (List.map F (List.finRange n)).sum
        = (List.map F (Finset.univ : Finset (Fin n)).toList).sum := (hfin.map F).sum_eq.symm
      _ = ((Finset.univ : Finset (Fin n)).val.map F).sum := by rw [← Finset.coe_toList]; rfl
      _ = ∑ i : Fin n, F i := rfl
  rw [hopen_eq]

theorem stStake_nonneg (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) (n : ℕ) :
    0 ≤ stStake P X futExp f reveal ε n := by
  rw [stStake_eq]
  exact mul_nonneg (le_max_left 0 _) (ctsIndGt_nonneg ..)

/-- **5-Line Semaphore Invariant (`stActive_sum_le_one`)**:
At EVERY horizon `N`, total unsettled stake `∑_{k ≤ N, N ≤ max (f k) (reveal k)} α_k ≤ 1`! -/
theorem stActive_sum_le_one (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R)
    (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
      (if N ≤ max (f k) (reveal k) then stStake P X futExp f reveal ε k else 0) ≤ 1 := by
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    have h0 : stStake P X futExp f reveal ε 0 ≤ 1 := by
      rw [stStake_eq]
      have ho0 : stOpen P X futExp f reveal ε 0 = 0 := by simp [stOpen]
      rw [ho0, sub_zero, max_eq_right zero_le_one, one_mul]
      exact ctsIndGt_le_one ..
    split_ifs <;> linarith [stStake_nonneg P X futExp f reveal ε 0]
  | succ N ih =>
    have hopen_le : stOpen P X futExp f reveal ε (N + 1) ≤ 1 := by
      unfold stOpen
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) ih
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (Nat.le_of_succ_le h1)
      · exact stStake_nonneg P X futExp f reveal ε k
      · exact le_rfl
    have hα_le : stStake P X futExp f reveal ε (N + 1) ≤
        1 - stOpen P X futExp f reveal ε (N + 1) := by
      rw [stStake_eq]
      have hm : max 0 (1 - stOpen P X futExp f reveal ε (N + 1)) =
          1 - stOpen P X futExp f reveal ε (N + 1) := max_eq_right (by linarith)
      rw [hm]
      calc (1 - stOpen P X futExp f reveal ε (N + 1)) *
            ctsIndGt (ε / 2) (P (N + 1) (futExp (N + 1)) - P (N + 1) (X (N + 1))) (ε / 2)
          ≤ (1 - stOpen P X futExp f reveal ε (N + 1)) * 1 :=
            mul_le_mul_of_nonneg_left (ctsIndGt_le_one ..) (by linarith)
        _ = 1 - stOpen P X futExp f reveal ε (N + 1) := mul_one _
    rw [Finset.sum_range_succ]
    change stOpen P X futExp f reveal ε (N + 1) +
      (if N + 1 ≤ max (f (N + 1)) (reveal (N + 1)) then
        stStake P X futExp f reveal ε (N + 1) else 0) ≤ 1
    split_ifs <;> linarith

/-- **Continuous Stateful Self-Trust Arbitrage `ExprStrategy` (`ctsSelfTrustStrategy`)**:
On day `n`, opens `+α_n` of `X n` and `-α_n` of `futExp n`, and closes `-α_k` of `X k` for every
`k < n` with `f k = n`! -/
def ctsSelfTrustStrategy (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) :
    ExprStrategy Φ R where
  day n :=
    ⟨[(X n, stStakeFeat X futExp f reveal ε n),
      (futExp n, .mul (.const (-1)) (stStakeFeat X futExp f reveal ε n))] ++
     ((List.range n).flatMap fun k =>
        if f k = n then [(X k, .mul (.const (-1)) (stStakeFeat X futExp f reveal ε k))] else [])⟩
  causal n := by
    rw [dayStrategy_rank_append, max_le_iff]
    constructor
    · have hr := stStakeFeat_rank_le X futExp f reveal ε n
      simp only [DayStrategy.rank, List.foldr_cons, List.foldr_nil, ExpressibleFeature.rank,
        max_le_iff]; omega
    · refine dayStrategy_rank_le_of_forall _ n fun p hp => ?_
      rcases List.mem_flatMap.mp hp with ⟨k, hk, hp'⟩
      have hkn : k < n := List.mem_range.mp hk
      split_ifs at hp' with hfk
      · rcases List.mem_singleton.mp hp' with rfl
        have hr := stStakeFeat_rank_le X futExp f reveal ε k
        simp only [ExpressibleFeature.rank, max_le_iff]; omega
      · cases hp'

theorem worldProfit_ctsSelfTrust_eq (P : Market Φ R) (eval : World → Φ → R)
    (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n) (ε : R) (w : World) (N : ℕ) :
    worldProfit P eval ((ctsSelfTrustStrategy X futExp f reveal ε).toTrader P) w N =
      ∑ k ∈ Finset.range (N + 1), stStake P X futExp f reveal ε k *
        ((eval w (X k) - P k (X k)) + (P k (futExp k) - eval w (futExp k)) +
          if f k ≤ N then P (f k) (X k) - eval w (X k) else 0) := by
  induction N with
  | zero =>
    unfold worldProfit dayProfit ExprStrategy.toTrader ctsSelfTrustStrategy
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    have hnf : ¬ f 0 ≤ 0 := by have := hf 0; omega
    simp only [hnf, ↓reduceIte, add_zero]
    simp only [List.range_zero, List.flatMap_nil, List.append_nil, DayStrategy.toPortfolio,
      List.foldr_cons, List.foldr_nil, portfolioProfit_add, portfolioProfit_single,
      ExpressibleFeature.eval, add_zero]
    unfold stStake; ring
  | succ N ih =>
    rw [worldProfit_succ, ih, Finset.sum_range_succ (n := N + 1)]
    have hday :
        dayProfit P eval ((ctsSelfTrustStrategy X futExp f reveal ε).toTrader P) w (N + 1) =
          stStake P X futExp f reveal ε (N + 1) *
            ((eval w (X (N + 1)) - P (N + 1) (X (N + 1))) +
             (P (N + 1) (futExp (N + 1)) - eval w (futExp (N + 1)))) +
          ∑ k ∈ Finset.range (N + 1),
            if f k = N + 1 then
              stStake P X futExp f reveal ε k * (P (f k) (X k) - eval w (X k))
            else 0 := by
      unfold dayProfit ExprStrategy.toTrader ctsSelfTrustStrategy
      dsimp only
      rw [dayStrategy_toPortfolio_append, portfolioProfit_add,
        dayStrategy_toPortfolio_flatMap_range, portfolioProfit_finset_sum]
      congr 1
      · simp only [DayStrategy.toPortfolio, List.foldr_cons, List.foldr_nil, portfolioProfit_add,
          portfolioProfit_single, ExpressibleFeature.eval, add_zero]
        unfold stStake; ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hfk
        · rw [dayStrategy_toPortfolio_single, portfolioProfit_single, hfk]
          simp only [ExpressibleFeature.eval]
          unfold stStake; ring
        · simp [DayStrategy.toPortfolio, portfolioProfit_zero]
    rw [hday]
    have hnf : ¬ f (N + 1) ≤ N + 1 := by have := hf (N + 1); omega
    simp only [hnf, ↓reduceIte, add_zero]
    have hsplit :
        (∑ k ∈ Finset.range (N + 1), stStake P X futExp f reveal ε k *
          ((eval w (X k) - P k (X k)) + (P k (futExp k) - eval w (futExp k)) +
            if f k ≤ N then P (f k) (X k) - eval w (X k) else 0)) +
        (∑ k ∈ Finset.range (N + 1),
          if f k = N + 1 then
            stStake P X futExp f reveal ε k * (P (f k) (X k) - eval w (X k))
          else 0) =
        ∑ k ∈ Finset.range (N + 1), stStake P X futExp f reveal ε k *
          ((eval w (X k) - P k (X k)) + (P k (futExp k) - eval w (futExp k)) +
            if f k ≤ N + 1 then P (f k) (X k) - eval w (X k) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hle : f k ≤ N
      · have hle' : f k ≤ N + 1 := by omega
        have hne : f k ≠ N + 1 := by omega
        simp only [hle, hne, hle', ↓reduceIte, add_zero]
      · by_cases heq : f k = N + 1
        · have hle' : f k ≤ N + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hle),
            ite_eq_left_iff.mpr (fun h => absurd heq h),
            ite_eq_left_iff.mpr (fun h => absurd hle' h)]
          ring
        · have hle' : ¬ f k ≤ N + 1 := by omega
          simp only [hle, heq, hle', ↓reduceIte, add_zero]
    linarith

/-- **Continuous Self-Trust / No Expected Net Update (`expr_no_expected_net_update_upper`)**:
Purely inside `ExprStrategy`! If `futExp k` settles to `P (f k) (X k)` by day `reveal k`, then
eventually `P n (futExp n) - P n (X n) < ε`! -/
theorem expr_no_expected_net_update_upper [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n)
    (hX : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (X k) ∧ eval w (X k) ≤ 1)
    (hF : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (futExp k) ∧ eval w (futExp k) ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (futExp k) = P (f k) (X k))
    {ε : R} (hε : 0 < ε)
    (hmem : ctsSelfTrustStrategy X futExp f reveal ε ∈ E.strategies) :
    ∃ N : ℕ, ∀ n ≥ N, P n (futExp n) - P n (X n) < ε := by
  by_contra hnot
  push Not at hnot
  let S := ctsSelfTrustStrategy X futExp f reveal ε
  let T := S.toTrader P
  have hsettled_ge : ∀ (N k : ℕ) (w : World), w ∈ W.atDay N → k ≤ N →
      max (f k) (reveal k) < N →
      (ε / 2) * stStake P X futExp f reveal ε k ≤
        stStake P X futExp f reveal ε k *
          ((eval w (X k) - P k (X k)) + (P k (futExp k) - eval w (futExp k)) +
            if f k ≤ N then P (f k) (X k) - eval w (X k) else 0) := by
    intro N k w hw _ hlt
    have hfk : f k ≤ N := le_trans (le_max_left _ _) (Nat.le_of_lt hlt)
    have hrev : reveal k ≤ N := le_trans (le_max_right _ _) (Nat.le_of_lt hlt)
    simp only [hfk, ↓reduceIte, hsettle k w (W.anti hrev hw)]
    have hsimp : (eval w (X k) - P k (X k)) + (P k (futExp k) - P (f k) (X k)) +
        (P (f k) (X k) - eval w (X k)) = P k (futExp k) - P k (X k) := by ring
    rw [hsimp]
    by_cases hle : P k (futExp k) - P k (X k) ≤ ε / 2
    · have h0 : stStake P X futExp f reveal ε k = 0 := by
        rw [stStake_eq, ctsIndGt_eq_zero_of_le (by linarith) hle, mul_zero]
      rw [h0, mul_zero, zero_mul]
    · push Not at hle
      have hnn := stStake_nonneg P X futExp f reveal ε k
      nlinarith
  -- Step 1: Universal `-2` downside bound on all `N` and all `w ∈ W.atDay N`!
  have hlo : BoundedBelowStream W eval P T := by
    refine ⟨2, fun N w hw => ?_⟩
    rw [worldProfit_ctsSelfTrust_eq P eval X futExp f reveal hf]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        -(2 * (if N ≤ max (f k) (reveal k) then stStake P X futExp f reveal ε k else 0)) ≤
        stStake P X futExp f reveal ε k *
          ((eval w (X k) - P k (X k)) + (P k (futExp k) - eval w (futExp k)) +
            if f k ≤ N then P (f k) (X k) - eval w (X k) else 0) := by
      intro k hk
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      by_cases hact : N ≤ max (f k) (reveal k)
      · simp only [hact, ↓reduceIte]
        have hXk := hX k w (W.anti hkN hw)
        have hFk := hF k w (W.anti hkN hw)
        have hPX := hP k (X k)
        have hPF := hP k (futExp k)
        have hPfk := hP (f k) (X k)
        have hbr : -2 ≤ (eval w (X k) - P k (X k)) + (P k (futExp k) - eval w (futExp k)) +
            if f k ≤ N then P (f k) (X k) - eval w (X k) else 0 := by
          split_ifs <;> linarith
        have hnn := stStake_nonneg P X futExp f reveal ε k
        nlinarith
      · simp only [hact, ↓reduceIte, mul_zero, neg_zero]
        have hge := hsettled_ge N k w hw hkN (Nat.lt_of_not_le hact)
        have hnn : 0 ≤ (ε / 2) * stStake P X futExp f reveal ε k :=
          mul_nonneg (by linarith) (stStake_nonneg P X futExp f reveal ε k)
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
    have hact_le := stActive_sum_le_one P X futExp f reveal ε N
    linarith
  -- Step 2: Total stake `∑ k, stStake k` must be unbounded above!
  have hstake_unb : ∀ M : R,
      ∃ K : ℕ, M < ∑ k ∈ Finset.range K, stStake P X futExp f reveal ε k := by
    by_contra hbdd
    push Not at hbdd
    obtain ⟨K₀, hK₀⟩ := exists_tail_lt_of_bounded hbdd (by norm_num : (0 : R) < 1 / 2)
    let N₁ : ℕ := ((Finset.range K₀).sup fun k => max (f k) (reveal k)) + 1
    obtain ⟨n, hn_ge, hviol⟩ := hnot (max K₀ N₁)
    have hn_K₀ : K₀ ≤ n := le_trans (le_max_left K₀ N₁) hn_ge
    have hn_N₁ : N₁ ≤ n := le_trans (le_max_right K₀ N₁) hn_ge
    have hopen_lt : stOpen P X futExp f reveal ε n < 1 / 2 := by
      unfold stOpen
      rw [(Finset.sum_range_add_sum_Ico _ hn_K₀).symm]
      have hpref : ∑ k ∈ Finset.range K₀,
          (if n ≤ max (f k) (reveal k) then stStake P X futExp f reveal ε k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hsup : max (f k) (reveal k) ≤ (Finset.range K₀).sup fun j => max (f j) (reveal j) :=
          Finset.le_sup (f := fun j => max (f j) (reveal j)) hk
        simp only [show ¬ n ≤ max (f k) (reveal k) by omega, ↓reduceIte]
      have hsuf : ∑ k ∈ Finset.Ico K₀ n,
          (if n ≤ max (f k) (reveal k) then stStake P X futExp f reveal ε k else 0) ≤
          ∑ k ∈ Finset.Ico K₀ n, stStake P X futExp f reveal ε k := by
        refine Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · exact le_rfl
        · exact stStake_nonneg P X futExp f reveal ε k
      rw [hpref, zero_add]
      exact lt_of_le_of_lt hsuf (hK₀ n hn_K₀)
    have hα_ge : 1 / 2 < stStake P X futExp f reveal ε n := by
      rw [stStake_eq, ctsIndGt_eq_one_of_ge (by linarith) (by linarith), mul_one]
      have : 1 - stOpen P X futExp f reveal ε n ≤ max 0 (1 - stOpen P X futExp f reveal ε n) :=
        le_max_right _ _
      linarith
    have htail_ge : stStake P X futExp f reveal ε n ≤
        ∑ k ∈ Finset.Ico K₀ (n + 1), stStake P X futExp f reveal ε k := by
      refine Finset.single_le_sum (fun k _ => stStake_nonneg P X futExp f reveal ε k) ?_
      exact Finset.mem_Ico.mpr ⟨hn_K₀, Nat.lt_succ_self n⟩
    have htail_lt := hK₀ (n + 1) (by omega)
    linarith
  -- Step 3: Unbounded above in any limit world `w₀ ∈ W.limit`!
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P T := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨K, hK⟩ := hstake_unb ((max M 0 + 3) / (ε / 2))
    let N : ℕ := max K (((Finset.range K).sup fun k => max (f k) (reveal k)) + 1)
    refine ⟨N, ?_⟩
    rw [worldProfit_ctsSelfTrust_eq P eval X futExp f reveal hf]
    have hKN : K ≤ N + 1 := by omega
    rw [(Finset.sum_range_add_sum_Ico _ hKN).symm]
    have hpref : (ε / 2) * (∑ k ∈ Finset.range K, stStake P X futExp f reveal ε k) ≤
        ∑ k ∈ Finset.range K, stStake P X futExp f reveal ε k *
          ((eval w₀ (X k) - P k (X k)) + (P k (futExp k) - eval w₀ (futExp k)) +
            if f k ≤ N then P (f k) (X k) - eval w₀ (X k) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkK : k < K := Finset.mem_range.mp hk
      have hsup : max (f k) (reveal k) ≤ (Finset.range K).sup fun j => max (f j) (reveal j) :=
        Finset.le_sup (f := fun j => max (f j) (reveal j)) hk
      exact hsettled_ge N k w₀ (W.limit_subset N hw₀) (by omega) (by omega)
    have hsuf : -2 ≤ ∑ k ∈ Finset.Ico K (N + 1), stStake P X futExp f reveal ε k *
        ((eval w₀ (X k) - P k (X k)) + (P k (futExp k) - eval w₀ (futExp k)) +
          if f k ≤ N then P (f k) (X k) - eval w₀ (X k) else 0) := by
      have hterm : ∀ k ∈ Finset.Ico K (N + 1),
          -(2 * (if N ≤ max (f k) (reveal k) then stStake P X futExp f reveal ε k else 0)) ≤
          stStake P X futExp f reveal ε k *
            ((eval w₀ (X k) - P k (X k)) + (P k (futExp k) - eval w₀ (futExp k)) +
              if f k ≤ N then P (f k) (X k) - eval w₀ (X k) else 0) := by
        intro k hk
        have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2
        by_cases hact : N ≤ max (f k) (reveal k)
        · simp only [hact, ↓reduceIte]
          have hXk := hX k w₀ (W.limit_subset k hw₀)
          have hFk := hF k w₀ (W.limit_subset k hw₀)
          have hPX := hP k (X k)
          have hPF := hP k (futExp k)
          have hPfk := hP (f k) (X k)
          have hbr : -2 ≤ (eval w₀ (X k) - P k (X k)) + (P k (futExp k) - eval w₀ (futExp k)) +
              if f k ≤ N then P (f k) (X k) - eval w₀ (X k) else 0 := by
            split_ifs <;> linarith
          have hnn := stStake_nonneg P X futExp f reveal ε k
          nlinarith
        · simp only [hact, ↓reduceIte, mul_zero, neg_zero]
          have hge := hsettled_ge N k w₀ (W.limit_subset N hw₀) hkN (Nat.lt_of_not_le hact)
          have hnn : 0 ≤ (ε / 2) * stStake P X futExp f reveal ε k :=
            mul_nonneg (by linarith) (stStake_nonneg P X futExp f reveal ε k)
          linarith
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
      have hsub : ∑ k ∈ Finset.Ico K (N + 1),
          (if N ≤ max (f k) (reveal k) then stStake P X futExp f reveal ε k else 0) ≤
          ∑ k ∈ Finset.range (N + 1),
            (if N ≤ max (f k) (reveal k) then stStake P X futExp f reveal ε k else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          fun k _ _ => by split_ifs <;> [exact stStake_nonneg P X futExp f reveal ε k; exact le_rfl]
      linarith [stActive_sum_le_one P X futExp f reveal ε N]
    have hmul : max M 0 + 3 < (ε / 2) * ∑ k ∈ Finset.range K, stStake P X futExp f reveal ε k := by
      have h1 := (div_lt_iff₀ (by linarith : (0 : R) < ε / 2)).mp hK
      linarith
    linarith [le_max_left M 0]
  exact hLI T ⟨S, hmem, rfl⟩ (exploitsStream_of_limit_unbounded hlo hhi)

/-- Dual lower-half continuous self-trust strategy: simply swap `X` and `futExp` in the price
difference (`P n (X n) - P n (futExp n)`) and negate orders! -/
def stStakeNegFeat (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) (n : ℕ) :
    ExpressibleFeature Φ R :=
  let openF := (List.finRange n).foldr
    (fun k acc =>
      if n ≤ max (f k.1) (reveal k.1) then
        .add (stStakeNegFeat X futExp f reveal ε k.1) acc
      else acc)
    (.const 0)
  .mul (.max (.const 0) (ExpressibleFeature.sub (.const 1) openF))
    (ExpressibleFeature.ctsIndGtFeature (ε / 2)
      (ExpressibleFeature.sub (.price n (X n)) (.price n (futExp n)))
      (.const (ε / 2)))
termination_by n
decreasing_by exact k.isLt

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem stStakeNegFeat_rank_le (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) (n : ℕ) :
    (stStakeNegFeat X futExp f reveal ε n).rank ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [stStakeNegFeat]
    have hopen :
        ((List.finRange n).foldr
          (fun (k : Fin n) (acc : ExpressibleFeature Φ R) =>
            if n ≤ max (f k.1) (reveal k.1) then
              ExpressibleFeature.add (stStakeNegFeat X futExp f reveal ε k.1) acc
            else acc)
          (ExpressibleFeature.const (0 : R))).rank ≤ n := by
      have haux : ∀ (ls : List (Fin n)),
          (ls.foldr
            (fun (k : Fin n) (acc : ExpressibleFeature Φ R) =>
              if n ≤ max (f k.1) (reveal k.1) then
                ExpressibleFeature.add (stStakeNegFeat X futExp f reveal ε k.1) acc
              else acc)
            (ExpressibleFeature.const (0 : R))).rank ≤ n := by
        intro ls
        induction ls with
        | nil => simp [ExpressibleFeature.rank]
        | cons k ks ihk =>
          simp only [List.foldr_cons]
          split_ifs
          · simp only [ExpressibleFeature.rank, max_le_iff]
            exact ⟨le_trans (ih k.1 k.isLt) (Nat.le_of_lt k.isLt), ihk⟩
          · exact ihk
      exact haux (List.finRange n)
    simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_sub,
      ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
    omega

def ctsSelfTrustNegStrategy (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R) :
    ExprStrategy Φ R where
  day n :=
    ⟨[(X n, .mul (.const (-1)) (stStakeNegFeat X futExp f reveal ε n)),
      (futExp n, stStakeNegFeat X futExp f reveal ε n)] ++
     ((List.range n).flatMap fun k =>
        if f k = n then [(X k, stStakeNegFeat X futExp f reveal ε k)] else [])⟩
  causal n := by
    rw [dayStrategy_rank_append, max_le_iff]
    constructor
    · have hr := stStakeNegFeat_rank_le X futExp f reveal ε n
      simp only [DayStrategy.rank, List.foldr_cons, List.foldr_nil, ExpressibleFeature.rank,
        max_le_iff]; omega
    · refine dayStrategy_rank_le_of_forall _ n fun p hp => ?_
      rcases List.mem_flatMap.mp hp with ⟨k, hk, hp'⟩
      have hkn : k < n := List.mem_range.mp hk
      split_ifs at hp' with hfk
      · rcases List.mem_singleton.mp hp' with rfl
        exact le_trans (stStakeNegFeat_rank_le X futExp f reveal ε k) (Nat.le_of_lt hkn)
      · cases hp'

theorem stStakeNegFeat_eval_eq (P : Market Φ R) (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (ε : R)
    (n : ℕ) :
    (stStakeNegFeat X futExp f reveal ε n).eval P =
      (stStakeFeat X futExp f reveal ε n).eval (fun m χ => 1 - P m χ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    conv_lhs => rw [stStakeNegFeat]
    conv_rhs => rw [stStakeFeat]
    simp only [ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
      ExpressibleFeature.eval_ctsIndGtFeature]
    have hdiff : P n (X n) - P n (futExp n) = (1 - P n (futExp n)) - (1 - P n (X n)) := by ring
    have hfold : ∀ (ls : List (Fin n)),
        (ls.foldr
          (fun (k : Fin n) (acc : ExpressibleFeature Φ R) =>
            if n ≤ max (f k.1) (reveal k.1) then
              ExpressibleFeature.add (stStakeNegFeat X futExp f reveal ε k.1) acc
            else acc)
          (ExpressibleFeature.const (0 : R))).eval P =
        (ls.foldr
          (fun (k : Fin n) (acc : ExpressibleFeature Φ R) =>
            if n ≤ max (f k.1) (reveal k.1) then
              ExpressibleFeature.add (stStakeFeat X futExp f reveal ε k.1) acc
            else acc)
          (ExpressibleFeature.const (0 : R))).eval (fun m χ => 1 - P m χ) := by
      intro ls
      induction ls with
      | nil => simp [ExpressibleFeature.eval]
      | cons k ks ihk =>
        simp only [List.foldr_cons]
        split_ifs
        · simp only [ExpressibleFeature.eval, ih k.1 k.isLt, ihk]
        · exact ihk
    rw [hdiff, hfold (List.finRange n)]

theorem ctsSelfTrustNegStrategy_toTrader_eq (P : Market Φ R) (X futExp : ℕ → Φ)
    (f reveal : ℕ → ℕ) (ε : R) :
    (ctsSelfTrustNegStrategy X futExp f reveal ε).toTrader P =
      fun n => -((ctsSelfTrustStrategy X futExp f reveal ε).toTrader (fun m χ => 1 - P m χ) n) := by
  funext n
  unfold ExprStrategy.toTrader ctsSelfTrustNegStrategy ctsSelfTrustStrategy
  dsimp only
  rw [dayStrategy_toPortfolio_append, dayStrategy_toPortfolio_append, neg_add,
    dayStrategy_toPortfolio_flatMap_range, dayStrategy_toPortfolio_flatMap_range,
    ← Finset.sum_neg_distrib]
  congr 1
  · simp only [DayStrategy.toPortfolio, List.foldr_cons, List.foldr_nil, add_zero, neg_add,
      ← Finsupp.single_neg, ExpressibleFeature.eval, stStakeNegFeat_eval_eq]
    congr 2 <;> ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [dayStrategy_toPortfolio_single, dayStrategy_toPortfolio_single, ← Finsupp.single_neg]
      simp only [ExpressibleFeature.eval, stStakeNegFeat_eval_eq]
      congr 1; ring
    · simp [DayStrategy.toPortfolio]

/-- **Two-Sided Continuous Self-Trust / No Expected Net Update (`expr_no_expected_net_update`)**:
Purely inside `ExprStrategy`! Eventually `|P n (X n) - P n (futExp n)| < ε`! -/
theorem expr_no_expected_net_update [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (X futExp : ℕ → Φ) (f reveal : ℕ → ℕ) (hf : ∀ n, n < f n)
    (hX : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (X k) ∧ eval w (X k) ≤ 1)
    (hF : ∀ k, ∀ w ∈ W.atDay k, 0 ≤ eval w (futExp k) ∧ eval w (futExp k) ≤ 1)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hsettle : ∀ k, ∀ w ∈ W.atDay (reveal k), eval w (futExp k) = P (f k) (X k))
    {ε : R} (hε : 0 < ε)
    (hmem_up : ctsSelfTrustStrategy X futExp f reveal ε ∈ E.strategies)
    (hmem_lo : ctsSelfTrustNegStrategy X futExp f reveal ε ∈ E.strategies) :
    ∃ N : ℕ, ∀ n ≥ N, |P n (X n) - P n (futExp n)| < ε := by
  obtain ⟨N₁, hN₁⟩ := expr_no_expected_net_update_upper hW hLI X futExp f reveal hf
    hX hF hP hsettle hε hmem_up
  -- Dual lower half via `Pneg = 1 - P` and `evalNeg = 1 - eval`:
  let Pneg : Market Φ R := fun m χ => 1 - P m χ
  let evalNeg : World → Φ → R := fun w χ => 1 - eval w χ
  let Eneg : EfficiencyClass Φ R := {
    strategies := {ctsSelfTrustStrategy X futExp f reveal ε}
    countable_cover := ⟨fun _ => ctsSelfTrustStrategy X futExp f reveal ε,
      fun _ h => ⟨0, (Set.mem_singleton_iff.mp h).symm⟩⟩
  }
  have hLI_neg : IsLogicalInductorStream W evalNeg (Eneg.toTraderClass Pneg) Pneg := by
    rintro T ⟨S, hS, rfl⟩ ⟨⟨B, hB⟩, hhi⟩
    rw [Set.mem_singleton_iff] at hS
    subst hS
    have hprof : ∀ w N,
        worldProfit P eval ((ctsSelfTrustNegStrategy X futExp f reveal ε).toTrader P) w N =
        worldProfit Pneg evalNeg
          ((ctsSelfTrustStrategy X futExp f reveal ε).toTrader Pneg) w N := by
      intro w N
      unfold worldProfit
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold dayProfit
      rw [ctsSelfTrustNegStrategy_toTrader_eq, portfolioProfit_neg]
      unfold portfolioProfit Finsupp.sum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun χ _ => by dsimp [Pneg, evalNeg]; ring
    apply hLI _ ⟨ctsSelfTrustNegStrategy X futExp f reveal ε, hmem_lo, rfl⟩
    refine ⟨⟨B, fun N w hw => by rw [hprof]; exact hB N w hw⟩, fun M => ?_⟩
    obtain ⟨N, w, hw, hgt⟩ := hhi M
    exact ⟨N, w, hw, by rwa [hprof]⟩
  obtain ⟨N₂, hN₂⟩ := expr_no_expected_net_update_upper hW hLI_neg X futExp f reveal hf
    (fun k w hw => by dsimp [evalNeg]; constructor <;> linarith [(hX k w hw).1, (hX k w hw).2])
    (fun k w hw => by dsimp [evalNeg]; constructor <;> linarith [(hF k w hw).1, (hF k w hw).2])
    (fun n χ => by dsimp [Pneg]; constructor <;> linarith [(hP n χ).1, (hP n χ).2])
    (fun k w hw => by dsimp [evalNeg, Pneg]; rw [hsettle k w hw])
    hε (Set.mem_singleton _)
  refine ⟨max N₁ N₂, fun n hn => abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith [hN₁ n (le_trans (le_max_left N₁ N₂) hn)]
  · have h := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
    dsimp [Pneg] at h
    linarith

end ContinuousSelfTrust

/-! ## §3 Continuous Preemptive Learning (`ctsPreemptStrategy`) -/

section ContinuousPreemptive

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Ramp width `δ = (b - a) / 3` for continuous preemptive learning. -/
def preemptRamp (a b : R) : R := (b - a) / 3

/-- Continuous diagonal-holding semaphore (`preemptRemFeat`):
at the start of day `n`, holds a list of length `n` whose `j`-th entry is the remaining unsold
holding `rem_j(n) ∈ [0, 1]` of claim `φ j`! -/
def preemptRemFeat (φ : ℕ → Φ) (a b : R) : ℕ → List (ExpressibleFeature Φ R)
  | 0 => []
  | n + 1 =>
    let prev := preemptRemFeat φ a b n
    let openF := sumFeat prev
    let buyN := .mul (.max (.const 0) (ExpressibleFeature.sub (.const 1) openF))
      (ExpressibleFeature.ctsIndLtFeature (preemptRamp a b) (.price n (φ n))
        (.const (a + preemptRamp a b)))
    let updated := prev.zipIdx.map fun p =>
      ExpressibleFeature.sub p.1
        (.mul p.1 (ExpressibleFeature.ctsIndGtFeature (preemptRamp a b) (.price n (φ p.2))
          (.const (b - preemptRamp a b))))
    updated ++ [buyN]

/-- Day-`n` buy volume feature of `ctsPreemptStrategy` for `φ n`. -/
def preemptBuyFeat (φ : ℕ → Φ) (a b : R) (n : ℕ) : ExpressibleFeature Φ R :=
  .mul (.max (.const 0) (ExpressibleFeature.sub (.const 1) (sumFeat (preemptRemFeat φ a b n))))
    (ExpressibleFeature.ctsIndLtFeature (preemptRamp a b) (.price n (φ n))
      (.const (a + preemptRamp a b)))

/-- Day-`n` sell volume features for all earlier open claims `j < n`. -/
def preemptSellsFeat (φ : ℕ → Φ) (a b : R) (n : ℕ) : List (Φ × ExpressibleFeature Φ R) :=
  (preemptRemFeat φ a b n).zipIdx.map fun p =>
    (φ p.2, .mul (.const (-1))
      (.mul p.1 (ExpressibleFeature.ctsIndGtFeature (preemptRamp a b) (.price n (φ p.2))
        (.const (b - preemptRamp a b)))))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem preemptRemFeat_length_and_rank (φ : ℕ → Φ) (a b : R) (n : ℕ) :
    (preemptRemFeat φ a b n).length = n ∧
    ∀ f ∈ preemptRemFeat φ a b n, f.rank ≤ n := by
  induction n with
  | zero => simp [preemptRemFeat]
  | succ n ih =>
    rcases ih with ⟨hlen, hrank⟩
    constructor
    · simp [preemptRemFeat, hlen]
    · intro f hf
      simp only [preemptRemFeat, List.mem_append, List.mem_map, List.mem_singleton] at hf
      rcases hf with ⟨⟨g, j⟩, hmem, rfl⟩ | rfl
      · have hg : g ∈ preemptRemFeat φ a b n := mem_of_mem_zipIdx hmem
        have hgr := hrank g hg
        simp only [ExpressibleFeature.rank_sub, ExpressibleFeature.rank,
          ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]; omega
      · have hopen := sumFeat_rank_le (preemptRemFeat φ a b n) hrank
        simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_sub,
          ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
        omega

/-- **Continuous Stateful Preemptive Learning `ExprStrategy` (`ctsPreemptStrategy`)**:
Buys `+buyN` of `φ n` when `P n (φ n)` is low and sells `-sell_j(n)` of `φ j` (`j < n`) when
`P n (φ j)` rises! Total open holding `∑ rem_j ≤ 1` ALWAYS — ZERO `Option ℕ`! -/
def ctsPreemptStrategy (φ : ℕ → Φ) (a b : R) : ExprStrategy Φ R where
  day n := ⟨(φ n, preemptBuyFeat φ a b n) :: preemptSellsFeat φ a b n⟩
  causal n := by
    have hrank := (preemptRemFeat_length_and_rank φ a b n).2
    refine dayStrategy_rank_le_of_forall _ n fun p hp => ?_
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hopen := sumFeat_rank_le (preemptRemFeat φ a b n) hrank
      simp only [preemptBuyFeat, ExpressibleFeature.rank, ExpressibleFeature.rank_sub,
        ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
      omega
    · rcases List.mem_map.mp hp' with ⟨⟨g, j⟩, hmem, rfl⟩
      have hg : g ∈ preemptRemFeat φ a b n := mem_of_mem_zipIdx hmem
      have hgr := hrank g hg
      simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
      omega

/-- Evaluated remaining holding `rem_j(n)` at the start of day `n` (`0` if `n ≤ j`). -/
def preemptRem (P : Market Φ R) (φ : ℕ → Φ) (a b : R) (n j : ℕ) : R :=
  if h : j < n then
    ((preemptRemFeat φ a b n)[j]'(by
      rw [(preemptRemFeat_length_and_rank φ a b n).1]; exact h)).eval P
  else 0

/-- Evaluated day-`n` buy volume `buy_n`. -/
def preemptBuy (P : Market Φ R) (φ : ℕ → Φ) (a b : R) (n : ℕ) : R :=
  (preemptBuyFeat φ a b n).eval P

/-- Evaluated day-`n` sell volume for claim `φ j` (`0` if `n ≤ j`). -/
def preemptSell (P : Market Φ R) (φ : ℕ → Φ) (a b : R) (n j : ℕ) : R :=
  if j < n then
    preemptRem P φ a b n j * ctsIndGt (preemptRamp a b) (P n (φ j)) (b - preemptRamp a b)
  else 0

omit [IsStrictOrderedRing R] in
theorem preemptRem_sum_eq_sumFeat (P : Market Φ R) (φ : ℕ → Φ) (a b : R) (n : ℕ) :
    (sumFeat (preemptRemFeat φ a b n)).eval P =
      ∑ j ∈ Finset.range n, preemptRem P φ a b n j := by
  rw [sumFeat_eval, list_map_eval_sum_eq_finset_sum P _ (preemptRemFeat_length_and_rank φ a b n).1]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp [preemptRem, Finset.mem_range.mp hj]

theorem preemptBuy_eq (P : Market Φ R) (φ : ℕ → Φ) (a b : R) (n : ℕ) :
    preemptBuy P φ a b n =
      max 0 (1 - ∑ j ∈ Finset.range n, preemptRem P φ a b n j) *
        ctsIndLt (preemptRamp a b) (P n (φ n)) (a + preemptRamp a b) := by
  simp only [preemptBuy, preemptBuyFeat, ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
    ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.eval_ctsIndGtFeature,
    preemptRem_sum_eq_sumFeat, ctsIndLt]

theorem preemptRem_succ (P : Market Φ R) (φ : ℕ → Φ) (a b : R) (n j : ℕ) :
    preemptRem P φ a b (n + 1) j =
      if j < n then preemptRem P φ a b n j - preemptSell P φ a b n j
      else if j = n then preemptBuy P φ a b n
      else 0 := by
  have hlen := (preemptRemFeat_length_and_rank φ a b n).1
  by_cases hlt : j < n
  · have hlt1 : j < n + 1 := Nat.lt_succ_of_lt hlt
    have hlt_up : j < ((preemptRemFeat φ a b n).zipIdx.map fun p =>
        ExpressibleFeature.sub p.1 (.mul p.1
          (ExpressibleFeature.ctsIndGtFeature (preemptRamp a b) (.price n (φ p.2))
            (.const (b - preemptRamp a b))))).length := by
      simp [hlen, hlt]
    simp only [preemptRem, hlt, hlt1, ↓reduceDIte, ↓reduceIte, preemptSell]
    conv_lhs => simp only [preemptRemFeat]
    rw [List.getElem_append_left hlt_up]
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, ExpressibleFeature.eval_sub,
      ExpressibleFeature.eval, ExpressibleFeature.eval_ctsIndGtFeature]
  · by_cases heq : j = n
    · subst heq
      have hlt1 : j < j + 1 := Nat.lt_succ_self j
      have hlen_up : ((preemptRemFeat φ a b j).zipIdx.map fun p =>
          ExpressibleFeature.sub p.1 (.mul p.1
            (ExpressibleFeature.ctsIndGtFeature (preemptRamp a b) (.price j (φ p.2))
              (.const (b - preemptRamp a b))))).length = j := by
        simp [hlen]
      simp only [preemptRem, hlt, hlt1, ↓reduceDIte, ↓reduceIte]
      conv_lhs => simp only [preemptRemFeat]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen_up, Nat.sub_self, List.getElem_cons_zero]
      rfl
    · have hgt : ¬ j < n + 1 := by omega
      simp [preemptRem, hlt, heq, hgt]

/-- **Preemptive Semaphore Invariant (`preemptRem_bounds`)**:
`0 ≤ preemptRem n j` for all `j`, AND `∑_{j < n} preemptRem n j ≤ 1` ALWAYS! -/
theorem preemptRem_bounds (P : Market Φ R) (φ : ℕ → Φ) (a b : R) (n : ℕ) :
    (∀ j, 0 ≤ preemptRem P φ a b n j) ∧
    ∑ j ∈ Finset.range n, preemptRem P φ a b n j ≤ 1 := by
  induction n with
  | zero => exact ⟨fun j => by simp [preemptRem], by simp⟩
  | succ n ih =>
    rcases ih with ⟨hnn, hsum⟩
    have hbuy_nn : 0 ≤ preemptBuy P φ a b n := by
      rw [preemptBuy_eq]
      exact mul_nonneg (le_max_left 0 _) (ctsIndGt_nonneg ..)
    have hbuy_le : preemptBuy P φ a b n ≤ 1 - ∑ j ∈ Finset.range n, preemptRem P φ a b n j := by
      rw [preemptBuy_eq]
      rw [max_eq_right (by linarith)]
      have h1 : ctsIndLt (preemptRamp a b) (P n (φ n)) (a + preemptRamp a b) ≤ 1 :=
        ctsIndGt_le_one ..
      nlinarith
    have hrem_nn : ∀ j, 0 ≤ preemptRem P φ a b (n + 1) j := by
      intro j
      rw [preemptRem_succ]
      split_ifs with hlt heq
      · simp only [preemptSell, hlt, ↓reduceIte]
        have h1 : ctsIndGt (preemptRamp a b) (P n (φ j)) (b - preemptRamp a b) ≤ 1 :=
          ctsIndGt_le_one ..
        nlinarith [hnn j]
      · exact hbuy_nn
      · exact le_rfl
    refine ⟨hrem_nn, ?_⟩
    rw [Finset.sum_range_succ, preemptRem_succ]
    simp only [lt_irrefl, ↓reduceIte]
    have hpref : ∑ j ∈ Finset.range n, preemptRem P φ a b (n + 1) j ≤
        ∑ j ∈ Finset.range n, preemptRem P φ a b n j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [preemptRem_succ]; simp only [hjn, ↓reduceIte, preemptSell]
      have h0 : 0 ≤ ctsIndGt (preemptRamp a b) (P n (φ j)) (b - preemptRamp a b) :=
        ctsIndGt_nonneg ..
      nlinarith [hnn j]
    linarith

/-- Exact conservation: if `rem_j(n) > 0` for `j < n`, then `P j (φ j) < a + preemptRamp a b`. -/
theorem preemptRem_pos_imp_price_lt (P : Market Φ R) (φ : ℕ → Φ) {a b : R} (hab : a < b) :
    ∀ n j, 0 < preemptRem P φ a b n j → P j (φ j) < a + preemptRamp a b := by
  have hδ : 0 < preemptRamp a b := by unfold preemptRamp; linarith
  intro n
  induction n with
  | zero => intro j h; simp [preemptRem] at h
  | succ n ih =>
    intro j hpos
    rw [preemptRem_succ] at hpos
    split_ifs at hpos with hlt heq
    · have hsell_nn : 0 ≤ preemptSell P φ a b n j := by
        simp only [preemptSell, hlt, ↓reduceIte]
        exact mul_nonneg ((preemptRem_bounds P φ a b n).1 j) (ctsIndGt_nonneg ..)
      exact ih j (by linarith)
    · subst heq
      by_contra hge
      push Not at hge
      have h0 : preemptBuy P φ a b j = 0 := by
        rw [preemptBuy_eq, ctsIndLt_eq_zero_of_ge hδ hge, mul_zero]
      linarith
    · linarith

/-- Exact day-`n` profit of `ctsPreemptStrategy`! -/
theorem dayProfit_ctsPreempt_eq (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (a b : R) (w : World) (n : ℕ) :
    dayProfit P eval ((ctsPreemptStrategy φ a b).toTrader P) w n =
      preemptBuy P φ a b n * (eval w (φ n) - P n (φ n)) -
      ∑ j ∈ Finset.range n, preemptSell P φ a b n j * (eval w (φ j) - P n (φ j)) := by
  unfold dayProfit ExprStrategy.toTrader ctsPreemptStrategy
  dsimp only
  have hcons :
      (DayStrategy.mk ((φ n, preemptBuyFeat φ a b n) :: preemptSellsFeat φ a b n)).toPortfolio P =
      Finsupp.single (φ n) (preemptBuy P φ a b n) +
      (DayStrategy.mk (preemptSellsFeat φ a b n)).toPortfolio P := by
    simp [DayStrategy.toPortfolio, preemptBuy]
  rw [hcons, portfolioProfit_add, portfolioProfit_single]
  have hsells :
      portfolioProfit P eval ((DayStrategy.mk (preemptSellsFeat φ a b n)).toPortfolio P) w n =
        -(∑ j ∈ Finset.range n, preemptSell P φ a b n j * (eval w (φ j) - P n (φ j))) := by
    have haux : ∀ (ls : List (ExpressibleFeature Φ R)) (off : ℕ),
        portfolioProfit P eval
          ((DayStrategy.mk ((ls.zipIdx off).map fun p =>
            (φ p.2, .mul (.const (-1))
              (.mul p.1 (ExpressibleFeature.ctsIndGtFeature (preemptRamp a b) (.price n (φ p.2))
                (.const (b - preemptRamp a b))))))).toPortfolio P) w n =
        -(∑ k ∈ Finset.range ls.length,
          if h : k < ls.length then
            ((ls[k]'h).eval P *
              ctsIndGt (preemptRamp a b) (P n (φ (off + k))) (b - preemptRamp a b)) *
              (eval w (φ (off + k)) - P n (φ (off + k)))
          else 0) := by
      intro ls
      induction ls with
      | nil => intro off; simp [DayStrategy.toPortfolio, portfolioProfit_zero]
      | cons g gs ih =>
        intro off
        simp only [List.zipIdx_cons, List.map_cons, DayStrategy.toPortfolio, List.foldr_cons,
          portfolioProfit_add, portfolioProfit_single, ExpressibleFeature.eval,
          ExpressibleFeature.eval_ctsIndGtFeature, List.length_cons, Finset.sum_range_succ',
          Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, add_zero]
        have hih := ih (off + 1)
        simp only [DayStrategy.toPortfolio] at hih
        rw [hih]
        have hsum_eq :
            (∑ k ∈ Finset.range gs.length,
              if h : k < gs.length then
                (gs[k].eval P * ctsIndGt (preemptRamp a b) (P n (φ (off + 1 + k)))
                  (b - preemptRamp a b)) * (eval w (φ (off + 1 + k)) - P n (φ (off + 1 + k)))
              else 0) =
            ∑ k ∈ Finset.range gs.length,
              if h : k + 1 < gs.length + 1 then
                ((g :: gs)[k + 1].eval P * ctsIndGt (preemptRamp a b) (P n (φ (off + (k + 1))))
                  (b - preemptRamp a b)) *
                  (eval w (φ (off + (k + 1))) - P n (φ (off + (k + 1))))
              else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with h1 h2
          · have hidx : off + 1 + k = off + (k + 1) := by omega
            simp only [List.getElem_cons_succ, hidx]
          · omega
          · omega
          · rfl
        rw [hsum_eq]; ring
    unfold preemptSellsFeat
    rw [haux (preemptRemFeat φ a b n) 0]
    have hlen := (preemptRemFeat_length_and_rank φ a b n).1
    congr 1
    refine Finset.sum_congr (by rw [hlen]) fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    simp [preemptSell, preemptRem, hjn, hlen]
  rw [hsells]; ring

/-- **Exact Algebraic Profit Identity of `ctsPreemptStrategy` (`worldProfit_ctsPreempt_eq`)**:
`worldProfit(w, N) = ∑_{j ≤ N} rem_j(N+1) * (eval w (φ j) - P j (φ j))
  + ∑_{m ≤ N} ∑_{j < m} sell_j(m) * (P m (φ j) - P j (φ j))`! -/
theorem worldProfit_ctsPreempt_eq (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (a b : R) (w : World) (N : ℕ) :
    worldProfit P eval ((ctsPreemptStrategy φ a b).toTrader P) w N =
      (∑ j ∈ Finset.range (N + 1), preemptRem P φ a b (N + 1) j * (eval w (φ j) - P j (φ j))) +
      ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range m,
        preemptSell P φ a b m j * (P m (φ j) - P j (φ j)) := by
  induction N with
  | zero =>
    unfold worldProfit
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, add_zero]
    rw [dayProfit_ctsPreempt_eq, preemptRem_succ]
    simp
  | succ N ih =>
    rw [worldProfit_succ, ih, dayProfit_ctsPreempt_eq,
      Finset.sum_range_succ (n := N + 1)
        (f := fun j => preemptRem P φ a b (N + 2) j * (eval w (φ j) - P j (φ j))),
      Finset.sum_range_succ (n := N + 1)
        (f := fun m => ∑ j ∈ Finset.range m, preemptSell P φ a b m j * (P m (φ j) - P j (φ j)))]
    have hpref :
        ∑ j ∈ Finset.range (N + 1),
          preemptRem P φ a b (N + 2) j * (eval w (φ j) - P j (φ j)) =
        (∑ j ∈ Finset.range (N + 1),
          preemptRem P φ a b (N + 1) j * (eval w (φ j) - P j (φ j))) -
        ∑ j ∈ Finset.range (N + 1),
          preemptSell P φ a b (N + 1) j * (eval w (φ j) - P j (φ j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < N + 1 := Finset.mem_range.mp hj
      rw [preemptRem_succ]; simp only [hlt, ↓reduceIte]; ring
    have hlast :
        preemptRem P φ a b (N + 2) (N + 1) = preemptBuy P φ a b (N + 1) := by
      rw [preemptRem_succ]; simp
    have hsell_diff :
        (∑ j ∈ Finset.range (N + 1),
          preemptSell P φ a b (N + 1) j * (eval w (φ j) - P j (φ j))) -
        (∑ j ∈ Finset.range (N + 1),
          preemptSell P φ a b (N + 1) j * (eval w (φ j) - P (N + 1) (φ j))) =
        ∑ j ∈ Finset.range (N + 1),
          preemptSell P φ a b (N + 1) j * (P (N + 1) (φ j) - P j (φ j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpref, hlast]; linarith

/-- Conservation of shares: `∑_{m ≤ N} ∑_{j < m} sell_j(m) = ∑_{j ≤ N} (buy_j - rem_j(N+1))`. -/
theorem preempt_sell_conservation (P : Market Φ R) (φ : ℕ → Φ) (a b : R) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range m, preemptSell P φ a b m j =
      (∑ j ∈ Finset.range (N + 1), preemptBuy P φ a b j) -
      ∑ j ∈ Finset.range (N + 1), preemptRem P φ a b (N + 1) j := by
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty]
    rw [preemptRem_succ]; simp
  | succ N ih =>
    rw [Finset.sum_range_succ (n := N + 1) (f := fun m => ∑ j ∈ Finset.range m, _), ih,
      Finset.sum_range_succ (n := N + 1) (f := fun j => preemptBuy P φ a b j),
      Finset.sum_range_succ (n := N + 1) (f := fun j => preemptRem P φ a b (N + 2) j)]
    have hpref : ∑ j ∈ Finset.range (N + 1), preemptRem P φ a b (N + 2) j =
        (∑ j ∈ Finset.range (N + 1), preemptRem P φ a b (N + 1) j) -
        ∑ j ∈ Finset.range (N + 1), preemptSell P φ a b (N + 1) j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [preemptRem_succ]; simp only [Finset.mem_range.mp hj, ↓reduceIte]
    have hlast : preemptRem P φ a b (N + 2) (N + 1) = preemptBuy P φ a b (N + 1) := by
      rw [preemptRem_succ]; simp
    rw [hpref, hlast]; ring

/-- Once `b ≤ P m (φ j)` for some `m > j`, `preemptRem P φ a b n j = 0` for all `n ≥ m + 1`! -/
theorem preemptRem_eq_zero_of_hit (P : Market Φ R) (φ : ℕ → Φ) {a b : R} (hab : a < b)
    {j m : ℕ} (hjm : j < m) (hhit : b ≤ P m (φ j)) :
    ∀ n ≥ m + 1, preemptRem P φ a b n j = 0 := by
  have hδ : 0 < preemptRamp a b := by unfold preemptRamp; linarith
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [preemptRem_succ]; simp only [hjm, ↓reduceIte, preemptSell]
    rw [ctsIndGt_eq_one_of_ge hδ (by linarith), mul_one, sub_self]
  | succ n hmn ih =>
    have hjn : j < n := by omega
    rw [preemptRem_succ]; simp only [hjn, ↓reduceIte, preemptSell, ih, zero_mul, sub_zero]

/-- **Continuous Preemptive Learning Lower Bound (`expr_preemptive_learning_lower`)**:
Purely inside `ExprStrategy`! If every `φ k` eventually rises to `≥ b` on some day `m > k`, then
for every `a < b`, eventually `a < P n (φ n)`! -/
theorem expr_preemptive_learning_lower [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (φ : ℕ → Φ) {a b : R} (hab : a < b)
    (hP : ∀ n χ, 0 ≤ P n χ ∧ P n χ ≤ 1)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1)
    (hrise : ∀ k : ℕ, ∃ m > k, b ≤ P m (φ k))
    (hmem : ctsPreemptStrategy φ a b ∈ E.strategies) :
    ∃ N : ℕ, ∀ n ≥ N, a < P n (φ n) := by
  by_contra hnot
  push Not at hnot
  have hδ : 0 < preemptRamp a b := by unfold preemptRamp; linarith
  let S := ctsPreemptStrategy φ a b
  let T := S.toTrader P
  have hsell_term_ge : ∀ m j,
      preemptRamp a b * preemptSell P φ a b m j ≤
        preemptSell P φ a b m j * (P m (φ j) - P j (φ j)) := by
    intro m j
    by_cases hjm : j < m
    · simp only [preemptSell, hjm, ↓reduceIte]
      by_cases hrem0 : preemptRem P φ a b m j = 0
      · simp [hrem0]
      · have hrem_pos : 0 < preemptRem P φ a b m j :=
          lt_of_le_of_ne ((preemptRem_bounds P φ a b m).1 j) (Ne.symm hrem0)
        have hPj := preemptRem_pos_imp_price_lt P φ hab m j hrem_pos
        by_cases hPm : P m (φ j) ≤ b - preemptRamp a b
        · rw [ctsIndGt_eq_zero_of_le hδ hPm, mul_zero, mul_zero, zero_mul]
        · push Not at hPm
          have hsell_nn : 0 ≤ preemptRem P φ a b m j *
              ctsIndGt (preemptRamp a b) (P m (φ j)) (b - preemptRamp a b) :=
            mul_nonneg hrem_pos.le (ctsIndGt_nonneg ..)
          have hgap : preemptRamp a b ≤ P m (φ j) - P j (φ j) := by
            unfold preemptRamp at hPj hPm ⊢; linarith
          nlinarith
    · simp [preemptSell, hjm]
  have hprof_ge : ∀ N w, w ∈ W.atDay N →
      preemptRamp a b *
        (∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range m, preemptSell P φ a b m j) - 1 ≤
      worldProfit P eval T w N := by
    intro N w hw
    rw [worldProfit_ctsPreempt_eq]
    have h1 : -1 ≤ ∑ j ∈ Finset.range (N + 1),
        preemptRem P φ a b (N + 1) j * (eval w (φ j) - P j (φ j)) := by
      have hle1 := (preemptRem_bounds P φ a b (N + 1)).2
      have hnn := (preemptRem_bounds P φ a b (N + 1)).1
      have hsum_ge : -(∑ j ∈ Finset.range (N + 1), preemptRem P φ a b (N + 1) j) ≤
          ∑ j ∈ Finset.range (N + 1),
            preemptRem P φ a b (N + 1) j * (eval w (φ j) - P j (φ j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have hw0 := (hbounds N w hw (φ j)).1
        have hP1 := (hP j (φ j)).2
        nlinarith [hnn j]
      linarith
    have h2 : preemptRamp a b *
        (∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range m, preemptSell P φ a b m j) ≤
        ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range m,
          preemptSell P φ a b m j * (P m (φ j) - P j (φ j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hsell_term_ge m j
    linarith
  -- Step 1: Universal `-1` downside bound!
  have hlo : BoundedBelowStream W eval P T := by
    refine ⟨1, fun N w hw => ?_⟩
    have hsell_nn : 0 ≤ ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range m,
        preemptSell P φ a b m j :=
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun j _ => by
        unfold preemptSell
        split_ifs
        · exact mul_nonneg ((preemptRem_bounds P φ a b m).1 j) (ctsIndGt_nonneg ..)
        · exact le_rfl
    have hge := hprof_ge N w hw
    nlinarith
  -- Step 2: Total buy volume `∑ j, preemptBuy j` is unbounded above!
  have hrem_le_buy : ∀ n j, j < n → preemptRem P φ a b n j ≤ preemptBuy P φ a b j := by
    intro n
    induction n with
    | zero => intro j h; omega
    | succ n ih =>
      intro j hlt
      rw [preemptRem_succ]
      split_ifs with hj heq
      · have hsell_nn : 0 ≤ preemptSell P φ a b n j := by
          simp only [preemptSell, hj, ↓reduceIte]
          exact mul_nonneg ((preemptRem_bounds P φ a b n).1 j) (ctsIndGt_nonneg ..)
        linarith [ih j hj]
      · subst heq; exact le_rfl
      · omega
  have hbuy_nn : ∀ j, 0 ≤ preemptBuy P φ a b j := fun j => by
    rw [preemptBuy_eq]; exact mul_nonneg (le_max_left 0 _) (ctsIndGt_nonneg ..)
  have hbuy_unb : ∀ M : R, ∃ K : ℕ, M < ∑ j ∈ Finset.range K, preemptBuy P φ a b j := by
    by_contra hbdd
    push Not at hbdd
    obtain ⟨K₀, hK₀⟩ := exists_tail_lt_of_bounded hbdd (by norm_num : (0 : R) < 1 / 2)
    have hclear : ∀ j < K₀, ∃ m, ∀ n ≥ m, preemptRem P φ a b n j = 0 := by
      intro j _
      obtain ⟨m, hjm, hhit⟩ := hrise j
      exact ⟨m + 1, preemptRem_eq_zero_of_hit P φ hab hjm hhit⟩
    choose clearDay hclearDay using hclear
    let N₁ : ℕ := (Finset.range K₀).sup fun j => if h : j < K₀ then clearDay j h else 0
    obtain ⟨n, hn_ge, hviol⟩ := hnot (max K₀ N₁)
    have hn_K₀ : K₀ ≤ n := le_trans (le_max_left K₀ N₁) hn_ge
    have hn_N₁ : N₁ ≤ n := le_trans (le_max_right K₀ N₁) hn_ge
    have hopen_lt : ∑ j ∈ Finset.range n, preemptRem P φ a b n j < 1 / 2 := by
      rw [(Finset.sum_range_add_sum_Ico _ hn_K₀).symm]
      have hpref : ∑ j ∈ Finset.range K₀, preemptRem P φ a b n j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjK : j < K₀ := Finset.mem_range.mp hj
        have hsup : clearDay j hjK ≤ N₁ := by
          have hs := Finset.le_sup (f := fun i => if h : i < K₀ then clearDay i h else 0) hj
          simpa [hjK] using hs
        exact hclearDay j hjK n (le_trans hsup hn_N₁)
      have hsuf : ∑ j ∈ Finset.Ico K₀ n, preemptRem P φ a b n j ≤
          ∑ j ∈ Finset.Ico K₀ n, preemptBuy P φ a b j :=
        Finset.sum_le_sum fun j hj => hrem_le_buy n j (Finset.mem_Ico.mp hj).2
      rw [hpref, zero_add]
      exact lt_of_le_of_lt hsuf (hK₀ n hn_K₀)
    have hbn_gt : 1 / 2 < preemptBuy P φ a b n := by
      rw [preemptBuy_eq, ctsIndLt_eq_one_of_le hδ (by linarith), mul_one]
      have : 1 - ∑ j ∈ Finset.range n, preemptRem P φ a b n j ≤
          max 0 (1 - ∑ j ∈ Finset.range n, preemptRem P φ a b n j) := le_max_right _ _
      linarith
    have htail_ge : preemptBuy P φ a b n ≤ ∑ j ∈ Finset.Ico K₀ (n + 1), preemptBuy P φ a b j :=
      Finset.single_le_sum (fun j _ => hbuy_nn j) (Finset.mem_Ico.mpr ⟨hn_K₀, Nat.lt_succ_self n⟩)
    linarith [hK₀ (n + 1) (by omega)]
  -- Step 3: Unbounded above in any limit world `w₀ ∈ W.limit`!
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P T := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨K, hK⟩ := hbuy_unb ((max M 0 + 2) / preemptRamp a b + 1)
    refine ⟨K, ?_⟩
    have hge := hprof_ge K w₀ (W.limit_subset K hw₀)
    rw [preempt_sell_conservation] at hge
    have hrem1 := (preemptRem_bounds P φ a b (K + 1)).2
    have hbuy_ge : ∑ j ∈ Finset.range K, preemptBuy P φ a b j ≤
        ∑ j ∈ Finset.range (K + 1), preemptBuy P φ a b j := by
      rw [Finset.sum_range_succ]; linarith [hbuy_nn K]
    have hnet : (max M 0 + 2) / preemptRamp a b <
        (∑ j ∈ Finset.range (K + 1), preemptBuy P φ a b j) -
        ∑ j ∈ Finset.range (K + 1), preemptRem P φ a b (K + 1) j := by linarith
    have hmul : max M 0 + 2 < preemptRamp a b *
        ((∑ j ∈ Finset.range (K + 1), preemptBuy P φ a b j) -
         ∑ j ∈ Finset.range (K + 1), preemptRem P φ a b (K + 1) j) := by
      have h1 := (div_lt_iff₀ hδ).mp hnet
      linarith
    linarith [le_max_left M 0]
  exact hLI T ⟨S, hmem, rfl⟩ (exploitsStream_of_limit_unbounded hlo hhi)

end ContinuousPreemptive

/-! ## §4 Continuous Persistence of Knowledge (`ctsPersistStrategy`) -/

section ContinuousPersistence

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Greedy fold allocating available short capacity `avail` across claims `0, ..., n`:
for each `k`, opens `short_k = avail * ctsIndGt (ε/6) (P n (φ k)) (p k + 5ε/6)` and updates
`avail' = avail - short_k`. Returns `(remaining_avail, list of short_k for k in indices)`. -/
def persistShortFold (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n : ℕ) :
    List ℕ → ExpressibleFeature Φ R → ExpressibleFeature Φ R × List (ExpressibleFeature Φ R)
  | [], avail => (avail, [])
  | k :: ks, avail =>
    let sk := .mul avail
      (ExpressibleFeature.ctsIndGtFeature (ε / 6) (.price n (φ k)) (.const (p k + 5 * ε / 6)))
    let nextAvail := ExpressibleFeature.sub avail sk
    let res := persistShortFold φ p ε n ks nextAvail
    (res.1, sk :: res.2)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem persistShortFold_length (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n : ℕ)
    (ks : List ℕ) (avail : ExpressibleFeature Φ R) :
    (persistShortFold φ p ε n ks avail).2.length = ks.length := by
  induction ks generalizing avail with
  | nil => simp [persistShortFold]
  | cons k ks ih => simp [persistShortFold, ih]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem persistShortFold_spec_rank (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n : ℕ)
    (ks : List ℕ) (avail : ExpressibleFeature Φ R) (hav : avail.rank ≤ n) :
    (persistShortFold φ p ε n ks avail).1.rank ≤ n ∧
    (persistShortFold φ p ε n ks avail).2.length = ks.length ∧
    ∀ f ∈ (persistShortFold φ p ε n ks avail).2, f.rank ≤ n := by
  induction ks generalizing avail with
  | nil => simp [persistShortFold, hav]
  | cons k ks ih =>
    simp only [persistShortFold]
    have hsk : (ExpressibleFeature.mul avail
        (ExpressibleFeature.ctsIndGtFeature (ε / 6) (.price n (φ k))
          (.const (p k + 5 * ε / 6)))).rank ≤ n := by
      simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
      omega
    have hna : (ExpressibleFeature.sub avail (.mul avail
        (ExpressibleFeature.ctsIndGtFeature (ε / 6) (.price n (φ k))
          (.const (p k + 5 * ε / 6))))).rank ≤ n := by
      simp only [ExpressibleFeature.rank_sub, max_le_iff]; exact ⟨hav, hsk⟩
    obtain ⟨hr1, hlen, hr2⟩ := ih _ hna
    refine ⟨hr1, by simp [hlen], fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact hsk
    · exact hr2 f hf'

/-- Key algebraic properties of `persistShortFold`:
(1) all opened shorts are `≥ 0`,
(2) `final_avail + ∑ shorts = initial_avail` (exact conservation),
(3) `0 ≤ final_avail`, and
(4) if ANY `k ∈ ks` has `p k + ε ≤ P n (φ k)`, then `final_avail = 0`. -/
theorem persistShortFold_eval_props (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) {ε : R} (hε : 0 < ε)
    (n : ℕ) (ks : List ℕ) (avail : ExpressibleFeature Φ R) (hav : 0 ≤ avail.eval P) :
    (∀ f ∈ (persistShortFold φ p ε n ks avail).2, 0 ≤ f.eval P) ∧
    0 ≤ (persistShortFold φ p ε n ks avail).1.eval P ∧
    (persistShortFold φ p ε n ks avail).1.eval P +
      ((persistShortFold φ p ε n ks avail).2.map fun f => f.eval P).sum = avail.eval P ∧
    ((∃ k ∈ ks, p k + ε ≤ P n (φ k)) → (persistShortFold φ p ε n ks avail).1.eval P = 0) ∧
    (∀ (i : ℕ) (hi : i < ks.length),
      let hi' : i < (persistShortFold φ p ε n ks avail).2.length := by
        rw [persistShortFold_length]; exact hi
      0 < (((persistShortFold φ p ε n ks avail).2)[i]'hi').eval P →
        p (ks[i]'hi) + 5 * ε / 6 < P n (φ (ks[i]'hi))) := by
  induction ks generalizing avail with
  | nil =>
    refine ⟨(fun _ h => by cases h), hav, (by simp [persistShortFold]),
      (fun ⟨_, h, _⟩ => by cases h), (fun _ hi => by simp at hi)⟩
  | cons k ks ih =>
    let indF := ExpressibleFeature.ctsIndGtFeature (ε / 6) (.price n (φ k))
      (.const (p k + 5 * ε / 6))
    let sk := ExpressibleFeature.mul avail indF
    let nextAvail := ExpressibleFeature.sub avail sk
    have hind0 : 0 ≤ indF.eval P := by
      simp only [indF, ExpressibleFeature.eval_ctsIndGtFeature, ExpressibleFeature.eval]
      exact ctsIndGt_nonneg ..
    have hind1 : indF.eval P ≤ 1 := by
      simp only [indF, ExpressibleFeature.eval_ctsIndGtFeature, ExpressibleFeature.eval]
      exact ctsIndGt_le_one ..
    have hsk_nn : 0 ≤ sk.eval P := mul_nonneg hav hind0
    have hna_nn : 0 ≤ nextAvail.eval P := by
      simp only [nextAvail, sk, ExpressibleFeature.eval_sub, ExpressibleFeature.eval]
      nlinarith
    obtain ⟨hnn, hfin_nn, hcons, hhit, hgt⟩ := ih nextAvail hna_nn
    refine ⟨?_, hfin_nn, ?_, ?_, ?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact hsk_nn
      · exact hnn f hf'
    · simp only [persistShortFold, List.map_cons, List.sum_cons]
      have hsub : nextAvail.eval P + sk.eval P = avail.eval P := by
        simp [nextAvail, ExpressibleFeature.eval_sub]
      linarith
    · rintro ⟨k₀, hk₀, hviol⟩
      rcases List.mem_cons.mp hk₀ with rfl | hk'
      · have hind_one : indF.eval P = 1 := by
          simp only [indF, ExpressibleFeature.eval_ctsIndGtFeature, ExpressibleFeature.eval]
          exact ctsIndGt_eq_one_of_ge (by linarith) (by linarith)
        have hna0 : nextAvail.eval P = 0 := by
          simp [nextAvail, sk, ExpressibleFeature.eval_sub, ExpressibleFeature.eval, hind_one]
        have hsum_nn :
            0 ≤ ((persistShortFold φ p ε n ks nextAvail).2.map fun f => f.eval P).sum := by
          have haux : ∀ (ls : List (ExpressibleFeature Φ R)),
              (∀ f ∈ ls, 0 ≤ f.eval P) → 0 ≤ (ls.map fun f => f.eval P).sum := by
            intro ls hls
            induction ls with
            | nil => simp
            | cons a as iha =>
              simp only [List.map_cons, List.sum_cons]
              exact add_nonneg (hls a List.mem_cons_self)
                (iha fun b hb => hls b (List.mem_cons_of_mem _ hb))
          exact haux _ hnn
        simp only [persistShortFold]
        linarith
      · exact hhit ⟨k₀, hk', hviol⟩
    · intro i hi
      dsimp only
      cases i with
      | zero =>
        intro hpos
        by_contra hle
        push Not at hle
        have hind0' : indF.eval P = 0 := by
          simp only [indF, ExpressibleFeature.eval_ctsIndGtFeature, ExpressibleFeature.eval]
          simp only [List.getElem_cons_zero] at hle
          exact ctsIndGt_eq_zero_of_le (by linarith) hle
        have hsk0 : sk.eval P = 0 := by simp [sk, ExpressibleFeature.eval, hind0']
        simp only [persistShortFold, List.getElem_cons_zero] at hpos
        change sk.eval P > 0 at hpos
        linarith
      | succ i =>
        intro hpos
        have hi' : i < ks.length := Nat.lt_of_succ_lt_succ hi
        exact hgt i hi' hpos

/-- Continuous short-holding list `persistRemFeat φ p ε n` (length `n`, storing remaining short
exposure `rem_k(n) ∈ [0, 1]` for `k < n`). -/
def persistRemFeat (φ : ℕ → Φ) (p : ℕ → R) (ε : R) : ℕ → List (ExpressibleFeature Φ R)
  | 0 => []
  | n + 1 =>
    let prev := persistRemFeat φ p ε n
    let covs := prev.zipIdx.map fun q =>
      ExpressibleFeature.sub q.1
        (.mul q.1 (ExpressibleFeature.ctsIndLtFeature (ε / 6) (.price n (φ q.2))
          (.const (p q.2 + 4 * ε / 6))))
    let avail0 := ExpressibleFeature.max (.const 0)
      (ExpressibleFeature.sub (.const 1) (sumFeat prev))
    let shorts := (persistShortFold φ p ε n (List.range (n + 1)) avail0).2
    (covs ++ [ExpressibleFeature.const (0 : R)]).zipWith (fun a b => .add a b) shorts

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem persistRemFeat_length_and_rank (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n : ℕ) :
    (persistRemFeat φ p ε n).length = n ∧
    ∀ f ∈ persistRemFeat φ p ε n, f.rank ≤ n := by
  induction n with
  | zero => simp [persistRemFeat]
  | succ n ih =>
    rcases ih with ⟨hlen, hrank⟩
    let avail0 : ExpressibleFeature Φ R := ExpressibleFeature.max (.const 0)
      (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε n)))
    have hav : avail0.rank ≤ n := by
      have hsum := sumFeat_rank_le (persistRemFeat φ p ε n) hrank
      simp only [avail0, ExpressibleFeature.rank, ExpressibleFeature.rank_sub, max_le_iff]; omega
    have hfold := persistShortFold_spec_rank φ p ε n (List.range (n + 1)) avail0 hav
    have hlen_covs : (((persistRemFeat φ p ε n).zipIdx.map
        fun (q : ExpressibleFeature Φ R × ℕ) =>
          ExpressibleFeature.sub q.1
            (.mul q.1 (ExpressibleFeature.ctsIndLtFeature (ε / 6) (.price n (φ q.2))
              (.const (p q.2 + 4 * ε / 6))))) ++
        [ExpressibleFeature.const (0 : R)]).length = n + 1 := by
      simp [hlen]
    constructor
    · simp only [persistRemFeat, List.length_zipWith, hlen_covs, persistShortFold_length,
        List.length_range, min_self]
    · intro f hf
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_of_mem_zipWith hf
      have ha_r : a.rank ≤ n := by
        rcases List.mem_append.mp ha with ha1 | ha2
        · rcases List.mem_map.mp ha1 with ⟨⟨g, j⟩, hmem, rfl⟩
          have hgr := hrank g (mem_of_mem_zipIdx hmem)
          simp only [ExpressibleFeature.rank_sub, ExpressibleFeature.rank,
            ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]
          omega
        · rcases List.mem_singleton.mp ha2 with rfl
          simp [ExpressibleFeature.rank]
      have hb_r : b.rank ≤ n := hfold.2.2 b hb
      simp only [ExpressibleFeature.rank, max_le_iff]; omega

/-- **Continuous Stateful Persistence Upper `ExprStrategy` (`ctsPersistUpperStrategy`)**:
Covers open shorts on `k < n` when `P n (φ k) ≤ p k + 4ε/6` and opens new shorts across `k ≤ n`
via the greedy fold when `P n (φ k) ≥ p k + 5ε/6`! -/
def ctsPersistUpperStrategy (φ : ℕ → Φ) (p : ℕ → R) (ε : R) : ExprStrategy Φ R where
  day n :=
    let prev := persistRemFeat φ p ε n
    let avail0 := ExpressibleFeature.max (.const 0)
      (ExpressibleFeature.sub (.const 1) (sumFeat prev))
    let shorts := (persistShortFold φ p ε n (List.range (n + 1)) avail0).2
    let coverOrders := prev.zipIdx.map fun q =>
      (φ q.2, .mul q.1 (ExpressibleFeature.ctsIndLtFeature (ε / 6) (.price n (φ q.2))
        (.const (p q.2 + 4 * ε / 6))))
    let shortOrders := shorts.zipIdx.map fun q =>
      (φ q.2, .mul (.const (-1)) q.1)
    ⟨coverOrders ++ shortOrders⟩
  causal n := by
    have hrank := (persistRemFeat_length_and_rank φ p ε n).2
    have hav : (ExpressibleFeature.max (.const (0 : R))
        (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε n)))).rank ≤ n := by
      have hsum := sumFeat_rank_le (persistRemFeat φ p ε n) hrank
      simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_sub, max_le_iff]; omega
    have hfold := persistShortFold_spec_rank φ p ε n (List.range (n + 1)) _ hav
    rw [dayStrategy_rank_append, max_le_iff]
    constructor
    · refine dayStrategy_rank_le_of_forall _ n fun q hq => ?_
      rcases List.mem_map.mp hq with ⟨⟨g, j⟩, hmem, rfl⟩
      have hgr := hrank g (mem_of_mem_zipIdx hmem)
      simp only [ExpressibleFeature.rank, ExpressibleFeature.ctsIndLtFeature,
        ExpressibleFeature.rank_ctsIndGtFeature, max_le_iff]; omega
    · refine dayStrategy_rank_le_of_forall _ n fun q hq => ?_
      rcases List.mem_map.mp hq with ⟨⟨g, j⟩, hmem, rfl⟩
      have hgr := hfold.2.2 g (mem_of_mem_zipIdx hmem)
      simp only [ExpressibleFeature.rank, max_le_iff]; omega

/-- Evaluated short exposure `rem_k(n)` at the start of day `n` (`0` for `n ≤ k`). -/
def persistRem (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n k : ℕ) : R :=
  if h : k < n then
    ((persistRemFeat φ p ε n)[k]'(by
      rw [(persistRemFeat_length_and_rank φ p ε n).1]; exact h)).eval P
  else 0

/-- Evaluated cover volume on day `n` for claim `φ k` (`0` for `n ≤ k`). -/
def persistCov (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n k : ℕ) : R :=
  if k < n then
    persistRem P φ p ε n k * ctsIndLt (ε / 6) (P n (φ k)) (p k + 4 * ε / 6)
  else 0

/-- Evaluated new short volume opened on day `n` for claim `φ k` (`0` for `n < k`). -/
def persistShort (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n k : ℕ) : R :=
  let avail0 := ExpressibleFeature.max (.const 0)
    (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε n)))
  let shorts := (persistShortFold φ p ε n (List.range (n + 1)) avail0).2
  if h : k < shorts.length then (shorts[k]'h).eval P else 0

omit [IsStrictOrderedRing R] in
theorem persistRem_sum_eq_sumFeat (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n : ℕ) :
    (sumFeat (persistRemFeat φ p ε n)).eval P =
      ∑ k ∈ Finset.range n, persistRem P φ p ε n k := by
  rw [sumFeat_eval, list_map_eval_sum_eq_finset_sum P _ (persistRemFeat_length_and_rank φ p ε n).1]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [persistRem, Finset.mem_range.mp hk]

omit [IsStrictOrderedRing R] in
theorem persistShort_sum_eq (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n : ℕ) :
    let avail0 := ExpressibleFeature.max (.const 0)
      (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε n)))
    ((persistShortFold φ p ε n (List.range (n + 1)) avail0).2.map fun f => f.eval P).sum =
      ∑ k ∈ Finset.range (n + 1), persistShort P φ p ε n k := by
  intro avail0
  have hlen : (persistShortFold φ p ε n (List.range (n + 1)) avail0).2.length = n + 1 := by
    rw [persistShortFold_length, List.length_range]
  rw [list_map_eval_sum_eq_finset_sum P _ hlen]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : k < n + 1 := Finset.mem_range.mp hk
  simp [persistShort, avail0, hlen, hk1]

theorem persistRem_succ (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (n k : ℕ) :
    persistRem P φ p ε (n + 1) k =
      if k < n + 1 then
        (persistRem P φ p ε n k - persistCov P φ p ε n k) + persistShort P φ p ε n k
      else 0 := by
  have hlen := (persistRemFeat_length_and_rank φ p ε n).1
  let avail0 := ExpressibleFeature.max (.const 0)
    (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε n)))
  have hlen_sh : (persistShortFold φ p ε n (List.range (n + 1)) avail0).2.length = n + 1 := by
    rw [persistShortFold_length, List.length_range]
  by_cases hlt1 : k < n + 1
  · simp only [persistRem, hlt1, ↓reduceDIte, ↓reduceIte]
    conv_lhs => simp only [persistRemFeat]
    rw [List.getElem_zipWith]
    simp only [ExpressibleFeature.eval]
    congr 1
    · by_cases hlt : k < n
      · have hlt_c : k < ((persistRemFeat φ p ε n).zipIdx.map fun q =>
            ExpressibleFeature.sub q.1
              (.mul q.1 (ExpressibleFeature.ctsIndLtFeature (ε / 6) (.price n (φ q.2))
                (.const (p q.2 + 4 * ε / 6))))).length := by simp [hlen, hlt]
        rw [List.getElem_append_left hlt_c]
        simp only [List.getElem_map, List.getElem_zipIdx, zero_add, ExpressibleFeature.eval_sub,
          ExpressibleFeature.eval, ExpressibleFeature.ctsIndLtFeature,
          ExpressibleFeature.eval_ctsIndGtFeature, persistCov, persistRem, hlt, ↓reduceIte,
          ↓reduceDIte, ctsIndLt]
      · have heq : k = n := by omega
        subst heq
        have hlen_c : ((persistRemFeat φ p ε k).zipIdx.map fun q =>
            ExpressibleFeature.sub q.1
              (.mul q.1 (ExpressibleFeature.ctsIndLtFeature (ε / 6) (.price k (φ q.2))
                (.const (p q.2 + 4 * ε / 6))))).length = k := by simp [hlen]
        rw [List.getElem_append_right (by omega)]
        simp [hlen_c, ExpressibleFeature.eval, persistCov]
    · simp [persistShort, avail0, hlen_sh, hlt1]
  · simp [persistRem, hlt1]

/-- **Persistence Semaphore Invariant (`persistRem_bounds`)**:
`0 ≤ persistRem n k` and `∑_{k < n} persistRem n k ≤ 1` ALWAYS! -/
theorem persistRem_bounds (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) {ε : R} (hε : 0 < ε) (n : ℕ) :
    (∀ k, 0 ≤ persistRem P φ p ε n k) ∧
    ∑ k ∈ Finset.range n, persistRem P φ p ε n k ≤ 1 := by
  induction n with
  | zero => exact ⟨fun k => by simp [persistRem], by simp⟩
  | succ n ih =>
    rcases ih with ⟨hnn, hsum⟩
    let avail0 := ExpressibleFeature.max (.const 0)
      (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε n)))
    have hav_nn : 0 ≤ avail0.eval P := by
      simp only [avail0, ExpressibleFeature.eval]; exact le_max_left 0 _
    have hav_eq : avail0.eval P = 1 - ∑ k ∈ Finset.range n, persistRem P φ p ε n k := by
      simp only [avail0, ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
        persistRem_sum_eq_sumFeat]
      exact max_eq_right (by linarith)
    have hfold := persistShortFold_eval_props P φ p hε n (List.range (n + 1)) avail0 hav_nn
    have hsh_nn : ∀ k, 0 ≤ persistShort P φ p ε n k := fun k => by
      unfold persistShort
      dsimp only
      split_ifs with hk
      · exact hfold.1 _ (List.getElem_mem hk)
      · exact le_rfl
    have hrem_nn : ∀ k, 0 ≤ persistRem P φ p ε (n + 1) k := fun k => by
      rw [persistRem_succ]
      split_ifs with hk1
      · have hdiff : 0 ≤ persistRem P φ p ε n k - persistCov P φ p ε n k := by
          unfold persistCov
          split_ifs
          · have h1 : ctsIndLt (ε / 6) (P n (φ k)) (p k + 4 * ε / 6) ≤ 1 := ctsIndGt_le_one ..
            nlinarith [hnn k]
          · linarith [hnn k]
        linarith [hsh_nn k]
      · exact le_rfl
    refine ⟨hrem_nn, ?_⟩
    have hsum_eq : ∑ k ∈ Finset.range (n + 1), persistRem P φ p ε (n + 1) k =
        (∑ k ∈ Finset.range n, (persistRem P φ p ε n k - persistCov P φ p ε n k)) +
        ∑ k ∈ Finset.range (n + 1), persistShort P φ p ε n k := by
      have h1 : ∑ k ∈ Finset.range (n + 1), persistRem P φ p ε (n + 1) k =
          (∑ k ∈ Finset.range (n + 1), (persistRem P φ p ε n k - persistCov P φ p ε n k)) +
          ∑ k ∈ Finset.range (n + 1), persistShort P φ p ε n k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [persistRem_succ]; simp only [Finset.mem_range.mp hk, ↓reduceIte]
      rw [h1, Finset.sum_range_succ (f := fun k => persistRem P φ p ε n k - persistCov P φ p ε n k)]
      simp [persistRem, persistCov]
    have hcov_nn : 0 ≤ ∑ k ∈ Finset.range n, persistCov P φ p ε n k :=
      Finset.sum_nonneg fun k hk => by
        simp only [persistCov, Finset.mem_range.mp hk, ↓reduceIte]
        exact mul_nonneg (hnn k) (ctsIndGt_nonneg ..)
    have hsh_sum : ∑ k ∈ Finset.range (n + 1), persistShort P φ p ε n k ≤ avail0.eval P := by
      rw [← persistShort_sum_eq]
      linarith [hfold.2.1, hfold.2.2.1]
    rw [hsum_eq, Finset.sum_sub_distrib]
    linarith

/-- Day-`n` profit of `ctsPersistUpperStrategy`. -/
theorem dayProfit_ctsPersist_eq (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (w : World) (n : ℕ) :
    dayProfit P eval ((ctsPersistUpperStrategy φ p ε).toTrader P) w n =
      (∑ k ∈ Finset.range n, persistCov P φ p ε n k * (eval w (φ k) - P n (φ k))) -
      ∑ k ∈ Finset.range (n + 1), persistShort P φ p ε n k * (eval w (φ k) - P n (φ k)) := by
  unfold dayProfit ExprStrategy.toTrader ctsPersistUpperStrategy
  dsimp only
  rw [dayStrategy_toPortfolio_append, portfolioProfit_add]
  have hcov :
      portfolioProfit P eval
        ((DayStrategy.mk ((persistRemFeat φ p ε n).zipIdx.map fun q =>
          (φ q.2, .mul q.1 (ExpressibleFeature.ctsIndLtFeature (ε / 6) (.price n (φ q.2))
            (.const (p q.2 + 4 * ε / 6)))))).toPortfolio P) w n =
      ∑ k ∈ Finset.range n, persistCov P φ p ε n k * (eval w (φ k) - P n (φ k)) := by
    have haux : ∀ (ls : List (ExpressibleFeature Φ R)) (off : ℕ),
        portfolioProfit P eval
          ((DayStrategy.mk ((ls.zipIdx off).map fun q =>
            (φ q.2, .mul q.1 (ExpressibleFeature.ctsIndLtFeature (ε / 6) (.price n (φ q.2))
              (.const (p q.2 + 4 * ε / 6)))))).toPortfolio P) w n =
        ∑ k ∈ Finset.range ls.length,
          if h : k < ls.length then
            ((ls[k]'h).eval P * ctsIndLt (ε / 6) (P n (φ (off + k))) (p (off + k) + 4 * ε / 6)) *
              (eval w (φ (off + k)) - P n (φ (off + k)))
          else 0 := by
      intro ls
      induction ls with
      | nil => intro off; simp [DayStrategy.toPortfolio, portfolioProfit_zero]
      | cons g gs ih =>
        intro off
        simp only [List.zipIdx_cons, List.map_cons, DayStrategy.toPortfolio, List.foldr_cons,
          portfolioProfit_add, portfolioProfit_single, ExpressibleFeature.eval,
          ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.eval_ctsIndGtFeature, ctsIndLt,
          List.length_cons, Finset.sum_range_succ', Nat.zero_lt_succ, ↓reduceDIte,
          List.getElem_cons_zero, add_zero]
        have hih := ih (off + 1)
        simp only [DayStrategy.toPortfolio, ExpressibleFeature.ctsIndLtFeature, ctsIndLt] at hih
        rw [hih, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with h1 h2
        · have hidx : off + 1 + k = off + (k + 1) := by omega
          simp only [List.getElem_cons_succ, hidx]
        · omega
        · omega
        · rfl
    rw [haux (persistRemFeat φ p ε n) 0]
    have hlen := (persistRemFeat_length_and_rank φ p ε n).1
    refine Finset.sum_congr (by rw [hlen]) fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    simp [persistCov, persistRem, hkn, hlen]
  have hsh :
      portfolioProfit P eval
        ((DayStrategy.mk (((persistShortFold φ p ε n (List.range (n + 1))
          (ExpressibleFeature.max (.const 0)
            (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε n))))).2).zipIdx.map
          fun q => (φ q.2, .mul (.const (-1)) q.1))).toPortfolio P) w n =
      -(∑ k ∈ Finset.range (n + 1), persistShort P φ p ε n k * (eval w (φ k) - P n (φ k))) := by
    have haux : ∀ (ls : List (ExpressibleFeature Φ R)) (off : ℕ),
        portfolioProfit P eval
          ((DayStrategy.mk ((ls.zipIdx off).map fun q =>
            (φ q.2, .mul (.const (-1)) q.1))).toPortfolio P) w n =
        -(∑ k ∈ Finset.range ls.length,
          if h : k < ls.length then
            (ls[k]'h).eval P * (eval w (φ (off + k)) - P n (φ (off + k)))
          else 0) := by
      intro ls
      induction ls with
      | nil => intro off; simp [DayStrategy.toPortfolio, portfolioProfit_zero]
      | cons g gs ih =>
        intro off
        simp only [List.zipIdx_cons, List.map_cons, DayStrategy.toPortfolio, List.foldr_cons,
          portfolioProfit_add, portfolioProfit_single, ExpressibleFeature.eval, List.length_cons,
          Finset.sum_range_succ', Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, add_zero]
        have hih := ih (off + 1)
        simp only [DayStrategy.toPortfolio] at hih
        rw [hih]
        have hsum_eq :
            (∑ k ∈ Finset.range gs.length,
              if h : k < gs.length then
                gs[k].eval P * (eval w (φ (off + 1 + k)) - P n (φ (off + 1 + k)))
              else 0) =
            ∑ k ∈ Finset.range gs.length,
              if h : k + 1 < gs.length + 1 then
                (g :: gs)[k + 1].eval P * (eval w (φ (off + (k + 1))) - P n (φ (off + (k + 1))))
              else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with h1 h2
          · have hidx : off + 1 + k = off + (k + 1) := by omega
            simp only [List.getElem_cons_succ, hidx]
          · omega
          · omega
          · rfl
        rw [hsum_eq]; ring
    let avail0 := ExpressibleFeature.max (.const 0)
      (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε n)))
    have hlen : (persistShortFold φ p ε n (List.range (n + 1)) avail0).2.length = n + 1 := by
      rw [persistShortFold_length, List.length_range]
    rw [haux _ 0]
    congr 1
    refine Finset.sum_congr (by rw [hlen]) fun k hk => ?_
    have hk1 : k < n + 1 := Finset.mem_range.mp hk
    simp [persistShort, avail0, hlen, hk1]
  rw [hcov, hsh]; ring

/-- Conservation of short exposure:
`∑_{m ≤ N} ∑_{k < m} cov_k(m) = ∑_{m ≤ N} ∑_{k ≤ m} short_k(m) - ∑_{k ≤ N} rem_k(N + 1)`. -/
theorem persist_cov_conservation (P : Market Φ R) (φ : ℕ → Φ) (p : ℕ → R) (ε : R) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range m, persistCov P φ p ε m k =
      (∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (m + 1), persistShort P φ p ε m k) -
      ∑ k ∈ Finset.range (N + 1), persistRem P φ p ε (N + 1) k := by
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty]
    rw [persistRem_succ]; simp [persistRem, persistCov]
  | succ N ih =>
    rw [Finset.sum_range_succ (n := N + 1) (f := fun m => ∑ k ∈ Finset.range m, _), ih,
      Finset.sum_range_succ (n := N + 1) (f := fun m => ∑ k ∈ Finset.range (m + 1), _)]
    have hrem : ∑ k ∈ Finset.range (N + 2), persistRem P φ p ε (N + 2) k =
        (∑ k ∈ Finset.range (N + 1), persistRem P φ p ε (N + 1) k) -
        (∑ k ∈ Finset.range (N + 1), persistCov P φ p ε (N + 1) k) +
        ∑ k ∈ Finset.range (N + 2), persistShort P φ p ε (N + 1) k := by
      have h1 : ∑ k ∈ Finset.range (N + 2), persistRem P φ p ε (N + 2) k =
          (∑ k ∈ Finset.range (N + 2),
            (persistRem P φ p ε (N + 1) k - persistCov P φ p ε (N + 1) k)) +
          ∑ k ∈ Finset.range (N + 2), persistShort P φ p ε (N + 1) k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [persistRem_succ]; simp only [Finset.mem_range.mp hk, ↓reduceIte]
      rw [h1, Finset.sum_range_succ (n := N + 1)
        (f := fun k => persistRem P φ p ε (N + 1) k - persistCov P φ p ε (N + 1) k)]
      simp only [persistRem, persistCov, lt_irrefl, ↓reduceDIte, ↓reduceIte, sub_self, add_zero,
        Finset.sum_sub_distrib]
    linarith

/-- **World-Profit Lower Bound of `ctsPersistUpperStrategy`**:
With reference price `q_k = p k + 5ε/6`,
`worldProfit(w, N) ≥ ∑_{k ≤ N} rem_k(N+1) * (q_k - eval w (φ k)) + (ε/6) * ∑ cov_k(m)`! -/
theorem worldProfit_ctsPersist_ge (P : Market Φ R) (eval : World → Φ → R)
    (φ : ℕ → Φ) (p : ℕ → R) {ε : R} (hε : 0 < ε) (w : World) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), persistRem P φ p ε (N + 1) k * (p k + 5 * ε / 6 - eval w (φ k))) +
    (ε / 6) * (∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range m, persistCov P φ p ε m k) ≤
      worldProfit P eval ((ctsPersistUpperStrategy φ p ε).toTrader P) w N := by
  have hsh_ge : ∀ n k, k < n + 1 →
      persistShort P φ p ε n k * (p k + 5 * ε / 6 - eval w (φ k)) ≤
        -(persistShort P φ p ε n k * (eval w (φ k) - P n (φ k))) := by
    intro n k hk1
    let avail0 := ExpressibleFeature.max (.const 0)
      (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε n)))
    have hav_nn : 0 ≤ avail0.eval P := by
      simp only [avail0, ExpressibleFeature.eval]; exact le_max_left 0 _
    have hfold := persistShortFold_eval_props P φ p hε n (List.range (n + 1)) avail0 hav_nn
    have hlen : (persistShortFold φ p ε n (List.range (n + 1)) avail0).2.length = n + 1 := by
      rw [persistShortFold_length, List.length_range]
    have hsh_nn : 0 ≤ persistShort P φ p ε n k := by
      simp only [persistShort, avail0, hlen, hk1, ↓reduceDIte]
      exact hfold.1 _ (List.getElem_mem _)
    by_cases h0 : persistShort P φ p ε n k = 0
    · simp [h0]
    · have hpos : 0 < persistShort P φ p ε n k := lt_of_le_of_ne hsh_nn (Ne.symm h0)
      have hpos' :
          0 < ((persistShortFold φ p ε n (List.range (n + 1)) avail0).2[k]'(by omega)).eval P := by
        simpa [persistShort, avail0, hlen, hk1] using hpos
      have hgt := hfold.2.2.2.2 k (by simp [hk1]) hpos'
      simp only [List.getElem_range] at hgt
      nlinarith
  have hcov_ge : ∀ n k, k < n →
      persistCov P φ p ε n k * (eval w (φ k) - (p k + 5 * ε / 6)) +
        (ε / 6) * persistCov P φ p ε n k ≤
        persistCov P φ p ε n k * (eval w (φ k) - P n (φ k)) := by
    intro n k hkn
    have hrem_nn := (persistRem_bounds P φ p hε n).1 k
    by_cases hhi : p k + 4 * ε / 6 ≤ P n (φ k)
    · have hc0 : persistCov P φ p ε n k = 0 := by
        simp only [persistCov, hkn, ↓reduceIte]
        rw [ctsIndLt_eq_zero_of_ge (by linarith) hhi, mul_zero]
      simp [hc0]
    · push Not at hhi
      have hcov_nn : 0 ≤ persistCov P φ p ε n k := by
        simp only [persistCov, hkn, ↓reduceIte]
        exact mul_nonneg hrem_nn (ctsIndGt_nonneg ..)
      nlinarith
  induction N with
  | zero =>
    unfold worldProfit
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, mul_zero, add_zero]
    rw [dayProfit_ctsPersist_eq, persistRem_succ]
    simp only [Nat.zero_lt_one, ↓reduceIte, persistRem, lt_irrefl, ↓reduceDIte, persistCov,
      sub_self, zero_add, Finset.range_zero, Finset.sum_empty, Finset.range_one,
      Finset.sum_singleton, zero_sub]
    exact hsh_ge 0 0 Nat.zero_lt_one
  | succ N ih =>
    rw [worldProfit_succ, dayProfit_ctsPersist_eq,
      Finset.sum_range_succ (n := N + 1)
        (f := fun m => ∑ k ∈ Finset.range m, persistCov P φ p ε m k)]
    have hrem_split :
        ∑ k ∈ Finset.range (N + 2),
          persistRem P φ p ε (N + 2) k * (p k + 5 * ε / 6 - eval w (φ k)) =
        (∑ k ∈ Finset.range (N + 1),
          persistRem P φ p ε (N + 1) k * (p k + 5 * ε / 6 - eval w (φ k))) -
        (∑ k ∈ Finset.range (N + 1),
          persistCov P φ p ε (N + 1) k * (p k + 5 * ε / 6 - eval w (φ k))) +
        ∑ k ∈ Finset.range (N + 2),
          persistShort P φ p ε (N + 1) k * (p k + 5 * ε / 6 - eval w (φ k)) := by
      have h1 : ∑ k ∈ Finset.range (N + 2),
          persistRem P φ p ε (N + 2) k * (p k + 5 * ε / 6 - eval w (φ k)) =
          (∑ k ∈ Finset.range (N + 2),
            (persistRem P φ p ε (N + 1) k - persistCov P φ p ε (N + 1) k) *
              (p k + 5 * ε / 6 - eval w (φ k))) +
          ∑ k ∈ Finset.range (N + 2),
            persistShort P φ p ε (N + 1) k * (p k + 5 * ε / 6 - eval w (φ k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [persistRem_succ]; simp only [Finset.mem_range.mp hk, ↓reduceIte]; ring
      rw [h1, Finset.sum_range_succ (n := N + 1)
        (f := fun k => (persistRem P φ p ε (N + 1) k - persistCov P φ p ε (N + 1) k) * _)]
      simp only [persistRem, persistCov, lt_irrefl, ↓reduceDIte, ↓reduceIte, sub_self, zero_mul,
        add_zero]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hcov_sum :
        -(∑ k ∈ Finset.range (N + 1),
            persistCov P φ p ε (N + 1) k * (p k + 5 * ε / 6 - eval w (φ k))) +
        (ε / 6) * (∑ k ∈ Finset.range (N + 1), persistCov P φ p ε (N + 1) k) ≤
        ∑ k ∈ Finset.range (N + 1),
          persistCov P φ p ε (N + 1) k * (eval w (φ k) - P (N + 1) (φ k)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      have h := hcov_ge (N + 1) k (Finset.mem_range.mp hk)
      linarith
    have hsh_sum :
        ∑ k ∈ Finset.range (N + 2),
          persistShort P φ p ε (N + 1) k * (p k + 5 * ε / 6 - eval w (φ k)) ≤
        -(∑ k ∈ Finset.range (N + 2),
          persistShort P φ p ε (N + 1) k * (eval w (φ k) - P (N + 1) (φ k))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k hk => hsh_ge (N + 1) k (Finset.mem_range.mp hk)
    rw [hrem_split, mul_add]
    linarith

/-- **Continuous Persistence of Knowledge (Upper Half) inside `ExprStrategy`**:
If `P m (φ k) ≤ p k + ε / 2` arbitrarily late for every `k`, then eventually
`∀ m ≥ n, P m (φ n) < p n + ε`! -/
theorem expr_persistence_of_knowledge_upper [Archimedean R]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → R}
    {E : EfficiencyClass Φ R} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (φ : ℕ → Φ) (p : ℕ → R) {ε : R} (hε : 0 < ε)
    (hp0 : ∀ k, 0 ≤ p k)
    (hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ k, eval w (φ k) ≤ 1)
    (hlim : ∀ k N, ∃ m ≥ N, P m (φ k) ≤ p k + ε / 2)
    (hmem : ctsPersistUpperStrategy φ p ε ∈ E.strategies) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, P m (φ n) < p n + ε := by
  by_contra hnot
  push Not at hnot
  let S := ctsPersistUpperStrategy φ p ε
  let T := S.toTrader P
  have hprof_ge : ∀ N w, w ∈ W.atDay N →
      (ε / 6) * (∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range m, persistCov P φ p ε m k) - 1 ≤
        worldProfit P eval T w N := by
    intro N w hw
    have hge := worldProfit_ctsPersist_ge P eval φ p hε w N
    have hrem1 := (persistRem_bounds P φ p hε (N + 1)).2
    have hnn := (persistRem_bounds P φ p hε (N + 1)).1
    have hopen : -(∑ k ∈ Finset.range (N + 1), persistRem P φ p ε (N + 1) k) ≤
        ∑ k ∈ Finset.range (N + 1),
          persistRem P φ p ε (N + 1) k * (p k + 5 * ε / 6 - eval w (φ k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have hpk := hp0 k
      have hw1 := hbounds N w hw k
      nlinarith [hnn k]
    linarith
  -- Step 1: Universal `-1` downside bound!
  have hlo : BoundedBelowStream W eval P T := by
    refine ⟨1, fun N w hw => ?_⟩
    have hcov_nn : 0 ≤ ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range m,
        persistCov P φ p ε m k :=
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k hk => by
        simp only [persistCov, Finset.mem_range.mp hk, ↓reduceIte]
        exact mul_nonneg ((persistRem_bounds P φ p hε m).1 k) (ctsIndGt_nonneg ..)
    have hge := hprof_ge N w hw
    nlinarith
  -- Step 2: Total opened shorts `∑_m ∑_{k ≤ m} persistShort m k` is unbounded above!
  let dayShort : ℕ → R := fun m => ∑ k ∈ Finset.range (m + 1), persistShort P φ p ε m k
  have hsh_nn : ∀ m k, 0 ≤ persistShort P φ p ε m k := fun m k => by
    let avail0 := ExpressibleFeature.max (.const 0)
      (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε m)))
    have hav_nn : 0 ≤ avail0.eval P := by
      simp only [avail0, ExpressibleFeature.eval]; exact le_max_left 0 _
    have hfold := persistShortFold_eval_props P φ p hε m (List.range (m + 1)) avail0 hav_nn
    unfold persistShort
    dsimp only
    split_ifs with hk
    · exact hfold.1 _ (List.getElem_mem hk)
    · exact le_rfl
  have hds_nn : ∀ m, 0 ≤ dayShort m := fun m => Finset.sum_nonneg fun k _ => hsh_nn m k
  -- Bound `rem_k(n)` after day `M_k` when `P M_k (φ k) ≤ p k + ε / 2`:
  have hrem_after_hit : ∀ (k m₀ : ℕ), k < m₀ → P m₀ (φ k) ≤ p k + ε / 2 →
      ∀ n ≥ m₀ + 1, persistRem P φ p ε n k ≤ ∑ t ∈ Finset.Ico m₀ n, persistShort P φ p ε t k := by
    intro k m₀ hkm₀ hhit n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [persistRem_succ]; simp only [show k < m₀ + 1 by omega, ↓reduceIte, persistCov, hkm₀]
      rw [ctsIndLt_eq_one_of_le (by linarith) (by linarith), mul_one, sub_self, zero_add]
      simp [Nat.Ico_succ_singleton]
    | succ n hmn ih =>
      rw [persistRem_succ]; simp only [show k < n + 1 by omega, ↓reduceIte]
      have hcov_nn : 0 ≤ persistCov P φ p ε n k := by
        unfold persistCov
        split_ifs
        · exact mul_nonneg ((persistRem_bounds P φ p hε n).1 k) (ctsIndGt_nonneg ..)
        · exact le_rfl
      have hsum_succ : ∑ t ∈ Finset.Ico m₀ (n + 1), persistShort P φ p ε t k =
          (∑ t ∈ Finset.Ico m₀ n, persistShort P φ p ε t k) + persistShort P φ p ε n k := by
        rw [Finset.sum_Ico_succ_top (by omega)]
      linarith
  have hshort_unb : ∀ M : R, ∃ K : ℕ, M < ∑ m ∈ Finset.range K, dayShort m := by
    by_contra hbdd
    push Not at hbdd
    obtain ⟨K₀, hK₀⟩ := exists_tail_lt_of_bounded hbdd (by norm_num : (0 : R) < 1 / 4)
    -- For every `k < K₀`, pick a cover day `m_k ≥ max K₀ (k + 1)` with `P m_k (φ k) ≤ p k + ε / 2`!
    have hcov_day : ∀ k < K₀, ∃ m, max K₀ (k + 1) ≤ m ∧ P m (φ k) ≤ p k + ε / 2 :=
      fun k _ => hlim k (max K₀ (k + 1))
    choose covDay hcovDay using hcov_day
    let N₁ : ℕ := ((Finset.range K₀).sup fun k => if h : k < K₀ then covDay k h else 0) + 1
    obtain ⟨n₀, hn₀_ge, m, hmn₀, hviol⟩ := hnot (max K₀ N₁)
    have hm_K₀ : K₀ ≤ m := le_trans (le_max_left K₀ N₁) (le_trans hn₀_ge hmn₀)
    have hm_N₁ : N₁ ≤ m := le_trans (le_max_right K₀ N₁) (le_trans hn₀_ge hmn₀)
    -- Bound total open exposure `∑_{k < m} persistRem m k < 1 / 2`:
    have hopen_lt : ∑ k ∈ Finset.range m, persistRem P φ p ε m k < 1 / 2 := by
      rw [(Finset.sum_range_add_sum_Ico _ hm_K₀).symm]
      -- Prefix `k < K₀`: cleared at `covDay k ≥ K₀`, so `rem_k(m) ≤ ∑_{t ∈ [K₀, m)} short_k(t)`!
      have hpref : ∑ k ∈ Finset.range K₀, persistRem P φ p ε m k ≤
          ∑ t ∈ Finset.Ico K₀ m, dayShort t := by
        calc ∑ k ∈ Finset.range K₀, persistRem P φ p ε m k
            ≤ ∑ k ∈ Finset.range K₀, ∑ t ∈ Finset.Ico K₀ m, persistShort P φ p ε t k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkK : k < K₀ := Finset.mem_range.mp hk
              have hspec := hcovDay k hkK
              have hsup : covDay k hkK + 1 ≤ N₁ := by
                have hs := Finset.le_sup (f := fun i => if h : i < K₀ then covDay i h else 0) hk
                simp only [hkK, ↓reduceDIte] at hs
                omega
              have h1 := hrem_after_hit k (covDay k hkK) (by omega) hspec.2 m (le_trans hsup hm_N₁)
              refine le_trans h1 (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => hsh_nn t k)
              intro t ht
              have ⟨h1t, h2t⟩ := Finset.mem_Ico.mp ht
              exact Finset.mem_Ico.mpr ⟨by omega, h2t⟩
          _ = ∑ t ∈ Finset.Ico K₀ m, ∑ k ∈ Finset.range K₀, persistShort P φ p ε t k :=
              Finset.sum_comm
          _ ≤ ∑ t ∈ Finset.Ico K₀ m, dayShort t := by
              refine Finset.sum_le_sum fun t ht => ?_
              have htK : K₀ ≤ t := (Finset.mem_Ico.mp ht).1
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                fun k _ _ => hsh_nn t k
      -- Suffix `K₀ ≤ k < m`: every `rem_k(m)` was only opened at days `t ∈ [K₀, m)`!
      have hrem_le_all : ∀ n k, persistRem P φ p ε n k ≤
          ∑ t ∈ Finset.Ico k n, persistShort P φ p ε t k := by
        intro n
        induction n with
        | zero => intro k; simp [persistRem]
        | succ n ih =>
          intro k
          rw [persistRem_succ]
          split_ifs with hk1
          · by_cases hkn : k < n
            · have hcov_nn : 0 ≤ persistCov P φ p ε n k := by
                simp only [persistCov, hkn, ↓reduceIte]
                exact mul_nonneg ((persistRem_bounds P φ p hε n).1 k) (ctsIndGt_nonneg ..)
              rw [Finset.sum_Ico_succ_top (Nat.le_of_lt hkn)]
              linarith [ih k]
            · have heq : k = n := by omega
              subst heq
              simp [persistRem, persistCov, Nat.Ico_succ_singleton]
          · exact Finset.sum_nonneg fun t _ => hsh_nn t k
      have hsuf : ∑ k ∈ Finset.Ico K₀ m, persistRem P φ p ε m k ≤
          ∑ t ∈ Finset.Ico K₀ m, dayShort t := by
        calc ∑ k ∈ Finset.Ico K₀ m, persistRem P φ p ε m k
            ≤ ∑ k ∈ Finset.Ico K₀ m, ∑ t ∈ Finset.Ico K₀ m, persistShort P φ p ε t k := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hkK : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
              refine le_trans (hrem_le_all m k)
                (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => hsh_nn t k)
              intro t ht
              have ⟨h1t, h2t⟩ := Finset.mem_Ico.mp ht
              exact Finset.mem_Ico.mpr ⟨le_trans hkK h1t, h2t⟩
          _ = ∑ t ∈ Finset.Ico K₀ m, ∑ k ∈ Finset.Ico K₀ m, persistShort P φ p ε t k :=
              Finset.sum_comm
          _ ≤ ∑ t ∈ Finset.Ico K₀ m, dayShort t := by
              refine Finset.sum_le_sum fun t ht => ?_
              have htm : t < m := (Finset.mem_Ico.mp ht).2
              -- Actually for `k > t`, `persistShort t k = 0`!
              have hzero : ∀ k, t + 1 ≤ k → persistShort P φ p ε t k = 0 := by
                intro k hk
                let av := ExpressibleFeature.max (.const 0)
                  (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε t)))
                have hlen :
                    (persistShortFold φ p ε t (List.range (t + 1)) av).2.length = t + 1 := by
                  rw [persistShortFold_length, List.length_range]
                simp [persistShort, av, hlen, show ¬ k < t + 1 by omega]
              calc ∑ k ∈ Finset.Ico K₀ m, persistShort P φ p ε t k
                  ≤ ∑ k ∈ Finset.range (max (t + 1) m), persistShort P φ p ε t k :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (fun k hk => Finset.mem_range.mpr
                        (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (le_max_right _ _)))
                      fun k _ _ => hsh_nn t k
                _ = dayShort t := by
                    dsimp [dayShort]
                    rw [(Finset.sum_range_add_sum_Ico _ (le_max_left (t + 1) m)).symm]
                    have htail0 : ∑ k ∈ Finset.Ico (t + 1) (max (t + 1) m),
                        persistShort P φ p ε t k = 0 :=
                      Finset.sum_eq_zero fun k hk => hzero k (Finset.mem_Ico.mp hk).1
                    rw [htail0, add_zero]
      have hlt4 := hK₀ m hm_K₀
      linarith
    -- On spike day `m`, `n₀ ≤ m` satisfies `p n₀ + ε ≤ P m (φ n₀)`, so `dayShort m = avail0 > 1/2`!
    let avail0 := ExpressibleFeature.max (.const 0)
      (ExpressibleFeature.sub (.const 1) (sumFeat (persistRemFeat φ p ε m)))
    have hav_nn : 0 ≤ avail0.eval P := by
      simp only [avail0, ExpressibleFeature.eval]; exact le_max_left 0 _
    have hfold := persistShortFold_eval_props P φ p hε m (List.range (m + 1)) avail0 hav_nn
    have hfin0 : (persistShortFold φ p ε m (List.range (m + 1)) avail0).1.eval P = 0 :=
      hfold.2.2.2.1 ⟨n₀, List.mem_range.mpr (by omega), hviol⟩
    have hds_eq : dayShort m = avail0.eval P := by
      dsimp [dayShort]
      rw [← persistShort_sum_eq]
      linarith [hfold.2.2.1]
    have hav_gt : 1 / 2 < avail0.eval P := by
      simp only [avail0, ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
        persistRem_sum_eq_sumFeat]
      have : 1 - ∑ k ∈ Finset.range m, persistRem P φ p ε m k ≤
          max 0 (1 - ∑ k ∈ Finset.range m, persistRem P φ p ε m k) := le_max_right _ _
      linarith
    have htail_ge : dayShort m ≤ ∑ t ∈ Finset.Ico K₀ (m + 1), dayShort t :=
      Finset.single_le_sum (fun t _ => hds_nn t) (Finset.mem_Ico.mpr ⟨hm_K₀, Nat.lt_succ_self m⟩)
    linarith [hK₀ (m + 1) (by omega)]
  -- Step 3: Unbounded above in any limit world `w₀ ∈ W.limit`!
  rcases hW with ⟨w₀, hw₀⟩
  have hhi : UnboundedAbove W.limit eval P T := by
    refine ⟨w₀, hw₀, fun M => ?_⟩
    obtain ⟨K, hK⟩ := hshort_unb ((max M 0 + 2) / (ε / 6) + 1)
    refine ⟨K, ?_⟩
    have hge := hprof_ge K w₀ (W.limit_subset K hw₀)
    rw [persist_cov_conservation] at hge
    have hrem1 := (persistRem_bounds P φ p hε (K + 1)).2
    have hds_ge : ∑ m ∈ Finset.range K, dayShort m ≤
        ∑ m ∈ Finset.range (K + 1), dayShort m := by
      rw [Finset.sum_range_succ]; linarith [hds_nn K]
    have hnet : (max M 0 + 2) / (ε / 6) <
        (∑ m ∈ Finset.range (K + 1), dayShort m) -
        ∑ k ∈ Finset.range (K + 1), persistRem P φ p ε (K + 1) k := by linarith
    have hmul : max M 0 + 2 < (ε / 6) *
        ((∑ m ∈ Finset.range (K + 1), dayShort m) -
         ∑ k ∈ Finset.range (K + 1), persistRem P φ p ε (K + 1) k) := by
      have h1 := (div_lt_iff₀ (by linarith : (0 : R) < ε / 6)).mp hnet
      linarith
    linarith [le_max_left M 0]
  exact hLI T ⟨S, hmem, rfl⟩ (exploitsStream_of_limit_unbounded hlo hhi)

end ContinuousPersistence

/-! ## §5 `lossBudgeted` Safety Bridge & Unconditional Full-§4 `LIA` Existence over `ℚ` -/

section FullSection4Unconditional

variable {Φ World : Type*}

/-- Any `ExprStrategy S` wrapped by `lossBudgeted B S` (`B > 0`) automatically guarantees strict
`-B` downside safety in EVERY `[0, 1]` world, AND stays unexploitable under any Logical Inductor
whose `EfficiencyClass` contains `lossBudgeted B S`! -/
theorem lossBudgeted_safe_and_unexploitable
    {W : WorldStream World} {eval : World → Φ → ℚ}
    {E : EfficiencyClass Φ ℚ} {P : Market Φ ℚ}
    (hP01 : ∀ n φ, 0 ≤ P n φ ∧ P n φ ≤ 1)
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (hLI : IsLogicalInductorStream W eval (E.toTraderClass P) P)
    (B : ℚ) (hB : 0 < B) (S : ExprStrategy Φ ℚ)
    (hmem : lossBudgeted B S ∈ E.strategies) :
    (∀ N, ∀ w ∈ W.atDay N,
      -B < worldProfit P eval ((lossBudgeted B S).toTrader P) w N) ∧
    ¬ ExploitsStream W eval P ((lossBudgeted B S).toTrader P) :=
  ⟨fun N w hw => lossBudgeted_profit_gt_neg B hB S P hP01 eval w
      (h01 w (W.anti (Nat.zero_le N) hw)) N,
   hLI _ ⟨lossBudgeted B S, hmem, rfl⟩⟩

/-- Countable pool of claim sequences, self-trust deferral triples, and Kelly feedback schedules
to include unconditionally inside `fullSection4EfficiencyClass` (analogous to Garrabrant et al.'s
countable class `𝔼𝒞` of efficiently computable sequences!). -/
structure CountableSection4Pool (Φ : Type*) where
  /-- Countable pool of claim sequences `(φ : ℕ → Φ)` for Preemptive Learning. -/
  preemptSeqs : ℕ → ℕ → Φ
  /-- Countable pool of `(φ : ℕ → Φ, p : ℕ → ℚ)` pairs for Persistence of Knowledge. -/
  persistSeqs : ℕ → (ℕ → Φ) × (ℕ → ℚ)
  /-- Countable pool of `(X, futExp, f, reveal)` tuples with `∀ n, n < f n` for Self-Trust. -/
  selfTrustSeqs : ℕ → Σ' (_ : ℕ → Φ) (_ : ℕ → Φ) (f : ℕ → ℕ) (_ : ℕ → ℕ),
    ∀ n, n < f n
  /-- Countable pool of `(φ, f, hf)` strictly-increasing schedules for Kelly/Calibration. -/
  kellySeqs : ℕ → Σ' (_ : ℕ → Φ) (f : ℕ → ℕ), StrictMono f

/-- Index type enumerating `CoreWitnessIdx` PLUS all continuous §4 witnesses over `pool`! -/
inductive Section4WitnessIdx (Φ : Type*)
  | core (c : CoreWitnessIdx Φ)
  | preempt (idx : ℕ) (a b : ℚ)
  | persistUp (idx : ℕ) (ε : ℚ)
  | selfTrustUp (idx : ℕ) (ε : ℚ)
  | selfTrustLo (idx : ℕ) (ε : ℚ)
  | kellyCalibLo (idx : ℕ) (a b r δ : ℚ)
  | kellyCalibHi (idx : ℕ) (a b r δ : ℚ)
  | kellyPseudo (idx : ℕ) (p η : ℚ)

/-- Decode `Section4WitnessIdx Φ` into an explicit `ExprStrategy Φ ℚ`. -/
def Section4WitnessIdx.toStrategy (pool : CountableSection4Pool Φ) :
    Section4WitnessIdx Φ → ExprStrategy Φ ℚ
  | .core c => c.toStrategy
  | .preempt idx a b => ctsPreemptStrategy (pool.preemptSeqs idx) a b
  | .persistUp idx ε =>
    let pair := pool.persistSeqs idx
    ctsPersistUpperStrategy pair.1 pair.2 ε
  | .selfTrustUp idx ε =>
    let ⟨X, futExp, f, reveal, _⟩ := pool.selfTrustSeqs idx
    ctsSelfTrustStrategy X futExp f reveal ε
  | .selfTrustLo idx ε =>
    let ⟨X, futExp, f, reveal, _⟩ := pool.selfTrustSeqs idx
    ctsSelfTrustNegStrategy X futExp f reveal ε
  | .kellyCalibLo idx a b r δ =>
    let ⟨φ, f, hf⟩ := pool.kellySeqs idx
    ctsKellyStrategy φ f hf (fun j => ctsIndBandFeat a b r (.price (f j) (φ (f j))))
      (fun _ => ctsIndBandFeat_rank_le a b r _ le_rfl) (min (δ / 4) (1 / 4))
  | .kellyCalibHi idx a b r δ =>
    let ⟨φ, f, hf⟩ := pool.kellySeqs idx
    ctsKellyNegStrategy φ f hf (fun j => ctsIndBandFeat a b r (.price (f j) (φ (f j))))
      (fun _ => ctsIndBandFeat_rank_le a b r _ le_rfl) (min (δ / 4) (1 / 4))
  | .kellyPseudo idx p η =>
    let ⟨φ, f, hf⟩ := pool.kellySeqs idx
    ctsKellyStrategy φ f hf
      (fun j => ExpressibleFeature.ctsIndLtFeature (η / 2) (.price (f j) (φ (f j)))
        (.const (p - η / 2)))
      (fun _ => by
        simp only [ExpressibleFeature.ctsIndLtFeature, ExpressibleFeature.rank_ctsIndGtFeature,
          ExpressibleFeature.rank, max_le_iff]; omega)
      (min (η / 16) (1 / 4))

instance [Countable Φ] : Countable (Section4WitnessIdx Φ) := by
  let enc : Section4WitnessIdx Φ →
      CoreWitnessIdx Φ ⊕ (ℕ × ℚ × ℚ) ⊕ (ℕ × ℚ) ⊕ (ℕ × ℚ) ⊕ (ℕ × ℚ) ⊕
        (ℕ × ℚ × ℚ × ℚ × ℚ) ⊕ (ℕ × ℚ × ℚ × ℚ × ℚ) ⊕ (ℕ × ℚ × ℚ)
    | .core c => Sum.inl c
    | .preempt i a b => Sum.inr (Sum.inl (i, a, b))
    | .persistUp i ε => Sum.inr (Sum.inr (Sum.inl (i, ε)))
    | .selfTrustUp i ε => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, ε))))
    | .selfTrustLo i ε => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, ε)))))
    | .kellyCalibLo i a b r δ =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, a, b, r, δ))))))
    | .kellyCalibHi i a b r δ =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, a, b, r, δ)))))))
    | .kellyPseudo i p η =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, p, η)))))))
  refine Function.Injective.countable (f := enc) ?_
  intro x y h
  cases x <;> cases y <;> dsimp [enc] at h <;> first | (cases h; rfl) | cases h

/-- **Universal Full-§4 `EfficiencyClass` (`fullSection4EfficiencyClass`)**:
Subsumes `completeEfficiencyClass` AND all continuous §4 witnesses over `pool`! -/
def fullSection4EfficiencyClass [Countable Φ] (pool : CountableSection4Pool Φ) :
    EfficiencyClass Φ ℚ where
  strategies := Set.range (Section4WitnessIdx.toStrategy pool)
  countable_cover := by
    have hne : Nonempty (Section4WitnessIdx Φ) := ⟨.core (.linearShort [] 0 1 0)⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat (Section4WitnessIdx Φ)
    refine ⟨fun k => (f k).toStrategy pool, ?_⟩
    rintro S ⟨idx, rfl⟩
    obtain ⟨k, rfl⟩ := hf idx
    exact ⟨k, rfl⟩

/-- **Bundled Full-§4 Unconditional `LIA` Record (`SatisfiesFullSection4LIA`)**:
Extends `SatisfiesCompleteLIA` (all 10 core properties) with Preemptive Learning, Persistence of
Knowledge, Self-Trust / No Expected Net Update, Band Calibration, and Pseudorandom Frequency
Learning across the entire countable sequence pool `pool`! -/
structure SatisfiesFullSection4LIA (W : WorldStream World) (eval : World → Φ → ℚ)
    (pool : CountableSection4Pool Φ) (P : Market Φ ℚ) : Prop where
  /-- All 10 core properties of `SatisfiesCompleteLIA`. -/
  core : SatisfiesCompleteLIA W eval P
  /-- (11) Preemptive Learning for every sequence in `pool.preemptSeqs`. -/
  preemptive_lower : ∀ (idx : ℕ) (a b : ℚ), a < b →
    (∀ k, ∃ m > k, b ≤ P m (pool.preemptSeqs idx k)) →
    ∃ N : ℕ, ∀ n ≥ N, a < P n (pool.preemptSeqs idx n)
  /-- (12) Persistence of Knowledge (upper) for every pair in `pool.persistSeqs`. -/
  persistence_upper : ∀ (idx : ℕ) (ε : ℚ), 0 < ε →
    (∀ k, 0 ≤ (pool.persistSeqs idx).2 k) →
    (∀ k N, ∃ m ≥ N, P m ((pool.persistSeqs idx).1 k) ≤ (pool.persistSeqs idx).2 k + ε / 2) →
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, P m ((pool.persistSeqs idx).1 n) < (pool.persistSeqs idx).2 n + ε
  /-- (13) Two-Sided Self-Trust / No Expected Net Update for every tuple in `pool.selfTrustSeqs`. -/
  selfTrust : ∀ (idx : ℕ) (ε : ℚ), 0 < ε →
    let ⟨X, futExp, f, reveal, _⟩ := pool.selfTrustSeqs idx
    (∀ k, ∀ w ∈ W.atDay (reveal k), eval w (futExp k) = P (f k) (X k)) →
    ∃ N : ℕ, ∀ n ≥ N, |P n (X n) - P n (futExp n)| < ε
  /-- (14) Continuous `[a, b]`-Band Calibration for every schedule in `pool.kellySeqs`. -/
  calibration : ∀ (idx : ℕ) (truth : ℕ → ℚ) (a b r δ : ℚ), 0 < δ →
    let ⟨φ, f, _⟩ := pool.kellySeqs idx
    (∀ n, 0 ≤ truth n ∧ truth n ≤ 1) →
    (∃ J : ℕ, ∀ j ≥ J, |P (f (j + 1)) (φ (f j)) - truth (f j)| ≤ min (δ / 4) (1 / 4)) →
    (∀ M : ℚ, ∃ K : ℕ, M < ∑ j ∈ Finset.range K,
      (ctsIndBandFeat a b r (.price (f j) (φ (f j)))).eval P) →
    ∃ K : ℕ, ∀ k ≥ K,
      |∑ j ∈ Finset.range k,
        (ctsIndBandFeat a b r (.price (f j) (φ (f j)))).eval P *
          (P (f j) (φ (f j)) - truth (f j))| <
        δ * ∑ j ∈ Finset.range k,
          (ctsIndBandFeat a b r (.price (f j) (φ (f j)))).eval P
  /-- (15) Learning Pseudorandom Frequencies for every schedule in `pool.kellySeqs`. -/
  pseudorandom_lower : ∀ (idx : ℕ) (truth : ℕ → ℚ) (p η : ℚ), 0 < η →
    let ⟨φ, f, _⟩ := pool.kellySeqs idx
    (∀ n, 0 ≤ truth n ∧ truth n ≤ 1) →
    (∃ J : ℕ, ∀ j ≥ J, truth (f j) - min (η / 16) (1 / 4) ≤ P (f (j + 1)) (φ (f j))) →
    ((∀ M : ℚ, ∃ K : ℕ, M < ∑ j ∈ Finset.range K,
        ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2)) →
      ∀ K : ℕ, ∃ k ≥ K,
        (p - η / 4) * (∑ j ∈ Finset.range k,
            ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2)) ≤
          ∑ j ∈ Finset.range k,
            ctsIndLt (η / 2) (P (f j) (φ (f j))) (p - η / 2) * truth (f j)) →
    ∃ K : ℕ, ∀ j ≥ K, p - η < P (f j) (φ (f j))

/-- **FLAGSHIP UNCONDITIONAL FULL-§4 `LIA` EXISTENCE OVER `ℚ`**:
For ANY countable claim type `Φ`, ANY countable sequence pool `pool`, and ANY `[0, 1]`-valued
`WorldStream` with nonempty limit and `FiniteProjectionStream W eval`, there exists a SINGLE
rational market `P : Market Φ ℚ` satisfying ALL 15 properties of `SatisfiesFullSection4LIA` —
ZERO trader-membership hypotheses, ZERO `ℝ`! -/
theorem unconditional_full_section4_lia_exists [Countable Φ]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → ℚ}
    (fp : FiniteProjectionStream W eval)
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (pool : CountableSection4Pool Φ) :
    ∃ P : Market Φ ℚ,
      IsLogicalInductorStream W eval ((fullSection4EfficiencyClass pool).toTraderClass P) P ∧
      SatisfiesFullSection4LIA W eval pool P := by
  obtain ⟨P, hP01, hLI⟩ := lia_exists_over_rat fp h01 (fullSection4EfficiencyClass pool)
  have hLI_core :
      IsLogicalInductorStream W eval ((completeEfficiencyClass (Φ := Φ)).toTraderClass P) P := by
    rintro T ⟨S, ⟨c, rfl⟩, rfl⟩
    exact hLI _ ⟨c.toStrategy, ⟨.core c, rfl⟩, rfl⟩
  have hbounds : ∀ N, ∀ w ∈ W.atDay N, ∀ χ, 0 ≤ eval w χ ∧ eval w χ ≤ 1 :=
    fun N w hw χ => h01 w (W.anti (Nat.zero_le N) hw) χ
  refine ⟨P, hLI, ⟨satisfiesCompleteLIA_of_isLI hW h01 hP01 hLI_core, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro idx a b hab hrise
    exact expr_preemptive_learning_lower hW hLI (pool.preemptSeqs idx) hab hP01 hbounds hrise
      ⟨.preempt idx a b, rfl⟩
  · intro idx ε hε hp0 hlim
    exact expr_persistence_of_knowledge_upper hW hLI (pool.persistSeqs idx).1
      (pool.persistSeqs idx).2 hε hp0 (fun N w hw k => (hbounds N w hw _).2) hlim
      ⟨.persistUp idx ε, rfl⟩
  · intro idx ε hε
    rcases hst : pool.selfTrustSeqs idx with ⟨X, futExp, f, reveal, hf⟩
    intro hsettle
    exact expr_no_expected_net_update hW hLI X futExp f reveal hf
      (fun k w hw => hbounds k w hw (X k)) (fun k w hw => hbounds k w hw (futExp k))
      hP01 hsettle hε
      ⟨.selfTrustUp idx ε, by
        change ctsSelfTrustStrategy (pool.selfTrustSeqs idx).1 (pool.selfTrustSeqs idx).2.1
          (pool.selfTrustSeqs idx).2.2.1 (pool.selfTrustSeqs idx).2.2.2.1 ε = _
        rw [hst]⟩
      ⟨.selfTrustLo idx ε, by
        change ctsSelfTrustNegStrategy (pool.selfTrustSeqs idx).1 (pool.selfTrustSeqs idx).2.1
          (pool.selfTrustSeqs idx).2.2.1 (pool.selfTrustSeqs idx).2.2.2.1 ε = _
        rw [hst]⟩
  · intro idx truth a b r δ hδ
    rcases hk : pool.kellySeqs idx with ⟨φ, f, hf⟩
    intro htruth hfb hdiv
    exact expr_calibration_from_feedback hW hLI φ f hf truth a b r hP01 hbounds htruth hδ hfb hdiv
      ⟨.kellyCalibLo idx a b r δ, by simp [Section4WitnessIdx.toStrategy, hk]⟩
      ⟨.kellyCalibHi idx a b r δ, by simp [Section4WitnessIdx.toStrategy, hk]⟩
  · intro idx truth p η hη
    rcases hk : pool.kellySeqs idx with ⟨φ, f, hf⟩
    intro htruth hfb hfreq
    exact expr_learning_pseudorandom_frequencies_lower hW hLI φ f hf truth p η hη
      hP01 hbounds htruth hfb hfreq
      ⟨.kellyPseudo idx p η, by simp [Section4WitnessIdx.toStrategy, hk]⟩

/-- Automatic Boolean-world corollary of `unconditional_full_section4_lia_exists`. -/
theorem unconditional_full_section4_lia_exists_boolean [Countable Φ]
    {W : WorldStream World} (hW : W.limit.Nonempty) {eval : World → Φ → ℚ}
    (hbool : ∀ w ∈ W.atDay 0, ∀ φ, eval w φ = 0 ∨ eval w φ = 1)
    (pool : CountableSection4Pool Φ) :
    ∃ P : Market Φ ℚ,
      IsLogicalInductorStream W eval ((fullSection4EfficiencyClass pool).toTraderClass P) P ∧
      SatisfiesFullSection4LIA W eval pool P :=
  unconditional_full_section4_lia_exists hW (FiniteProjectionStream.ofBoolean hbool)
    (fun w hw φ => by rcases hbool w hw φ with h0 | h1 <;> constructor <;> linarith) pool

end FullSection4Unconditional

end Rati.LogicalInduction.UnconditionalSuite
