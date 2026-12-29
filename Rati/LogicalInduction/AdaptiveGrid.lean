/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptivePolicy

/-!
# Compiling adaptive transcripts on finite price grids

Fix a finite set of possible answers for each price lookup. Compile each
read by listing its possible continuations and multiplying their orders by
Lagrange basis polynomials in the earlier quote. Exactly one branch remains
on the specified grid. Today's prices can still vary arbitrarily when the
resulting portfolio is evaluated.

The proof concerns a given price history. It supplies neither a market
maker constrained to the grid nor a bound on the size of the compiled code.
-/

namespace Rati.LogicalInduction.AdaptiveGrid

open Adaptive Complete

variable {Φ World : Type*}

/-- Different claims and dates may have different sets of possible answers. -/
abbrev Grid (Φ : Type*) := ℕ → Φ → Finset ℚ

def Fits (grid : Grid Φ) (P : Market Φ ℚ) : Prop :=
  ∀ d φ, P d φ ∈ grid d φ

/-- One factor (x-u)/(q-u), omitted for u=q. Only the rational coefficient
depends on the denominator. No reciprocal of a market quote is taken. -/
def factor (d : ℕ) (φ : Φ) (q u : ℚ) : ExpressibleFeature Φ ℚ :=
  if q = u then .const 1 else
    .mul (.const (1 / (q - u))) (.add (.price d φ) (.const (-u)))

def basis (d : ℕ) (φ : Φ) (q : ℚ) : List ℚ → ExpressibleFeature Φ ℚ
  | [] => .const 1
  | u :: us => .mul (factor d φ q u) (basis d φ q us)

theorem basis_rank (d : ℕ) (φ : Φ) (q : ℚ) (l : List ℚ) :
    (basis d φ q l).rank ≤ d := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons u us ih =>
    simp only [basis, ExpressibleFeature.rank, max_le_iff]
    refine ⟨?_, ih⟩
    unfold factor
    split <;> simp [ExpressibleFeature.rank]

theorem basis_hit (P : Market Φ ℚ) (d : ℕ) (φ : Φ) (q : ℚ) (l : List ℚ)
    (h : P d φ = q) : (basis d φ q l).eval P = 1 := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    simp only [basis, ExpressibleFeature.eval, ih, mul_one]
    unfold factor
    split
    · rfl
    · rename_i ne
      simp [ExpressibleFeature.eval, h, ← sub_eq_add_neg, sub_ne_zero.mpr ne]

theorem basis_miss (P : Market Φ ℚ) (d : ℕ) (φ : Φ) (q : ℚ) (l : List ℚ)
    (hp : P d φ ∈ l) (h : P d φ ≠ q) : (basis d φ q l).eval P = 0 := by
  induction l with
  | nil => simp at hp
  | cons u us ih =>
    rcases List.mem_cons.mp hp with rfl | hu
    · simp [basis, factor, Ne.symm h, ExpressibleFeature.eval]
    · simp only [basis, ExpressibleFeature.eval, ih hu, mul_zero]

/-- The full list fixes the polynomials. The final argument is the list of
branches remaining to concatenate. -/
private def combine (d : ℕ) (φ : Φ) (full : List ℚ)
    (branch : ℚ → DayStrategy Φ ℚ) : List ℚ → DayStrategy Φ ℚ
  | [] => DayStrategy.zero
  | q :: qs => DayStrategy.add
      (DayStrategy.scale (basis d φ q full) (branch q)) (combine d φ full branch qs)

private theorem combine_rank (d : ℕ) (φ : Φ) (full : List ℚ)
    (branch : ℚ → DayStrategy Φ ℚ) (qs : List ℚ) {n : ℕ}
    (hd : d ≤ n) (hb : ∀ q, (branch q).rank ≤ n) :
    (combine d φ full branch qs).rank ≤ n := by
  induction qs with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    rw [combine, DayStrategy.rank_add]
    exact max_le (DayStrategy.rank_scale_le _ _ ((basis_rank d φ q full).trans hd) (hb q)) ih

private theorem combine_eq (P : Market Φ ℚ) (d : ℕ) (φ : Φ) (full : List ℚ)
    (branch : ℚ → DayStrategy Φ ℚ) (qs : List ℚ)
    (hp : P d φ ∈ full) (hn : qs.Nodup) :
    (combine d φ full branch qs).toPortfolio P =
      if P d φ ∈ qs then (branch (P d φ)).toPortfolio P else 0 := by
  induction qs with
  | nil => simp [combine, DayStrategy.toPortfolio_zero]
  | cons q qs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hn
    rw [combine, DayStrategy.toPortfolio_add, DayStrategy.toPortfolio_scale, ih htail]
    by_cases h : P d φ = q
    · rw [basis_hit P d φ q full h]
      simp [h, hnot]
    · rw [basis_miss P d φ q full hp h]
      simp [h]

-- Choose a concrete order so the compiler can run on executable grids.
private def answers (s : Finset ℚ) : List ℚ :=
  if h : s.Nonempty then s.min' h :: answers (s.erase (s.min' h)) else []
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem (s.min'_mem h)

private theorem answers_spec (s : Finset ℚ) :
    (answers s).Nodup ∧ ∀ q, q ∈ answers s ↔ q ∈ s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [answers]
    split
    next h =>
      have hm := s.min'_mem h
      obtain ⟨nd, mem⟩ := ih _ (Finset.erase_ssubset hm)
      refine ⟨List.nodup_cons.mpr ⟨by simp [mem], nd⟩, fun q => ?_⟩
      by_cases hq : q = s.min' h <;> simp [hq, hm, mem]
    next h => simp [Finset.not_nonempty_iff_eq_empty.mp h]

variable (grid : Grid Φ) {n : ℕ}

/-- Expand exactly the finite set of continuations possible at each lookup. -/
def compileDay : Transcript Φ n → DayStrategy Φ ℚ
  | .emit orders _ => orders
  | .read d φ next =>
    let l := answers (grid d.val φ)
    combine d.val φ l (fun q => compileDay (next q)) l

theorem compileDay_rank (tree : Transcript Φ n) : (compileDay grid tree).rank ≤ n := by
  induction tree with
  | emit orders rank => exact rank
  | read d φ next ih =>
    exact combine_rank d.val φ _ _ _ d.isLt.le ih

private theorem combine_count (d : ℕ) (φ : Φ) (full : List ℚ)
    (branch : ℚ → DayStrategy Φ ℚ) (one : ∀ q, (branch q).orders.length = 1)
    (qs : List ℚ) : (combine d φ full branch qs).orders.length = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp [combine, DayStrategy.add, DayStrategy.scale, one, ih, Nat.add_comm]

/-- A single read with one order at each leaf compiles to one order per
possible answer, even if only one is active on a particular run. -/
theorem single_read_count (d : Fin n) (φ : Φ) (next : ℚ → Transcript Φ n)
    (one : ∀ q, (compileDay grid (next q)).orders.length = 1) :
    (compileDay grid (.read d φ next)).orders.length = (grid d.val φ).card := by
  obtain ⟨nd, mem⟩ := answers_spec (grid d.val φ)
  have eq : (answers (grid d.val φ)).toFinset = grid d.val φ := by
    ext q
    simp only [List.mem_toFinset, mem]
  rw [compileDay, combine_count _ _ _ _ one, ← List.toFinset_card_of_nodup nd, eq]

/-- Only earlier dates must lie on the grid. In particular the current
candidate can vary across the whole cube when computing today's portfolio. -/
theorem compileDay_eq (tree : Transcript Φ n) (P : Market Φ ℚ)
    (past : ∀ d < n, ∀ φ, P d φ ∈ grid d φ) :
    (compileDay grid tree).toPortfolio P =
      (Transcript.run (fun i => P i.val) tree).val.toPortfolio P := by
  induction tree with
  | emit orders rank => rfl
  | read d φ next ih =>
    obtain ⟨nd, mem⟩ := answers_spec (grid d.val φ)
    have hp := (mem _).mpr (past d.val d.isLt φ)
    simp only [compileDay, Transcript.run]
    rw [combine_eq _ _ _ _ _ _ hp nd, ite_eq_left hp]
    exact ih _

/-- Compiling the entire policy leaves a single expression strategy,
independent of the subsequent choice of market. -/
def compile (tree : (n : ℕ) → Transcript Φ n) : ExprStrategy Φ ℚ where
  day n := compileDay grid (tree n)
  causal n := compileDay_rank grid (tree n)

theorem toTrader_eq (tree : (n : ℕ) → Transcript Φ n) {P : Market Φ ℚ}
    (hp : Fits grid P) :
    (compile grid tree).toTrader P = (Policy.ofTranscript tree).toTrader P := by
  funext n
  exact compileDay_eq grid (tree n) P (fun d _ => hp d)

variable (enum : ℕ → (n : ℕ) → Transcript Φ n)
  {W : WorldStream World} {eval : World → Φ → ℚ} {P : Market Φ ℚ}

/-- On a grid-valued run the two enumerations have identical protection. -/
theorem li_iff (hp : Fits grid P) :
    IsLogicalInductorStream W eval (Set.range (fun k => (compile grid (enum k)).toTrader P)) P ↔
      IsLogicalInductorStream W eval
        (Set.range (fun k => (Policy.ofTranscript (enum k)).toTrader P)) P := by
  simp only [toTrader_eq grid _ hp]

/-- A static class can also include other traders alongside the compiled
policies. Its protection transfers whenever the realized quotes fit. -/
theorem li_of_coverage (hp : Fits grid P) {E : EfficiencyClass Φ ℚ}
    (cover : ∀ k, compile grid (enum k) ∈ E.strategies)
    (li : IsLogicalInductorStream W eval (E.toTraderClass P) P) :
    IsLogicalInductorStream W eval
      (Set.range (fun k => (Policy.ofTranscript (enum k)).toTrader P)) P := by
  apply (li_iff grid enum hp).mp
  rintro _ ⟨k, rfl⟩
  exact li _ ⟨_, cover k, rfl⟩

end Rati.LogicalInduction.AdaptiveGrid
