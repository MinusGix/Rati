/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDensity
import Rati.LogicalInduction.UniversalCardinality
import Rati.LogicalInduction.UniversalChanges

/-!
# Dyadic atoms determine forecasts beyond their finite span

In every sublanguage containing the singleton bits, truncating each claim
gives a uniform approximation by portfolios of atoms. Exact representation
even up to cash is equivalent to finite support of every selected bitstream.

Adding just the all-true claim gives a countable example with distinct safe
forecasts determined by the atoms. Adding all bitstreams preserves density,
but over the rationals only the reduced language has a safe market.
-/

namespace Rati.LogicalInduction.Universal.Dyadic

open Finset

variable {Φ R : Type*} [Field R] {f : Φ → Claim} {a : ℕ → Φ}

/-- Select a language of binary subseries, allowing repeated names. -/
def selected (R : Type*) [Field R] (f : Φ → Claim) (F : World) (x : Φ) : R :=
  eval R F (f x)

/-- The dictionary holds one share of each named singleton bit. -/
noncomputable def atomBooks (R : Type*) [Field R] (a : ℕ → Φ) (j : ℕ) : Portfolio Φ R :=
  Finsupp.single (a j) 1

theorem atomBooks_payoff (atoms : ∀ j, f (a j) = atom j) :
    Dictionary.payoff (selected R f) (atomBooks R a) = (fun F i => eval R F (atom i)) := by
  funext F i
  simp [Dictionary.payoff, selected, atomBooks, atoms]

/-- The finite portfolio holding precisely the atoms in `t`. -/
noncomputable def atomSum (R : Type*) [Field R] (t : Finset ℕ) : Portfolio ℕ R :=
  ∑ i ∈ t, Finsupp.single i 1

theorem value_atomSum (F : World) (t : Finset ℕ) :
    value (fun i => eval R F (atom i)) (atomSum R t) = ∑ i ∈ t, eval R F (atom i) := by
  simp [atomSum, value_finset_sum]

/-- Truncate each selected binary subseries, then combine with the
original portfolio weights. -/
noncomputable def truncate (f : Φ → Claim) (q : Portfolio Φ R) (n : ℕ) : Portfolio ℕ R :=
  Finsupp.linearCombination R (fun x => atomSum R ((range n).filter (fun i => f x i))) q

theorem value_truncate (atoms : ∀ j, f (a j) = atom j) (q : Portfolio Φ R) (n : ℕ)
    (F : World) :
    value (selected R f F) (Finsupp.linearCombination R (atomBooks R a) (truncate f q n)) =
      value (fun x => partialPrice (eval R F) (f x) n) q := by
  rw [Dictionary.value_combination]
  change value (Dictionary.payoff (selected R f) (atomBooks R a) F) _ = _
  rw [atomBooks_payoff atoms, truncate, Dictionary.value_combination]
  simp only [value_atomSum, sum_filter, partialPrice]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The same truncation length works in every world. If this failed,
selecting a bad world at each precision would contradict convergence on
a fixed portfolio along the resulting sequence of worlds. -/
theorem uniform_truncation [Archimedean R] (f : Φ → Claim) (q : Portfolio Φ R)
    {ε : R} (pos : 0 < ε) :
    ∃ m, ∀ n ≥ m, ∀ F, |value (selected R f F) q -
      value (fun x => partialPrice (eval R F) (f x) n) q| ≤ ε := by
  by_contra! bad
  choose n later F fail using bad
  let P : Market Φ R := fun i => selected R f (F i)
  let Q : Market Φ R := fun i x => partialPrice (eval R (F i)) (f x) (n i)
  have near (x : Φ) (δ : R) (hd : 0 < δ) : ∃ m, ∀ i ≥ m, |P i x - Q i x| ≤ δ := by
    obtain ⟨m, small⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1 / 2 : R) < 1)
    refine ⟨m, fun i hi => ?_⟩
    obtain ⟨lo, up⟩ := eval_remainder (R := R) (f x) (n i) (F i)
    unfold P Q selected
    rw [← value_remainder, abs_of_nonneg lo]
    exact up.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (hi.trans (later i))).trans small.le)
  obtain ⟨m, ok⟩ := portfolio_of_claims near q ε pos
  exact (fail m).not_ge (ok m le_rfl)

/-- Approximation is available from the requested date itself. -/
theorem dense_atoms [Archimedean R] (atoms : ∀ j, f (a j) = atom j) :
    Dictionary.Dense worlds (selected R f) (atomBooks R a) := by
  intro m q _ _ _ ε pos
  obtain ⟨n, ok⟩ := uniform_truncation f q (half_pos pos)
  refine ⟨m, le_rfl, truncate f q n, fun F _ G _ => ?_⟩
  simp only [sub_eq_add_neg, value_add, value_neg, value_truncate atoms]
  linarith only [(abs_le.mp (ok n le_rfl F)).2, (abs_le.mp (ok n le_rfl G)).1]

private theorem singleton_width (f : Φ → Claim) (x : Φ) :
    Spread (worlds.atDay 0) (selected R f) (Finsupp.single x 1) 1 := by
  intro F _ G _
  simp only [value_single, one_mul, selected]
  exact (sub_le_self _ (unit G (f x)).1).trans (unit F (f x)).2

/-- The empty world fixes the cash term. A singleton world outside the
representing portfolio's support then forces that bit to be absent. -/
theorem atoms_span_iff (atoms : ∀ j, f (a j) = atom j) :
    Dictionary.EventuallySpans worlds (selected R f) (atomBooks R a) ↔
      ∀ x, Set.Finite {i | f x i = true} := by
  constructor
  · intro span x
    obtain ⟨n, _, u, b, rep⟩ := span 0 _ 1 zero_le_one (singleton_width f x)
    refine u.support.finite_toSet.subset ?_
    intro i hi
    change f x i = true at hi
    change i ∈ u.support
    by_contra miss
    have eq : value (Dictionary.payoff (selected R f) (atomBooks R a) {i}) u =
        value (Dictionary.payoff (selected R f) (atomBooks R a) ∅) u := by
      rw [atomBooks_payoff atoms]
      apply value_congr
      intro j hj
      have ne : j ≠ i := fun h => miss (h ▸ hj)
      simp [eval_atom, ne]
    have h := rep {i} trivial
    rw [eq, ← rep ∅ trivial] at h
    exact (radius_pos (R := R) (i + 1)).ne' (by simpa [selected, eval, hi] using h)
  · intro finite m q d nn width
    have span : Spans (worlds.atDay m) (selected R f) (atomBooks R a) := by
      apply Spans.of_claims
      intro x
      refine ⟨atomSum R (finite x).toFinset, 0, fun F _ => ?_⟩
      rw [zero_add, atomBooks_payoff atoms, value_atomSum, selected, eval]
      simp only [eval_atom, ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp [and_comm]
    exact ⟨m, le_rfl, span _ _ nn width⟩

theorem not_spans_of_total (atoms : ∀ j, f (a j) = atom j)
    {x : Φ} (total : ∀ i, f x i = true) :
    ¬ Dictionary.EventuallySpans worlds (selected R f) (atomBooks R a) := by
  intro span
  have fin := (atoms_span_iff atoms).mp span x
  exact Set.infinite_univ (α := ℕ) (by simpa [total] using fin)

theorem atoms_not_resolves (atoms : ∀ j, f (a j) = atom j) :
    ¬ Resolves worlds (selected R f) := by
  intro resolves
  obtain ⟨n, _, small⟩ := resolves 0 _ (singleton_width f (a 0)) (1 / 4) (by norm_num)
  have h := small {0} trivial ∅ trivial
  norm_num [selected, atoms, eval_atom, radius] at h

theorem atomBooks_safe [Archimedean R] (atoms : ∀ j, f (a j) = atom j) :
    ∃ p, IsLogicalInductorStream worlds
      (Dictionary.payoff (selected R f) (atomBooks R a)) Set.univ (fun _ => p) := by
  rw [atomBooks_payoff atoms]
  exact countable_safe atom

/-- A single extra claim holds the entire infinite series. -/
def withTotal : Option ℕ → Claim
  | none => fun _ => true
  | some j => atom j

/-- Even if atoms never resolve and safe forecasts can disagree, observing
the atom forecasts suffices to compare any two safe markets. -/
theorem countable_density (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] :
    (∃ p, IsLogicalInductorStream worlds (selected R withTotal) Set.univ (fun _ => p)) ∧
    ¬ Resolves worlds (selected R withTotal) ∧
    ¬ Consensus worlds (selected R withTotal) ∧
    Dictionary.Dense worlds (selected R withTotal) (atomBooks R some) ∧
    ¬ Dictionary.EventuallySpans worlds (selected R withTotal) (atomBooks R some) ∧
    Dictionary.Determines worlds (selected R withTotal) (atomBooks R some) := by
  have atoms : ∀ j, withTotal (some j) = atom j := fun _ => rfl
  have live : ∀ n, (worlds.atDay n).Nonempty := fun _ => ⟨∅, trivial⟩
  have unresolved := atoms_not_resolves (R := R) atoms
  have dense := dense_atoms (R := R) atoms
  obtain ⟨p, safe⟩ := countable_safe (R := R) withTotal
  refine ⟨⟨p, safe⟩, unresolved, ?_, dense, ?_, dense.determines live⟩
  · exact mt (consensus_iff_resolves (.inl inferInstance) live safe).mp unresolved
  · exact not_spans_of_total atoms (x := none) (fun _ => rfl)

/-- The same countable dictionary is dense in the entire language. Its
own safe market exists over every Archimedean field, whereas existence
for the full language characterizes order completeness. -/
theorem full_density (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] :
    Dictionary.Dense worlds (eval R) (atomBooks R atom) ∧
    ¬ Dictionary.EventuallySpans worlds (eval R) (atomBooks R atom) ∧
    (∃ p, IsLogicalInductorStream worlds
      (Dictionary.payoff (eval R) (atomBooks R atom)) Set.univ (fun _ => p)) ∧
    ((∃ P, IsLogicalInductorStream worlds (eval R) Set.univ P) ↔ HasSuprema R) := by
  have atoms : ∀ j, id (atom j) = atom j := fun _ => rfl
  exact ⟨dense_atoms atoms, not_spans_of_total atoms (x := fun _ => true) (fun _ => rfl),
    atomBooks_safe atoms, exists_iff_complete⟩

/-- Density and safe prices on the books do not imply realizability. -/
theorem rational_density_gap :
    ¬ Countable Claim ∧
    Dictionary.Dense worlds (eval ℚ) (atomBooks ℚ atom) ∧
    ¬ Dictionary.EventuallySpans worlds (eval ℚ) (atomBooks ℚ atom) ∧
    (∃ p, IsLogicalInductorStream worlds
      (Dictionary.payoff (eval ℚ) (atomBooks ℚ atom)) Set.univ (fun _ => p)) ∧
    ¬ ∃ P, IsLogicalInductorStream worlds (eval ℚ) Set.univ P := by
  obtain ⟨dense, miss, safe, _⟩ := full_density ℚ
  exact ⟨not_countable_claims, dense, miss, safe, no_market⟩

end Rati.LogicalInduction.Universal.Dyadic
