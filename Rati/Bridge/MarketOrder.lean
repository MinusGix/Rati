/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Structure
import Rati.Physics.DecisionCheck

/-!
# Which strict rankings does non-exploitation force?

Use a claim for each intervention's payoff. On a fixed finite set of
possible worlds, eventual strict preference in every unrestricted logical
inductor is equivalent to weak dominance with a strict witness.
-/

namespace Rati.Bridge.MarketOrder

open Rati.LogicalInduction

variable {E A R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Buy the better claim and sell the worse whenever the price order
is reversed or tied. This trader uses just today's two prices. -/
noncomputable def spread (a b : A) (P : Market A R) : Trader A R :=
  fun n => if P n a ≤ P n b then Finsupp.single a 1 + Finsupp.single b (-1) else 0

omit [IsStrictOrderedRing R] in
theorem causal (a b : A) : IsCausal (spread (R := R) a b) := by
  intro P Q n same
  simp only [spread, same n le_rfl]

/-- Even on a shrinking stream, a strict advantage in one surviving
world suffices when the spread is nonnegative throughout. -/
theorem eventual [Archimedean R] {W : WorldStream E} {u : E → A → R}
    {P : Market A R} {traders : Set (Trader A R)} (a b : A)
    (li : IsLogicalInductorStream W u traders P) (allowed : spread a b P ∈ traders)
    (weak : ∀ n, ∀ w ∈ W.atDay n, u w b ≤ u w a)
    (strict : ∃ w ∈ W.limit, u w b < u w a) :
    ∃ N, ∀ n ≥ N, P n b < P n a := by
  obtain ⟨w, survives, gap⟩ := strict
  by_contra! often
  apply li _ allowed
  apply exploitsStream_of_nonneg_and_inf_gain survives (sub_pos.mpr gap)
  · intro n v hv
    unfold dayProfit spread
    split
    · rw [portfolioProfit_add, portfolioProfit_single, portfolioProfit_single]
      linarith [weak n v hv]
    · simp
  · intro N
    obtain ⟨n, late, rev⟩ := often N
    refine ⟨n, late, ?_⟩
    simp only [dayProfit, spread, ite_eq_left rev, portfolioProfit_add, portfolioProfit_single]
    linarith

variable (S : Finset E) (u : E → A → R)

/-- Static positive mixtures give counterexamples on the very same world
stream, without eliminating any of its worlds. -/
def mixture (weight : E → R) : Market A R :=
  fun _ a => (∑ w ∈ S, weight w * u w a) / ∑ w ∈ S, weight w

theorem mixture_li (weight : E → R) (pos : ∀ w ∈ S, 0 < weight w) :
    IsLogicalInductorStream (WorldStream.const (S : Set E)) u Set.univ
      (mixture S u weight) :=
  probMeasure_isLogicalInductor S weight pos u

/-- Give one witness enough additional weight to preserve its strict ranking. -/
theorem can_prefer (a b : A) (strict : ∃ w ∈ S, u w b < u w a) :
    ∃ P, IsLogicalInductorStream (WorldStream.const (S : Set E)) u Set.univ P ∧
      ∀ n, P n b < P n a := by
  classical
  obtain ⟨w, hw, gap⟩ := strict
  let loss := (∑ v ∈ S, u v b) - ∑ v ∈ S, u v a
  let k := max 0 (loss / (u w a - u w b)) + 1
  have pos : 0 < k := by unfold k; linarith [le_max_left 0 (loss / (u w a - u w b))]
  have large : loss < k * (u w a - u w b) := by
    apply (div_lt_iff₀ (sub_pos.mpr gap)).mp
    unfold k
    linarith [le_max_right 0 (loss / (u w a - u w b))]
  let μ (v : E) := 1 + if v = w then k else 0
  have allPos (v) (_ : v ∈ S) : 0 < μ v := by unfold μ; split <;> linarith
  refine ⟨_, mixture_li S u μ allPos, fun n => ?_⟩
  apply (div_lt_div_iff_of_pos_right (Finset.sum_pos allPos ⟨w, hw⟩)).mpr
  have total (c : A) : (∑ v ∈ S, μ v * u v c) = (∑ v ∈ S, u v c) + k * u w c := by
    simp [μ, add_mul, ite_mul, Finset.sum_add_distrib, hw]
  rw [total, total]
  unfold loss at large
  linarith

theorem forced_iff [Archimedean R] (a b : A) :
    (∀ P, IsLogicalInductorStream (WorldStream.const (S : Set E)) u Set.univ P →
      ∃ N, ∀ n ≥ N, P n b < P n a) ↔
    (∀ w ∈ S, u w b ≤ u w a) ∧ ∃ w ∈ S, u w b < u w a := by
  constructor
  · intro force
    constructor
    · intro w hw
      by_contra! flip
      obtain ⟨P, li, h⟩ := can_prefer S u b a ⟨w, hw, flip⟩
      obtain ⟨N, late⟩ := force P li
      exact (h N).not_ge (late N le_rfl).le
    · by_contra! no
      obtain ⟨N, late⟩ := force _ (mixture_li S u (fun _ => 1) (by intros; exact one_pos))
      apply (late N le_rfl).not_ge
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (no w hw) zero_le_one)
        (Finset.sum_nonneg fun _ _ => zero_le_one)
  · rintro ⟨weak, strict⟩ P li
    exact eventual a b li (Set.mem_univ _) (fun _ => weak) (by simpa using strict)

open Rati.Physics

/-- A common best response can tie another installation everywhere on
the observed cell. Every other competitor is eventually priced lower in
every unrestricted market on that cell. The converse holds as well. -/
theorem mem_options_iff {Q E O A M : Type} [Fintype E] [Fintype A]
    [DecidableEq O] [DecidableEq M] [Archimedean R]
    (see : Experiment Q E O) (pay : Q → E → A → R)
    (store : E → M) (m : M) (q : Q) (o : O) (a : A) :
    let cell := Finset.univ.filter fun e => store e = m ∧ see.run q e = o
    a ∈ (DecisionTask.bestResponse see pay).options store m q o ↔
      ∀ b, (∀ w ∈ cell, pay q w b = pay q w a) ∨
        (∀ P, IsLogicalInductorStream (WorldStream.const (cell : Set E)) (pay q) Set.univ P →
          ∃ N, ∀ n ≥ N, P n b < P n a) := by
  intro cell
  rw [DecisionTask.mem_options]
  constructor
  · intro best b
    have weak (w) (hw : w ∈ cell) : pay q w b ≤ pay q w a := by
      obtain ⟨_, hm, ho⟩ := Finset.mem_filter.mp hw
      exact best w hm ho b
    by_cases tie : ∀ w ∈ cell, pay q w b = pay q w a
    · exact Or.inl tie
    push Not at tie
    obtain ⟨w, hw, diff⟩ := tie
    exact Or.inr ((forced_iff cell (pay q) a b).mpr
      ⟨weak, w, hw, lt_of_le_of_ne (weak w hw) diff⟩)
  · intro prices w hm ho b
    have hw : w ∈ cell := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ho⟩
    rcases prices b with tie | force
    · exact (tie w hw).le
    · exact ((forced_iff cell (pay q) a b).mp force).1 w hw

end Rati.Bridge.MarketOrder
