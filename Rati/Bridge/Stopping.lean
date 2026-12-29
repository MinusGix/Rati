/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.LemmaReuse

/-!
# What can a stopping rule save without losing a proof?

On a finite matched replay every goal has a short and a full attempt.
A policy sees only a record of that goal. It must make one decision per
record, even when different goals would benefit from different actions.

The optimum here is a hindsight bound on that replay. Training on one
sample cannot certify retention on new goals. The cost of observing the
record and deciding is charged separately, once across the whole batch.
-/

namespace Rati.Bridge.Stopping

open Rati.Bridge.LemmaReuse

structure Search where
  full : Attempt
  short : Attempt
  deriving Repr

/-- Positive means that stopping here would save work. The full tactic can
also be cheaper even when both tactics fail. -/
def Search.delta (t : Search) : ℚ := (t.full.work : ℚ) - t.short.work

def Search.rescue (t : Search) : Bool := t.full.accepted && !t.short.accepted

def Search.play (t : Search) (go : Bool) : Pair :=
  ⟨t.full, if go then t.full else t.short, 0⟩

variable {G M N : Type} (test : G → Search) (record : G → M)

def play (go : M → Bool) (g : G) := (test g).play (go (record g))

theorem retains_iff (go : M → Bool) :
    Retains (play test record go) ↔ ∀ g, (test g).rescue → go (record g) := by
  simp only [Retains, play, Search.play, Search.rescue, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro h g ⟨hg, hs⟩
    by_contra stop
    simpa [stop, hs] using h g hg
  · intro h g hg
    split
    · exact hg
    · by_contra hs
      exact ‹¬go (record g) = true› (h g ⟨hg, Bool.eq_false_iff.mpr hs⟩)

variable [Fintype G]

def saved (go : M → Bool) : ℚ :=
  ∑ g, if go (record g) then 0 else (test g).delta

theorem batch_saved (go : M → Bool) :
    (batch (play test record go)).net 0 0 0 = saved test record go := by
  simp only [Ledger.net, Ledger.gross, batch, zero_mul, zero_add, sub_zero, saved]
  apply Finset.sum_congr rfl
  intro g _
  cases e : go (record g) <;> simp [play, Search.play, Search.delta, e]

variable [DecidableEq M]

/-- A single rescued proof forces the entire record to continue. -/
def required (m : M) : Bool :=
  decide (∃ g, record g = m ∧ (test g).rescue = true)

def balance (m : M) : ℚ :=
  ∑ g with record g = m, (test g).delta

/-- Among unforced records, stop if their combined savings are positive. -/
def best (m : M) : Bool := required test record m || decide (balance test record m ≤ 0)

theorem best_retains : Retains (play test record (best test record)) := by
  rw [retains_iff]
  intro g hg
  have r : required test record (record g) = true :=
    decide_eq_true ⟨g, rfl, hg⟩
  simp [best, r]

theorem group_saved (go : M → Bool) :
    saved test record go =
      ∑ m ∈ Finset.univ.image record, if go m then 0 else balance test record m := by
  unfold saved
  rw [← Finset.sum_fiberwise_of_maps_to (g := record) (t := Finset.univ.image record)
    (fun _ h => Finset.mem_image_of_mem _ h)]
  apply Finset.sum_congr rfl
  intro m _
  cases e : go m
  · simp only [Bool.false_eq_true, ↓reduceIte, balance]
    apply Finset.sum_congr rfl
    intro g hg
    simp [(Finset.mem_filter.mp hg).2, e]
  · simp only [↓reduceIte]
    apply Finset.sum_eq_zero
    intro g hg
    simp [(Finset.mem_filter.mp hg).2, e]

theorem optimal {go : M → Bool} (keep : Retains (play test record go)) :
    saved test record go ≤ saved test record (best test record) := by
  rw [retains_iff] at keep
  rw [group_saved, group_saved]
  apply Finset.sum_le_sum
  intro m _
  by_cases need : required test record m
  · obtain ⟨g, hg, win⟩ := of_decide_eq_true need
    have yes : go m := hg ▸ keep g win
    simp [best, need, yes]
  · by_cases costly : balance test record m ≤ 0
    · cases go m <;> simp [best, need, costly]
    · cases go m <;> simp [best, need, costly, le_of_not_ge costly]

/-- Fixed observation and decision overhead is affordable for all
nonnegative goal-specific prizes iff the best safe rule can cover it. -/
theorem affordable_iff (bill : ℚ) :
    (∃ go : M → Bool, ∀ prize : G → ℚ, (∀ g, 0 ≤ prize g) →
      0 ≤ weighted (play test record go) prize 0 bill) ↔
      bill ≤ saved test record (best test record) := by
  have aux (go : M → Bool) :
      (batch (play test record go)).net 0 0 bill = saved test record go - bill := by
    rw [← batch_saved]
    simp [Ledger.net]
  simp_rw [robust_iff, aux, sub_nonneg]
  constructor
  · rintro ⟨go, keep, h⟩
    exact h.trans (optimal test record keep)
  · exact fun h => ⟨_, best_retains test record, h⟩

/-- The value of a finer observation is nonnegative before charging for it. -/
theorem refine_le [DecidableEq N] (coarse : M → N) :
    saved test (coarse ∘ record) (best test (coarse ∘ record)) ≤
      saved test record (best test record) := by
  exact optimal test record (go := best test (coarse ∘ record) ∘ coarse)
    (best_retains test (coarse ∘ record))

/-- Full information can save work on each nonessential goal separately. -/
def Search.room (t : Search) : ℚ := if t.rescue then 0 else max 0 t.delta

omit [Fintype G] [DecidableEq M] in
theorem bounded {go : M → Bool} (keep : Retains (play test record go)) (g : G) :
    (if go (record g) then 0 else (test g).delta) ≤ (test g).room := by
  by_cases win : (test g).rescue
  · simp [Search.room, win, (retains_iff test record go).mp keep g win]
  · cases go (record g) <;> simp [Search.room, win]

/-- A collision between two strict preferences is exactly the obstruction
to getting every available saving. A tie can share a record with either side. -/
def Separates : Prop :=
  ∀ g h, record g = record h →
    ((test g).rescue ∨ (test g).delta < 0) →
    ¬ (test h).rescue → (test h).delta ≤ 0

theorem separates_iff :
    Separates test record ↔
    saved test record (best test record) = ∑ g, (test g).room := by
  constructor
  · intro sep
    -- Continue whenever at least one goal strictly needs it.
    let go (m : M) := decide (∃ g, record g = m ∧
      ((test g).rescue = true ∨ (test g).delta < 0))
    have keep : Retains (play test record go) := by
      rw [retains_iff]
      exact fun g hg => decide_eq_true ⟨g, rfl, Or.inl hg⟩
    refine le_antisymm (Finset.sum_le_sum fun g _ =>
      bounded test record (best_retains test record) g) ?_
    apply le_trans _ (optimal test record keep)
    apply Finset.sum_le_sum
    intro h _
    by_cases req : (test h).rescue
    · simp [Search.room, req, (retains_iff test record go).mp keep h req]
    · by_cases on : go (record h)
      · obtain ⟨g, same, force⟩ := of_decide_eq_true on
        simp [Search.room, req, on, sep g h same force req]
      · have hle : 0 ≤ (test h).delta := le_of_not_gt
          (fun neg => on (decide_eq_true ⟨h, rfl, Or.inr neg⟩))
        simp [Search.room, req, on, hle]
  · intro eq g h same force free
    have keep := best_retains test record
    have point := (Finset.sum_eq_sum_iff_of_le
      (s := Finset.univ) (fun g _ => bounded test record keep g)).mp eq
    have on : best test record (record g) := by
      rcases force with win | neg
      · exact (retains_iff test record _).mp keep g win
      · by_contra off
        have hg := point g (Finset.mem_univ _)
        have nonneg : 0 ≤ (test g).room := by
          unfold Search.room
          split <;> simp
        simp only [off, ↓reduceIte] at hg
        exact neg.not_ge (hg ▸ nonneg)
    have hh := point h (Finset.mem_univ _)
    rw [← same, ite_eq_left on, Search.room, ite_eq_right free] at hh
    exact (le_max_right _ _).trans hh.ge

end Rati.Bridge.Stopping
