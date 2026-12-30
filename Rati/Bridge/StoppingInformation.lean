/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Stopping

/-!
# Which goals warrant a closer look?

See a cheap group label first. On a whole group either decide from that
label or pay for the finer record and decide from it. A fine record includes
the label, recovered by `group`. The incremental bill is the total for that
group, so it can include a sum of different per-goal charges. The cheap
observation has a separate overhead for the whole replay.

This is a finite hindsight optimum. A policy may depend only on the selected
observations at decision time, although its construction uses replay outcomes.
The two attempts on each goal are fixed independently of observation choices.
-/

namespace Rati.Bridge.Stopping.Information

open Rati.Bridge.LemmaReuse

/-- The inspection decision can only use the cheap label. -/
structure Policy (M N : Type) where
  inspect : N → Bool
  cheap : N → Bool
  fine : M → Bool

variable {G M N : Type} (test : G → Search) (record : G → M) (group : M → N)

/-- Supply the cheap label and defer the fine observation until it is requested. -/
def Policy.act (p : Policy M N) (n : N) (read : Unit → M) : Bool :=
  if p.inspect n then p.fine (read ()) else p.cheap n

/-- Replay against a table containing all fine records, including skipped ones. -/
def Policy.go (p : Policy M N) (group : M → N) (m : M) : Bool :=
  p.act (group m) (fun _ => m)

variable [Fintype G] [DecidableEq N]

def groups := Finset.univ.image (group ∘ record)

/-- Gross savings on one group. Individual deltas can have either sign. -/
def within (go : M → Bool) (n : N) : ℚ :=
  ∑ g with group (record g) = n, if go (record g) then 0 else (test g).delta

theorem saved_by_group (go : M → Bool) :
    saved test record go = ∑ n ∈ groups record group, within test record group go n :=
  (Finset.sum_fiberwise_of_maps_to (g := group ∘ record) (t := groups record group)
    (fun _ h => Finset.mem_image_of_mem _ h) _).symm

variable [DecidableEq M]

/-- Local optimality only requires retention in the group under consideration.
A local improvement could be spliced into the globally optimal rule. -/
theorem within_le {go : M → Bool} (n : N)
    (keep : ∀ g, group (record g) = n → (test g).rescue → go (record g)) :
    within test record group go n ≤ within test record group (best test record) n := by
  let patch (m : M) := if group m = n then go m else best test record m
  have safe : Retains (play test record patch) := by
    rw [retains_iff]
    intro g hg
    unfold patch
    split
    · exact keep g ‹_› hg
    · exact (retains_iff ..).mp (best_retains test record) g hg
  have eq : saved test record patch - saved test record (best test record) =
      within test record group go n - within test record group (best test record) n := by
    unfold saved within
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : group (record g) = n <;> simp [patch, h]
  exact sub_nonpos.mp (eq ▸ sub_nonpos.mpr (Stopping.optimal test record safe))

def coarseValue := within test (group ∘ record) id (best test (group ∘ record))
def fineValue := within test record group (best test record)

/-- The most one can gain by inspecting a group, before paying for it. -/
def gain (n : N) := fineValue test record group n - coarseValue test record group n

theorem gain_nonneg (n : N) : 0 ≤ gain test record group n := by
  apply sub_nonneg.mpr
  apply within_le test record group (go := best test (group ∘ record) ∘ group) n
  exact fun g _ hg => (retains_iff ..).mp (best_retains test (group ∘ record)) g hg

/-- Use the best retention-preserving rule on each branch of a fixed
inspection schedule. -/
def fixed (inspect : N → Bool) : Policy M N :=
  ⟨inspect, best test (group ∘ record), best test record⟩

theorem fixed_retains (inspect : N → Bool) :
    Retains (play test record ((fixed test record group inspect).go group)) := by
  rw [retains_iff]
  intro g hg
  unfold Policy.go Policy.act fixed
  split
  · exact (retains_iff ..).mp (best_retains test record) g hg
  · exact (retains_iff ..).mp (best_retains test (group ∘ record)) g hg

variable (bill : N → ℚ)

/-- Buy on a strict gain. Ties are settled in favor of the cheap label. -/
def select := fixed test record group (fun n => decide (bill n < gain test record group n))

theorem select_retains :
    Retains (play test record ((select test record group bill).go group)) :=
  fixed_retains test record group _

def charge (inspect : N → Bool) : ℚ :=
  ∑ n ∈ groups record group, if inspect n then bill n else 0

def net (p : Policy M N) : ℚ :=
  saved test record (p.go group) - charge record group bill p.inspect

def cellNet (p : Policy M N) (n : N) : ℚ :=
  within test record group (p.go group) n - if p.inspect n then bill n else 0

omit [DecidableEq M] in
theorem net_eq (p : Policy M N) :
    net test record group bill p =
      ∑ n ∈ groups record group, cellNet test record group bill p n := by
  unfold net charge cellNet
  rw [saved_by_group test record group, Finset.sum_sub_distrib]

omit [DecidableEq M] in
theorem cellNet_eq (p : Policy M N) (n : N) :
    cellNet test record group bill p n =
      if p.inspect n then within test record group p.fine n - bill n
      else within test (group ∘ record) id p.cheap n := by
  cases h : p.inspect n <;> simp only [cellNet, h, Bool.false_eq_true, ↓reduceIte, sub_zero]
  · apply Finset.sum_congr rfl
    intro g hg
    simp [Policy.go, Policy.act, (Finset.mem_filter.mp hg).2, h]
  · apply congrArg (· - bill n)
    apply Finset.sum_congr rfl
    intro g hg
    simp [Policy.go, Policy.act, (Finset.mem_filter.mp hg).2, h]

theorem fixed_cell (inspect : N → Bool) (n : N) :
    cellNet test record group bill (fixed test record group inspect) n =
      if inspect n then fineValue test record group n - bill n
      else coarseValue test record group n := by
  rw [cellNet_eq]
  rfl

theorem fixed_cell_optimal {p : Policy M N} (keep : Retains (play test record (p.go group)))
    (n : N) :
    cellNet test record group bill p n ≤
      cellNet test record group bill (fixed test record group p.inspect) n := by
  rw [cellNet_eq, fixed_cell]
  rw [retains_iff] at keep
  split
  · rename_i h
    apply sub_le_sub_right
    apply within_le
    intro g hg win
    simpa [Policy.go, Policy.act, hg, h] using keep g win
  · rename_i h
    apply within_le
    intro g hg win
    change group (record g) = n at hg
    simpa [Policy.go, Policy.act, hg, h] using keep g win

theorem select_cell (n : N) :
    cellNet test record group bill (select test record group bill) n =
      max (coarseValue test record group n) (fineValue test record group n - bill n) := by
  unfold select
  rw [fixed_cell]
  simp only [decide_eq_true_eq, gain, lt_sub_comm (a := bill n)]
  split
  · exact (max_eq_right (le_of_lt ‹_›)).symm
  · exact (max_eq_left (le_of_not_gt ‹_›)).symm

theorem cell_optimal {p : Policy M N} (keep : Retains (play test record (p.go group))) (n : N) :
    cellNet test record group bill p n ≤
      cellNet test record group bill (select test record group bill) n := by
  apply (fixed_cell_optimal test record group bill keep n).trans
  rw [fixed_cell, select_cell]
  split
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- Strict improvement over the best cheap rule is possible exactly below
the threshold. A rescue forces continuation even at a large positive delta. -/
theorem worth_iff (n : N) :
    (∃ p : Policy M N, p.inspect n ∧ Retains (play test record (p.go group)) ∧
        coarseValue test record group n < cellNet test record group bill p n) ↔
      bill n < gain test record group n := by
  have eq : coarseValue test record group n <
      cellNet test record group bill (select test record group bill) n ↔
      bill n < gain test record group n := by
    rw [select_cell, lt_max_iff, gain, lt_sub_comm (a := bill n)]
    simp
  constructor
  · rintro ⟨p, _, keep, h⟩
    exact eq.mp (h.trans_le (cell_optimal test record group bill keep n))
  · exact fun h => ⟨select test record group bill, decide_eq_true h,
      select_retains test record group bill, eq.mpr h⟩

theorem select_net :
    net test record group bill (select test record group bill) =
      ∑ n ∈ groups record group,
        max (coarseValue test record group n) (fineValue test record group n - bill n) := by
  simp only [net_eq, select_cell]

theorem select_optimal {p : Policy M N} (keep : Retains (play test record (p.go group))) :
    net test record group bill p ≤ net test record group bill (select test record group bill) := by
  rw [net_eq, net_eq]
  exact Finset.sum_le_sum fun n _ => cell_optimal test record group bill keep n

/-- Which schedules can achieve the optimum? In every observed group
the decision must maximize the gain after paying. Both choices work on
ties and choices on unobserved labels never matter. -/
theorem schedule_iff (inspect : N → Bool) :
    (∃ p : Policy M N, p.inspect = inspect ∧ Retains (play test record (p.go group)) ∧
      net test record group bill p = net test record group bill (select test record group bill)) ↔
    ∀ n ∈ groups record group, Optimal (gain test record group n) (bill n) (inspect n) := by
  have bound (n : N) :=
    cell_optimal test record group bill (fixed_retains test record group inspect) n
  have eq : net test record group bill (fixed test record group inspect) =
      net test record group bill (select test record group bill) ↔
      ∀ n ∈ groups record group, Optimal (gain test record group n) (bill n) (inspect n) := by
    rw [net_eq, net_eq, Finset.sum_eq_sum_iff_of_le (fun n _ => bound n)]
    refine forall_congr' fun n => forall_congr' fun _ => ?_
    rw [fixed_cell, select_cell, eq_comm]
    cases h : inspect n
    · simp only [Bool.false_eq_true, ↓reduceIte, max_eq_left_iff, Optimal, gain]
      exact sub_le_comm
    · simp only [↓reduceIte, max_eq_right_iff, Optimal, gain]
      exact le_sub_comm
  rw [← eq]
  constructor
  · rintro ⟨p, rfl, keep, win⟩
    refine le_antisymm (select_optimal _ _ _ _ (fixed_retains _ _ _ _)) ?_
    rw [← win, net_eq, net_eq]
    exact Finset.sum_le_sum fun n _ => fixed_cell_optimal test record group bill keep n
  · exact fun win => ⟨_, rfl, fixed_retains test record group inspect, win⟩

theorem never_net :
    net test record group bill (fixed test record group (fun _ => false)) =
      saved test (group ∘ record) (best test (group ∘ record)) := by
  simp only [net, charge, fixed, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, sub_zero]
  rfl

theorem always_net :
    net test record group bill (fixed test record group (fun _ => true)) =
      saved test record (best test record) - (∑ n ∈ groups record group, bill n) := by
  simp only [net, charge, fixed, ↓reduceIte]
  rfl

/-- A selective rule strictly beats the best cheap rule iff some group
repays inspection with room to spare. -/
theorem beats_never_iff :
    saved test (group ∘ record) (best test (group ∘ record)) <
      net test record group bill (select test record group bill) ↔
      ∃ n ∈ groups record group, bill n < gain test record group n := by
  have cheap : saved test (group ∘ record) (best test (group ∘ record)) =
      ∑ n ∈ groups record group, coarseValue test record group n :=
    saved_by_group test (group ∘ record) id _
  rw [cheap, select_net, ← sub_pos, ← Finset.sum_sub_distrib,
    Finset.sum_pos_iff_of_nonneg (fun n _ => sub_nonneg.mpr (le_max_left _ _))]
  simp only [sub_pos, lt_max_iff, lt_self_iff_false, false_or, gain, lt_sub_comm]

/-- It strictly beats universal inspection iff some group's inspection
costs more than the gains available there. -/
theorem beats_always_iff :
    saved test record (best test record) - (∑ n ∈ groups record group, bill n) <
      net test record group bill (select test record group bill) ↔
      ∃ n ∈ groups record group, gain test record group n < bill n := by
  rw [saved_by_group test record group, ← Finset.sum_sub_distrib, select_net, ← sub_pos,
    ← Finset.sum_sub_distrib,
    Finset.sum_pos_iff_of_nonneg (fun n _ => sub_nonneg.mpr (le_max_right _ _))]
  simp only [sub_pos, lt_max_iff, lt_self_iff_false, or_false, gain, fineValue, sub_lt_comm]

/-- Include the batch overhead for the cheap observations. This tests
affordability for every nonnegative assignment of goal-specific prizes. -/
theorem affordable_iff (overhead : ℚ) :
    (∃ p : Policy M N, ∀ prize : G → ℚ, (∀ g, 0 ≤ prize g) →
      0 ≤ weighted (play test record (p.go group)) prize 0
        (overhead + charge record group bill p.inspect)) ↔
      overhead ≤ net test record group bill (select test record group bill) := by
  have aux (p : Policy M N) :
      (batch (play test record (p.go group))).net 0 0
        (overhead + charge record group bill p.inspect) =
      net test record group bill p - overhead := by
    rw [net, ← batch_saved]
    simp only [Ledger.net]
    ring
  simp_rw [robust_iff, aux, sub_nonneg]
  constructor
  · rintro ⟨p, keep, h⟩
    exact h.trans (select_optimal test record group bill keep)
  · exact fun h => ⟨_, select_retains test record group bill, h⟩

end Rati.Bridge.Stopping.Information
