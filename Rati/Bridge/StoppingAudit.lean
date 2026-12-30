/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Stopping

/-!
# Auditing a frozen set of proposed stops

Fix both the proposed stops and the paired search outcomes before sampling.
Give every size-`r` subset of the stops equal weight. An audit is clean if
running the full tactic on its sample reveals no missed proof. For an
unsafe rule, the clean fraction counts audits that miss every rescue.

These are finite counts. They give no posterior probability of safety after
one clean audit and make no assumption about goals outside the batch.
-/

namespace Rati.Bridge.Stopping.Audit

open Rati.Bridge.LemmaReuse

variable {G M : Type} (test : G → Search) (stops : Finset G)

/-- The rescues that would be lost by stopping on every goal in this set. -/
def hidden := stops.filter fun g => (test g).rescue

def proposed [Fintype G] (record : G → M) (go : M → Bool) :=
  Finset.univ.filter fun g => ¬ go (record g)

/-- Only the rejected goals need auditing for retention. -/
theorem retains_iff_no_hidden [Fintype G] (record : G → M) (go : M → Bool) :
    Retains (play test record go) ↔ (hidden test (proposed record go)).card = 0 := by
  rw [retains_iff, hidden, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · exact fun h _ hg win => (Finset.mem_filter.mp hg).2 (h _ win)
  · exact fun h g win => by_contra fun stop =>
      h (Finset.mem_filter.mpr ⟨Finset.mem_univ g, stop⟩) win

def clean (r : ℕ) :=
  (stops.powersetCard r).filter fun s => (hidden test s).card = 0

theorem clean_eq (r : ℕ) :
    clean test stops r = (stops.filter fun g => ¬ (test g).rescue).powersetCard r := by
  ext s
  simp only [clean, Finset.mem_filter, Finset.mem_powersetCard, hidden,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro ⟨⟨sub, size⟩, ok⟩
    exact ⟨fun _ hg => Finset.mem_filter.mpr ⟨sub hg, ok hg⟩, size⟩
  · rintro ⟨sub, size⟩
    exact ⟨⟨fun _ hg => (Finset.mem_filter.mp (sub hg)).1, size⟩,
      fun _ hg => (Finset.mem_filter.mp (sub hg)).2⟩

theorem clean_count (r : ℕ) :
    (clean test stops r).card = (stops.card - (hidden test stops).card).choose r := by
  rw [clean_eq, Finset.card_powersetCard, hidden]
  have h := Finset.card_filter_add_card_filter_not (s := stops) (fun g => (test g).rescue)
  rw [← Nat.eq_sub_of_add_eq' h]

/-- Require a feasible sample size so that the denominator is positive. -/
def cleanFraction (r : ℕ) (_ : r ≤ stops.card) : ℚ :=
  (clean test stops r).card / ((stops.powersetCard r).card : ℚ)

variable {r : ℕ} (hr : r ≤ stops.card)

theorem cleanFraction_eq :
    cleanFraction test stops r hr =
      ((stops.card - (hidden test stops).card).choose r : ℚ) / stops.card.choose r := by
  rw [cleanFraction, clean_count, Finset.card_powersetCard]

/-- Every such audit detects a rescue exactly when there are too few
nonrescues to fill the sample. -/
theorem cleanFraction_zero_iff :
    cleanFraction test stops r hr = 0 ↔ stops.card - (hidden test stops).card < r := by
  have nz : (stops.card.choose r : ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hr
  rw [cleanFraction_eq, div_eq_zero_iff, or_iff_left nz, Nat.cast_eq_zero,
    Nat.choose_eq_zero_iff]

private theorem single {n : ℕ} (hn : 0 < n) (h : r ≤ n) :
    ((n - 1).choose r : ℚ) / n.choose r = ((n - r : ℕ) : ℚ) / n := by
  have eq := Nat.choose_mul_succ_eq (n - 1) r
  rw [Nat.sub_add_cancel hn] at eq
  rw [div_eq_div_iff (by exact_mod_cast Nat.choose_ne_zero h) (by exact_mod_cast hn.ne'),
    mul_comm ((n - r : ℕ) : ℚ)]
  exact_mod_cast eq

/-- The worst case among unsafe proposals misses the rescue in a fraction
`(n - r) / n` of uniform samples without replacement. -/
theorem cleanFraction_le (loss : 0 < (hidden test stops).card) :
    cleanFraction test stops r hr ≤ ((stops.card - r : ℕ) : ℚ) / stops.card := by
  have hn := loss.trans_le (Finset.card_filter_le stops _)
  rw [cleanFraction_eq, ← single hn hr]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.choose_le_choose r (Nat.sub_le_sub_left loss stops.card)

/-- A single hidden rescue attains the bound at every feasible audit size. -/
theorem cleanFraction_single (one : (hidden test stops).card = 1) :
    cleanFraction test stops r hr = ((stops.card - r : ℕ) : ℚ) / stops.card := by
  have hn : 0 < stops.card := lt_of_lt_of_le (by omega : 0 < (hidden test stops).card)
    (Finset.card_filter_le stops _)
  rw [cleanFraction_eq, one, single hn hr]

/-- At any positive feasible sample size, retaining all proofs is equivalent
to *every* possible audit being clean. A single clean sample need not suffice. -/
theorem retains_iff_all_clean [Fintype G] (record : G → M) (go : M → Bool)
    (pos : 0 < r) (h : r ≤ (proposed record go).card) :
    Retains (play test record go) ↔ cleanFraction test (proposed record go) r h = 1 := by
  rw [retains_iff_no_hidden]
  constructor
  · intro safe
    rw [cleanFraction_eq, safe, Nat.sub_zero, div_self (by exact_mod_cast Nat.choose_ne_zero h)]
  · intro allClean
    by_contra loss
    have bad := cleanFraction_le test _ h (Nat.pos_of_ne_zero loss)
    rw [allClean] at bad
    have hn := pos.trans_le h
    apply bad.not_gt
    exact (div_lt_one (by exact_mod_cast hn)).mpr (by exact_mod_cast Nat.sub_lt hn pos)

end Rati.Bridge.Stopping.Audit
