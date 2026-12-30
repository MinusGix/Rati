/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelayAttack
import Rati.LogicalInduction.EffectiveCalendar

/-!
# The exact overlap criterion for separate readers

Each date n has a last permitted copy h n. Count earlier dates whose
last permitted copy is still open. Bounded counts protect countably
many readers with arbitrary finite choices from one exact current
price. With unbounded counts one bit on each side suffices to defeat
all markets. Only the two endpoint destinations are needed.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

variable {h a b : ℕ → ℕ} {P Q : Prices} {r k i n : ℕ}

def Protects (h : ℕ → ℕ) : Prop :=
  ∀ L R : Set (Calendar.Menu h), L.Countable → R.Countable →
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout ((fun s => s.run false P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun s => s.run true P) '' R) P

namespace Pair

variable (d : Pair h) (a b : ℕ → ℕ) (s : Bool)

noncomputable def reader (x : ℚ) : Policy Claim where
  day n hist := (d.policies s (digit (if s then b n else a n) x)).day n hist
  causal n hist := (d.policies s _).causal n hist

noncomputable def menu (today : ∀ n, n ≤ h n) : Calendar.Menu h where
  choose := d.reader a b s
  finite n hist := by
    let orders (z) := (d.policies s z).day n hist
    apply (Set.finite_range orders).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨digit (if s then b n else a n) x, rfl⟩
  listed x n hist j late := by
    intro mem
    have eq := d.narrow s (digit (if s then b n else a n) x) n hist j mem
    rw [eq] at late
    cases s
    · exact lt_irrefl _ late
    exact late.not_ge (today n)

theorem menu_run (today : ∀ n, n ≤ h n) (P : Prices) :
    (d.menu a b s today).run s P = d.run a b P s := rfl

variable {a b d}

theorem Wins.impossible (win : d.Wins a b) (today : ∀ n, n ≤ h n) :
    ¬ Protects h := by
  intro safe
  let l := d.menu a b false today
  let r := d.menu a b true today
  obtain ⟨P, prices, left, right⟩ := safe {l} {r} (Set.countable_singleton _)
    (Set.countable_singleton _)
  obtain ⟨s, gain⟩ := (win P prices).2
  cases s
  · exact left _ ⟨l, rfl, rfl⟩ gain
  exact right _ ⟨r, rfl, rfl⟩ gain

end Pair

theorem attack (wide : ¬ Calendar.Overlap h) :
    ∃ d : Pair h, d.Wins id id ∧ d.Uniform id id := by
  unfold Calendar.Overlap at wide
  push Not at wide
  exact (deep_id h wide).attack

/-- Any fixed last-destination calendar has a sharp criterion. -/
theorem protects_iff (today : ∀ n, n ≤ h n) : Protects h ↔ Calendar.Overlap h := by
  constructor
  · intro can
    by_contra wide
    obtain ⟨d, win, _⟩ := attack wide
    exact win.impossible today can
  exact fun cap _ _ left right => Calendar.Menu.protects today cap left right

/-- Just the n-th bit and just the two extreme destinations suffice
to test the entire class of finite menus on the calendar. -/
theorem pair_iff (today : ∀ n, n ≤ h n) :
    (∀ d : Pair h, ∃ P, UnitPrices P ∧
      ∀ s, ¬ ExploitsStream stream payout P (d.run id id P s)) ↔ Protects h := by
  constructor
  · intro quiet
    apply (protects_iff today).mpr
    by_contra wide
    obtain ⟨d, win, _⟩ := attack wide
    obtain ⟨P, prices, safe⟩ := quiet d
    obtain ⟨s, gain⟩ := (win P prices).2
    exact safe s gain
  intro can d
  let l := d.menu id id false today
  let r := d.menu id id true today
  obtain ⟨P, prices, left, right⟩ := can {l} {r}
    (Set.countable_singleton _) (Set.countable_singleton _)
  refine ⟨P, prices, fun s => ?_⟩
  cases s
  · exact left _ ⟨l, rfl, rfl⟩
  exact right _ ⟨r, rfl, rfl⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Relay
