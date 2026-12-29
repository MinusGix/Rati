/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReaderClock
import Rati.LogicalInduction.EffectiveReaderFresh
import Rati.LogicalInduction.EffectiveReaderExistence

/-!
# The Boolean observation criterion for an open frontier

The outstanding claim need only be open arbitrarily late. The proof
selects later open dates after the preceding claim has been confirmed.
A common interval of dense answers is exactly what permits protection
against every specified countable family of readers.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

/-- Every designated claim is eventually certified true. -/
def Confirmed (W : WorldStream World) (eval : World → Φ → ℚ) (claim : ℕ → Φ) : Prop :=
  ∀ n, ∃ m, ∀ w ∈ W.atDay m, eval w (claim n) = 1

/-- The observed claim can still pay zero at arbitrarily late dates. -/
def Unresolved (W : WorldStream World) (eval : World → Φ → ℚ) (claim : ℕ → Φ) : Prop :=
  ∀ m, ∃ n ≥ m, ∃ w ∈ W.atDay n, eval w (claim n) = 0

/-- The clock is chosen from the evidence alone, in advance of the
market and the reader. There is no bound on settlement delays. -/
theorem Unresolved.select (openDay : Unresolved W eval claim)
    (proof : Confirmed W eval claim) :
    ∃ t : ℕ → ℕ, ∃ inc : StrictMono t, Fresh (Clock.stream W inc) eval (claim ∘ t) := by
  choose next late zero using openDay
  choose due one using proof
  let t : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (next 0)
    (fun _ n => next (max (n+1) (due n)))
  have after (k) : max (t k + 1) (due (t k)) ≤ t (k+1) := late _
  have inc : StrictMono t := strictMono_nat_of_lt_succ (fun k =>
    (le_max_left _ _).trans (after k))
  refine ⟨t, inc, ?_, fun k w hw =>
    one _ w (W.anti ((le_max_right ..).trans (after k)) hw)⟩
  rintro (_ | k)
  · exact zero 0
  exact zero (max (t k + 1) (due (t k)))

theorem Unresolved.exploits (openDay : Unresolved W eval claim)
    (proof : Confirmed W eval claim)
    (unit : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ eval w (claim n) ∧ eval w (claim n) ≤ 1)
    (lack : ¬ Room test) :
    ∃ r : Reader ι Φ, ∀ P : Market Φ ℚ, (∀ n, 0 ≤ P n (claim n) ∧ P n (claim n) ≤ 1) →
      ExploitsStream W eval P (r.trade test claim P) := by
  obtain ⟨t, inc, fresh⟩ := openDay.select proof
  obtain ⟨r, force⟩ := fresh.exploits_on (fun n => unit (t n)) lack
  exact ⟨Clock.delay inc r, fun P prices =>
    (Clock.exploits_iff inc r test claim P W eval).mpr (force _ fun n => prices (t n))⟩

theorem Confirmed.top (proof : Confirmed W eval claim) {v : World} (live : v ∈ W.limit) :
    ∀ n, eval v (claim n) = 1 := by
  intro n
  obtain ⟨k, yes⟩ := proof n
  exact yes v (Set.mem_iInter.mp live k)

theorem Confirmed.protects (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) (room : Room test) : Protects W eval test claim := by
  obtain ⟨v, hv⟩ := live
  exact fun _ count => room.at_limit unit hv (proof.top hv) count

theorem Protects.individual (can : Protects W eval test claim) (r : Reader ι Φ) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧ ¬ ExploitsStream W eval P (r.trade test claim P) := by
  obtain ⟨P, prices, safe⟩ := can _ (Set.countable_singleton r)
  exact ⟨P, prices, safe _ ⟨r, Set.mem_singleton r, rfl⟩⟩

/-- Protecting each reader separately already implies the simultaneous
result on every countable family under these hypotheses. -/
theorem Unresolved.individual_iff (openDay : Unresolved W eval claim)
    (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    (∀ r : Reader ι Φ, ∃ P : Market Φ ℚ, UnitPrices P ∧
      ¬ ExploitsStream W eval P (r.trade test claim P)) ↔ Room test := by
  constructor
  · intro each
    by_contra fail
    obtain ⟨r, win⟩ := openDay.exploits proof
      (fun n w hw => unit w (W.anti (Nat.zero_le _) hw) _) fail
    obtain ⟨P, prices, safe⟩ := each r
    exact safe (win P fun n => prices n _)
  exact fun room => (proof.protects unit live room).individual

theorem Unresolved.protects_iff (openDay : Unresolved W eval claim)
    (proof : Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Protects W eval test claim ↔ Room test :=
  ⟨fun can => (openDay.individual_iff proof unit live).mp can.individual,
    proof.protects unit live⟩

open OpenFrontier

theorem bits_iff : Protects bits bitPayoff test id ↔ Room test := by
  have yes : Confirmed bits bitPayoff id := by
    intro n
    exact ⟨n+1, fun w hw => by simp [bitPayoff, hw n (Nat.lt_succ_self _)]⟩
  have future : Unresolved bits bitPayoff id := by
    intro m
    exact ⟨m, le_rfl, fun i => decide (i < m), fun i hi => by simp [hi], by simp [bitPayoff]⟩
  exact future.protects_iff yes
    (fun w _ j => by unfold bitPayoff; split <;> simp)
    ⟨fun _ => true, Set.mem_iInter.mpr (fun _ _ _ => rfl)⟩

/-- The same condition is exact even when all core properties and
protection against every computable schedule are required. -/
theorem complete_iff :
    (∀ C : Set (Reader ι ℕ), C.Countable → ∃ P : Market ℕ ℚ,
      Complete.SatisfiesCompleteLIA bits bitPayoff P ∧
      IsLogicalInductorStream bits bitPayoff (schedules ℕ) P ∧
      IsLogicalInductorStream bits bitPayoff (family test id C P) P) ↔ Room test := by
  rw [← bits_iff]
  constructor
  · intro all C hc
    obtain ⟨P, core, _, safe⟩ := all C hc
    exact ⟨P, core.unit, safe⟩
  intro can C hc
  exact can.complete (fun w _ j => by unfold bitPayoff; split <;> simp)
    ⟨fun _ => true, Set.mem_iInter.mpr (fun _ _ _ => rfl)⟩ (schedules_countable ℕ) hc

end Rati.LogicalInduction.Universal.Effective.Reader
