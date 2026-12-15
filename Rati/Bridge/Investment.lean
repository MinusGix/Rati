/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.Cache

/-!
# Buying reasoning infrastructure for a workload

First choose a kit and whether to retain a proof engine. Then prepare
the data record. A static schedule reserves one live operation for each
class of encounter. Both classes must be handled exactly. The bill counts
setup once and every reserved use, even when a simulation times out.
-/

namespace Rati.Bridge.ProgramChoice.Preparation

open Rati.LogicalInduction.Decision

/-- Probe price is three plus the premium. Reference fee is additional
to the two units for timing. Proof setup includes preparing the interface
to the named response specification. -/
structure Prices where
  premium : ℕ
  reference : ℕ
  build : ℕ
  deriving Repr

structure Workload where
  regular : ℕ
  fresh : ℕ
  deriving Repr

def Mode.price (p : Prices) : Mode → ℕ
  | .lookup => 0
  | .simulate => 2
  | .prove => 3
  | .probe => 3 + p.premium

/-- A proof run during setup can share its engine with later runs.
Releasing the engine saves its slot but never refunds its build cost. -/
def Kit.price (k : Kit) (p : Prices) (retain : Bool) : ℕ :=
  (if retain || k.source == .search then p.build else 0) +
  (match k.source with
   | .skip => 0
   | .observe => Mode.probe.price p
   | .search => Mode.prove.price p) +
  (if k.reference then 2 + p.reference else 0) + (if k.time then 2 else 0)

def bill (p : Prices) (w : Workload) (k : Kit) (retain : Bool) (r f : Mode) :=
  k.price p retain + w.regular * r.price p + w.fresh * f.price p

structure Plan where
  kit : Kit
  cache : Cache
  retain : Bool
  deriving DecidableEq, Repr

namespace Plan

variable (a : Plan)

/-- One slot holds one data bit or reserves the proof engine. The
engine is a fixed device, never a world-dependent channel. -/
def slots := a.cache.bits + a.retain.toNat

def Valid (capacity : ℕ) := a.cache.Available a.kit ∧ a.slots ≤ capacity

instance (capacity : ℕ) : Decidable (a.Valid capacity) := by
  unfold Valid
  infer_instance

/-- Cheapest live instruction for a stranger, breaking ties in favor
of an already installed engine. -/
def fresh : Mode :=
  if a.cache.layout then .simulate else if a.retain then .prove else .probe

def regular : Mode := if a.cache.answer then .lookup else a.fresh

def total (p : Prices) (w : Workload) :=
  bill p w a.kit a.retain a.regular a.fresh

def store := a.cache.encode a.kit ∘ a.kit.collect

def play (returning : Bool) (w : World) (visitor : Bool) : ActionPD :=
  let o := if returning then a.regular.signal w.2 w.1 else a.fresh.signal w.2 visitor
  a.cache.read returning (a.store w) o

theorem supports : a.cache.Supports a.regular a.fresh := by
  unfold Cache.Supports regular fresh
  split_ifs <;> simp_all

theorem engine : a.regular = .prove ∨ a.fresh = .prove → a.retain := by
  unfold regular fresh
  split_ifs <;> simp_all

theorem correct {capacity : ℕ} (ok : a.Valid capacity) :
    Correct a.store a.regular a.fresh (a.cache.read true) (a.cache.read false) :=
  Cache.correct ok.1 a.supports

theorem within {capacity : ℕ} (ok : a.Valid capacity) :
    states a.store * 2 ^ a.retain.toNat ≤ 2 ^ capacity := by
  have size : states a.store ≤ 2 ^ a.cache.bits := by
    apply le_trans _ (a.cache.capacity a.kit)
    apply Finset.card_le_card
    intro x hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨a.kit.collect w, Finset.mem_univ _, rfl⟩
  apply le_trans (Nat.mul_le_mul_right _ size)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) ok.2

private theorem fresh_le (p : Prices) (m : Mode) (live : m ≠ .lookup)
    (cal : m = .simulate → a.cache.layout) (proof : m = .prove → a.retain) :
    a.fresh.price p ≤ m.price p := by
  cases m <;> unfold fresh <;> split_ifs <;> simp_all [Mode.price]
  omega

theorem least (p : Prices) (w : Workload) (r f : Mode) (ok : a.cache.Supports r f)
    (engine : r = .prove ∨ f = .prove → a.retain) :
    a.total p w ≤ bill p w a.kit a.retain r f := by
  have hr : a.regular.price p ≤ r.price p := by
    unfold regular
    split
    · exact Nat.zero_le _
    · rename_i miss
      exact a.fresh_le p r (fun h => miss (ok.1 h))
        (fun h => (ok.2.1 h).resolve_left miss) (fun h => engine (.inl h))
  have hf := a.fresh_le p f ok.2.2.1 ok.2.2.2 (fun h => engine (.inr h))
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hr) _)
    (Nat.mul_le_mul_left _ hf)

end Plan

/-- Any exact protocol, with an arbitrary encoder of the purchased
transcript and arbitrary decoders, admits a plan at least as cheap. -/
theorem reduce {M : Type} [DecidableEq M] (p : Prices) (w : Workload)
    {capacity : ℕ} {k : Kit} {retain : Bool} {encode : Kit.Transcript → M}
    {r f : Mode} {readR readF : M → Option Bool → ActionPD}
    (ok : Correct (encode ∘ k.collect) r f readR readF)
    (engine : r = .prove ∨ f = .prove → retain)
    (space : states (encode ∘ k.collect) * 2 ^ retain.toNat ≤ 2 ^ capacity) :
    ∃ a : Plan, a.Valid capacity ∧ a.total p w ≤ bill p w k retain r f := by
  obtain ⟨c, available, supports, size⟩ := compress ok
  let a : Plan := ⟨k, c, retain⟩
  refine ⟨a, ⟨available, ?_⟩, a.least p w r f supports engine⟩
  have bound := (Nat.mul_le_mul_right (2 ^ retain.toNat) size).trans space
  rw [← pow_add] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

private def flags := [false, true]
private def sources := [Source.skip, .observe, .search]

def plans : List Plan := do
  let src ← sources
  let ref ← flags
  let timing ← flags
  let answer ← flags
  let layout ← flags
  let engine ← flags
  return ⟨⟨src, ref, timing⟩, ⟨answer, layout⟩, engine⟩

theorem mem_plans (a : Plan) : a ∈ plans := by
  have flag (x : Bool) : x ∈ flags := by cases x <;> decide
  have source (x : Source) : x ∈ sources := by cases x <;> decide
  obtain ⟨⟨s, r, t⟩, ⟨i, l⟩, e⟩ := a
  simp [plans, flag, source]

/-- Enumerate all minimizers, retaining ties between different ways to
prepare the same cache. -/
def winners (p : Prices) (w : Workload) (capacity : ℕ) : List Plan :=
  let feasible := plans.filter fun a => decide (a.Valid capacity)
  feasible.filter fun a => feasible.all fun b => decide (a.total p w ≤ b.total p w)

theorem mem_winners (p : Prices) (w : Workload) (n : ℕ) (a : Plan) :
    a ∈ winners p w n ↔
      a.Valid n ∧ ∀ b : Plan, b.Valid n → a.total p w ≤ b.total p w := by
  simp [winners, mem_plans, or_iff_not_imp_left, and_comm]

theorem winner_exists (p : Prices) (w : Workload) (n : ℕ) :
    ∃ a, a ∈ winners p w n := by
  classical
  let possible (cost : ℕ) := ∃ a : Plan, a.Valid n ∧ a.total p w = cost
  have hit : ∃ cost, possible cost := by
    let empty : Plan := ⟨{}, {}, false⟩
    exact ⟨empty.total p w, empty, ⟨by simp [empty, Cache.Available], Nat.zero_le n⟩, rfl⟩
  obtain ⟨a, ok, ha⟩ := Nat.find_spec hit
  refine ⟨a, (mem_winners _ _ _ _).mpr ⟨ok, ?_⟩⟩
  intro b hb
  rw [ha]
  exact Nat.find_min' hit ⟨b, hb, rfl⟩

/-- A returned plan attains its bill and no allowed encoding beats it. -/
theorem winner_le {M : Type} [DecidableEq M]
    {p : Prices} {w : Workload} {n : ℕ} {a : Plan} (win : a ∈ winners p w n)
    {k : Kit} {retain : Bool} {encode : Kit.Transcript → M}
    {r f : Mode} {readR readF : M → Option Bool → ActionPD}
    (ok : Correct (encode ∘ k.collect) r f readR readF)
    (engine : r = .prove ∨ f = .prove → retain)
    (space : states (encode ∘ k.collect) * 2 ^ retain.toNat ≤ 2 ^ n) :
    a.total p w ≤ bill p w k retain r f := by
  obtain ⟨b, valid, h⟩ := reduce p w ok engine space
  exact (((mem_winners _ _ _ _).mp win).2 b valid).trans h

end Rati.Bridge.ProgramChoice.Preparation
