/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Counterfactual.LayoutMemory
import Rati.Physics.Propagation

/-!
# The decision value of a trace left by a switch

The installed layout still changes reading prices, even when its trace
decays. The future reader gets one internal bit plus the surviving trace.
-/

namespace Rati.Counterfactual.SharedPremise.Menu

open Physics Experiment

variable {I O : Type} [Fintype I]

section
variable [DecidableEq I] (menu : Menu I Bool) (T : Trace Bool O)

/-- The observation occurs before the price increase target and query
are supplied. The response is an adaptive reader for every such pair. -/
def Through (w budget : ℕ) : Prop :=
  ∃ install store : Finset I → Bool, T.Supports install store
    (fun S (read : I → I → Test I Bool Bool) => ∀ i q,
      (repaired I).conduct S (read i q) = (repaired I).run q S ∧
      menu.cost (install S) + w * (repaired I).spent (menu.price (install S) i) S
        (read i q) ≤ budget)

theorem through_lost (lost : ¬ T.Recoverable) (w budget : ℕ) :
    menu.Through T w budget ↔
      ∃ install store : Finset I → Bool, ∃ read, menu.Meets w budget install store read := by
  simp only [Through, T.supports_hidden (T.common_iff.mpr lost)]
  rfl

theorem through_intact (safe : T.Recoverable) (w budget : ℕ) :
    menu.Through T w budget ↔
      ∃ install store : Finset I → Bool, ∃ read,
        menu.Meets w budget install (fun S => (install S, store S)) read := by
  simp only [Through, T.supports_visible safe]
  constructor
  · rintro ⟨install, store, read, ok⟩
    exact ⟨install, store, fun m => read m.2 m.1, ok⟩
  · rintro ⟨install, store, read, ok⟩
    exact ⟨install, store, fun m b => read (b, m), ok⟩

end

section
variable [LinearOrder I] (menu : Menu I Bool)

/-- The layout carries the first group's parity and internal memory the second. -/
def pairRecord (A : Finset I) (S : Finset I) : Bool × Bool :=
  (parityOn A S, parityOn Aᶜ S)

def pairRead (A : Finset I) (m : Bool × Bool) (i q : I) : Test I Bool Bool :=
  if i ∈ A then menu.blockRead m.1 A m.1 i q else menu.blockRead m.1 Aᶜ m.2 i q

theorem pair_recovers {k : ℕ} (two : 2 ≤ k) (size : Fintype.card I = 2 * k)
    {A : Finset I} (half : A.card = k) :
    menu.Recovers (k - 1) Prod.fst (pairRecord A) (menu.pairRead A) := by
  intro S i q
  by_cases hi : i ∈ A
  · rw [pairRead, ite_eq_left hi]
    exact menu.block_correct (by omega) _ S i q A _ (fun _ => ⟨hi, by omega, rfl⟩)
  · rw [pairRead, ite_eq_right hi]
    exact menu.block_correct (by omega) _ S i q Aᶜ _
      (fun _ => ⟨Finset.mem_compl.mpr hi, by rw [Finset.card_compl]; omega, rfl⟩)

/-- Each of the two layouts protects a single sensor at the same cost.
On 2k wires, any ambiguity in the switch trace doubles the optimum
worst-case reading charge from k-1 to 2k-2. -/
theorem through_iff {k c : ℕ} (two : 2 ≤ k) (size : Fintype.card I = 2 * k)
    (one : ∀ l, (menu.protect l).card = 1) (same : ∀ l, menu.cost l = c)
    (T : Trace Bool O) (w budget : ℕ) :
    menu.Through T w budget ↔
      (T.Recoverable ∧ c + w * (k - 1) ≤ budget) ∨ c + w * (2 * k - 2) ≤ budget := by
  by_cases safe : T.Recoverable
  · rw [menu.through_intact T safe]
    have monotone : c + w * (k - 1) ≤ c + w * (2 * k - 2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left w (by omega)) _
    constructor
    · rintro ⟨install, store, read, h⟩
      refine Or.inl ⟨safe, ?_⟩
      by_contra! low
      have cheap : menu.Recovers (k - 2) Prod.fst (fun S => (install S, store S)) read := by
        intro S i q
        obtain ⟨ok, paid⟩ := h S i q
        rw [same] at paid
        refine ⟨ok, ?_⟩
        apply Nat.le_of_lt_succ
        rw [show (k - 2).succ = k - 1 by omega]
        apply lt_of_not_ge
        intro high
        exact low.not_ge ((Nat.add_le_add_left (Nat.mul_le_mul_left w high) c).trans paid)
      obtain ⟨S, bound⟩ := menu.visible_lower (b := 2) (by omega) (by decide) cheap
      rw [Finset.card_compl, one] at bound
      omega
    · intro possible
      have cost : c + w * (k - 1) ≤ budget :=
        possible.elim (fun h => h.2) (fun h => monotone.trans h)
      obtain ⟨A, _, half⟩ := Finset.exists_subset_card_eq
        (show k ≤ (Finset.univ : Finset I).card by rw [Finset.card_univ]; omega)
      exact ⟨parityOn A, parityOn Aᶜ, menu.pairRead A,
        (menu.pair_recovers two size half).meets w budget (fun _ => by rw [same]; exact cost)⟩
  · rw [menu.through_lost T safe, menu.hidden_iff (by omega)]
    have charge (l : Bool) : menu.bill w l = c + w * (2 * k - 2) := by
      rw [bill, same, readings, Finset.card_compl, one, size,
        show max 1 (2 * k - 1 - 1) = 2 * k - 2 by omega]
    simp [charge, safe]

variable {R D : Type} [DecidableEq R] [DecidableEq D]

/-- The set of samples is purchased before seeing the world. Choosing
the set itself cannot encode another message. -/
def Buy (source : R → D) (offers : Finset R) (e f fee w budget : ℕ) : Prop :=
  ∃ A ⊆ offers, ∃ room, fee * A.card + room ≤ budget ∧
    menu.Through (Trace.samples source A e f) w room

/-- With a uniform fee, either buy one sample from each of e+2f+1
distinct components or skip the trace altogether. -/
theorem buy_iff {k c : ℕ} (two : 2 ≤ k) (size : Fintype.card I = 2 * k)
    (one : ∀ l, (menu.protect l).card = 1) (same : ∀ l, menu.cost l = c)
    (source : R → D) (offers : Finset R) (e f fee w budget : ℕ) :
    menu.Buy source offers e f fee w budget ↔
      (e + 2 * f < (offers.image source).card ∧
        fee * (e + 2 * f + 1) + (c + w * (k - 1)) ≤ budget) ∨
      c + w * (2 * k - 2) ≤ budget := by
  constructor
  · rintro ⟨A, sub, room, total, h⟩
    rcases (menu.through_iff two size one same _ w room).mp h with ⟨safe, enough⟩ | enough
    · have many := (Trace.samples_iff source A e f).mp safe
      have count := many.trans_le Finset.card_image_le
      exact Or.inl ⟨many.trans_le (Finset.card_le_card (Finset.image_subset_image sub)),
        (Nat.add_le_add (Nat.mul_le_mul_left fee count) enough).trans total⟩
    · exact Or.inr (enough.trans ((Nat.le_add_left _ _).trans total))
  · rintro (⟨many, total⟩ | total)
    · obtain ⟨A, sub, count, safe⟩ := Trace.select_samples source many
      exact ⟨A, sub, c + w * (k - 1),
        (Nat.add_le_add_right (Nat.mul_le_mul_left fee count) _).trans total,
        (menu.through_iff two size one same _ w _).mpr (.inl ⟨safe, le_rfl⟩)⟩
    · exact ⟨∅, Finset.empty_subset _, budget, by simp,
        (menu.through_iff two size one same _ w _).mpr (.inr total)⟩

end

end Rati.Counterfactual.SharedPremise.Menu
