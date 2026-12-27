/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesInformation

/-!
# Comparing every marked conversation, including opposite speaking orders
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Parallel Rati.Learning Dialogue
namespace Plan

/-- Dominance of entire experiments about the two bits. For a
reversed order the source must retain the other reader's mark,
and the target can retain at most the two simultaneous marks. -/
def dominates (a b : Plan) :=
  a.1 = b.1 ∧
    if a.2.1 = b.2.1 then (b.2.2 = .full → a.2.2 = .full) ∧ a.2.2.covers b.2.2
    else a.2.2.covers .both ∧ (b.2.2 = .both ∨ b.2.2 = .stop)

instance (a b : Plan) : Decidable (dominates a b) := by unfold dominates; infer_instance

/-- A first speaker can never certify the opposite bit. -/
private theorem hidden :
    ∀ (r b : Bool) (m : Mode) (y : Bool),
      SupportSubset (record (b, r) m) (!b, y) (b, y) := by decide

private theorem consistent :
    ∀ (r b c o : Bool) (k : Mode),
      (∀ y, SupportSubset (say r (c, o, k)) (!b, y) (b, y)) →
        b = c ∧ (o = true → k = .both ∨ k = .stop) := by
  decide +kernel

variable {μ : Law Bool} {i : Binary.Report} {r b c o : Bool} {m k : Mode}

private theorem first_mark (h : μ.p i.2 < 1 / 2)
    (d : (signal μ μ (record i m)).BlackwellDominates
      (signal μ μ (record i k ∘ Prod.swap))) : m.covers .both := by
  have q : Function.FactorsThrough (probe i .both ∘ Prod.snd) (record i k ∘ Prod.swap) := by
    intro x y e
    change (Binary.event i x.2, false) = (Binary.event i y.2, false)
    exact congrArg (fun a => (a.1, false)) e
  have t := d.trans (signal_refine μ μ q)
  rw [record,signal_talk,signal_snd,Channel.tagged_snd_iff _ _ (complete_mark μ i)] at t
  exact (hit_order h).mp (t true)

private theorem reverse (a : μ.p i.2 < 1 / 2) (l : m.covers .both)
    (j : k = .both ∨ k = .stop) :
    (signal μ μ (record i m)).BlackwellDominates (signal μ μ (record i k ∘ Prod.swap)) := by
  refine ((record_order a).mpr ⟨by simp,l⟩).trans (signal_refine μ μ ?_)
  intro w z
  rcases j with rfl|rfl <;>
    simp [record,talk,reply,probe] <;> grind

private theorem left (e : μ.p r < 1 / 2) :
    (signal μ μ (record (b, r) m)).BlackwellDominates (signal μ μ (say r (c, o, k))) ↔
      dominates (b, false, m) (c, o, k) := by
  have a : μ.p (b, r).2 < 1 / 2 := e
  constructor
  · intro d
    obtain ⟨rfl,j⟩ := consistent r b c o k (fun y => (hidden r b m y).garble d)
    refine ⟨rfl,?_⟩
    cases o
    · exact (record_order a).mp d
    exact ⟨first_mark (k := k) a d,j rfl⟩
  rintro ⟨bc,h⟩
  change b = c at bc
  subst c
  cases o
  · exact (record_order a).mpr h
  exact reverse a h.1 h.2

/-- Exact comparison of all 28 descriptions, before identifying the
duplicate order for simultaneous marks. No choice of prior is involved. -/
theorem order_iff (e : μ.p r < 1 / 2) (a d : Plan) :
    (signal μ μ (say r a)).BlackwellDominates (signal μ μ (say r d)) ↔ dominates a d := by
  rcases a with ⟨x,l,u⟩
  rcases d with ⟨y,t,v⟩
  cases l
  · exact left (b := x) (m := u) (c := y) (o := t) (k := v) e
  rw [← compare_swap]
  cases t
  · exact left (b := x) (m := u) (c := y) (o := true) (k := v) e
  exact left (b := x) (m := u) (c := y) (o := false) (k := v) e

/-- The same test works for arbitrary labels and redundant turns
that preserve the transcript partition. -/
theorem compare {S T : Type} [Fintype S] [Fintype T]
    {s : World Bool Bool → S} {t : World Bool Bool → T}
    (e : μ.p r < 1 / 2) {a d : Plan}
    (u : ∀ w z, s w = s z ↔ say r a w = say r a z)
    (v : ∀ w z, t w = t z ↔ say r d w = say r d z) :
    (signal μ μ s).BlackwellDominates (signal μ μ t) ↔ dominates a d := by
  rw [← order_iff e]
  exact ⟨fun k => (signal_refine μ μ fun w z => (u w z).mpr).trans
      (k.trans (signal_refine μ μ fun w z => (v w z).mp)),
    fun k => (signal_refine μ μ fun w z => (u w z).mp).trans
      (k.trans (signal_refine μ μ fun w z => (v w z).mpr))⟩

end Plan

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
