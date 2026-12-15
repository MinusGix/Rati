/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.Investment

/-!
# The one-slot cost formula

The workload determines the number of reuses of each kind of record.
The cheapest preparation route need not be the direct one.
-/

namespace Rati.Bridge.ProgramChoice.Preparation

namespace Prices

variable (p : Prices)

/-- Buy the regular answer or search for it, releasing the proof engine. -/
def direct := min (3 + p.premium) (p.build + 3)

/-- A timing measurement also converts a known layout into an answer. -/
def answer := min p.direct (2 + p.reference + 2)

/-- Or use the same measurement in the opposite direction. -/
def layout := min (2 + p.reference) (p.direct + 2)

theorem answer_le {k : Kit} (h : k.knowsAnswer) : p.answer ≤ k.price p false := by
  obtain ⟨src, r, t⟩ := k
  cases src <;> cases r <;> cases t <;>
    simp [Kit.knowsAnswer, Kit.price, Mode.price, answer, direct] at *

theorem layout_le {k : Kit} (h : k.knowsLayout) : p.layout ≤ k.price p false := by
  obtain ⟨src, r, t⟩ := k
  cases src <;> cases r <;> cases t <;>
    simp [Kit.knowsLayout, Kit.price, Mode.price, layout, direct] at *

/-- The four ways to use one slot, in order of no investment, a proof
engine, a compiled answer, or a calibrated timeout instruction. -/
def oneSlot (w : Workload) : ℕ :=
  let n := w.regular + w.fresh
  min (min (n * (3 + p.premium)) (p.build + n * 3))
      (min (p.answer + w.fresh * (3 + p.premium)) (p.layout + n * 2))

theorem lower (w : Workload) {a : Plan} (ok : a.Valid 1) :
    p.oneSlot w ≤ a.total p w := by
  obtain ⟨k, ⟨i, l⟩, retain⟩ := a
  have space := ok.2
  have available := ok.1
  unfold oneSlot
  dsimp only
  cases i <;> cases l <;> cases retain <;>
    simp [Plan.slots, Cache.bits] at space
  · apply le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
    simp [Plan.total, bill, Plan.regular, Plan.fresh, Mode.price, Nat.add_mul]
  · apply le_trans (le_trans (min_le_left _ _) (min_le_right _ _))
    simp [Plan.total, bill, Plan.regular, Plan.fresh, Mode.price, Kit.price, Nat.add_mul]
    omega
  · apply le_trans (le_trans (min_le_right _ _) (min_le_right _ _))
    have := p.layout_le (k := k) (available.2 rfl)
    simp [Plan.total, bill, Plan.regular, Plan.fresh, Mode.price, Nat.add_mul]
    omega
  · apply le_trans (le_trans (min_le_right _ _) (min_le_left _ _))
    have := p.answer_le (k := k) (available.1 rfl)
    simp [Plan.total, bill, Plan.regular, Plan.fresh, Mode.price]
    omega

/-- Every entry of the formula is attainable. Together with winner_le
this gives an exact minimum even over arbitrary encoders and decoders. -/
theorem oneSlot_eq {w : Workload} {a : Plan} (win : a ∈ winners p w 1) :
    a.total p w = p.oneSlot w := by
  obtain ⟨ok, least⟩ := (mem_winners _ _ _ _).mp win
  refine le_antisymm ?_ (p.lower w ok)
  have outside := least ⟨{}, {}, false⟩ (by decide)
  have proofs := least ⟨{}, {}, true⟩ (by decide)
  have observed := least ⟨{source := .observe}, {answer := true}, false⟩ (by decide)
  have derived := least ⟨{source := .search}, {answer := true}, false⟩ (by decide)
  have fromLayout := least ⟨{reference := true, time := true}, {answer := true}, false⟩
    (by decide)
  have reference := least ⟨{reference := true}, {layout := true}, false⟩ (by decide)
  have timed := least ⟨{source := .observe, time := true}, {layout := true}, false⟩
    (by decide)
  have timedProof := least ⟨{source := .search, time := true}, {layout := true}, false⟩
    (by decide)
  simp only [oneSlot, layout, answer, direct, ← Nat.add_min_add_right, le_min_iff]
  simp [Plan.total, bill, Kit.price, Mode.price, Plan.regular, Plan.fresh, Nat.add_mul]
    at outside proofs observed derived fromLayout reference timed timedProof ⊢
  omega

theorem wins_iff {a : Plan} (w : Workload) (valid : a.Valid 1) :
    a ∈ winners p w 1 ↔ a.total p w = p.oneSlot w := by
  refine ⟨p.oneSlot_eq, fun h => (mem_winners _ _ _ _).mpr ⟨valid, ?_⟩⟩
  intro b ok
  rw [h]
  exact p.lower w ok

end Prices

end Rati.Bridge.ProgramChoice.Preparation
