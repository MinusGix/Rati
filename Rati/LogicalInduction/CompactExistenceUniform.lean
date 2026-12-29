/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceCap
import Rati.LogicalInduction.CompactExistenceThreshold

/-!
# Exact thresholds for uniform choice of a market

In the finite funded case select a common ceiling and finitely many
exceptional quotes, then select a path under that ceiling. With
countably many admissible paths one can always select by enumeration.
The non-Borel examples show that both guarantees are sharp.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

theorem solver_cap (h : Local T) (few : (Wide D).Finite)
    (cap : ∀ u ∈ region T D, ∃ k, u ∈ capped T D k) : Solver T D := by
  classical
  let := few.fintype
  let Z := (Wide D → ℚ) × ℕ
  let test (z : Z) := capped T (pin D z.1) z.2
  have form (z) : Borel (test z) := .basic (capped_closed h (pin_finite z.1) z.2)
  obtain ⟨key, see, select⟩ := Borel.pick form
  choose build obs good using fun z : Z => Cap.choose h (pin_finite z.1) z.2
  refine ⟨fun u => build (key u) u, fun n j =>
    see.bind (g := fun z u => build z u n j) fun z => obs z n j, fun u yes => ?_⟩
  obtain ⟨k, P, legal, ok⟩ := cap u yes
  let q (c : Wide D) := P c.val.1 c.val.2
  have inMenu : Admits (pin D q) P := by
    intro n j
    unfold pin
    split
    · exact ⟨legal _ _, rfl⟩
    exact legal _ _
  have yes' := select u ⟨(q, k), P, inMenu, ok⟩
  obtain ⟨allowed, bound⟩ := good (key u) u yes'
  refine ⟨pin_subset _ allowed, protects_iff.mpr fun i win => ?_⟩
  obtain ⟨n, w, live, over⟩ := win.2 (key u).2
  exact over.not_ge (bound _ _ _ live)

theorem solver_funded [Finite I] (h : Local T) (few : (Wide D).Finite)
    (low : ∀ u i P, Admits D P → BoundedBelowStream bits bitPayoff P (T u i P)) :
    Solver T D :=
  solver_cap h few fun u => (common_iff low u).mp

theorem uniform_funded (live : Live D) :
    (Wide D).Finite ↔
      ∀ T : Family Unit, Local T → Timely T → Funded T → Solver T D := by
  constructor
  · exact fun few _ h _ low => solver_funded h few fun u i P _ => ⟨1, low u i P⟩
  intro solve
  by_contra big
  obtain ⟨T, h, time, low, no⟩ := (funded_threshold live).mp big
  exact no ((solve T h time low).borel h)

theorem uniform_countable (live : Live D) :
    (Many D).Finite ↔
      ∀ T : Family ℕ, Local T → Timely T → Funded T → Solver T D := by
  constructor
  · exact fun few _ h _ _ => solver_few h few
  intro solve
  by_contra many
  obtain ⟨T, h, time, low, no⟩ := (countable_threshold live).mp many
  exact no ((solve T h time low).borel h)

theorem uniform_risk (live : Live D) :
    (Many D).Finite ↔
      ∀ T : Family Unit, Local T → Timely T → Solver T D := by
  constructor
  · exact fun few _ h _ => solver_few h few
  intro solve
  by_contra many
  obtain ⟨T, h, time, no⟩ := (risk_threshold live).mp many
  exact no ((solve T h time).borel h)

end Existence

end Rati.LogicalInduction.Compact
