/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCoverageConvex

/-!
# From a single static test to joint protection

Start with arbitrary rational price menus. Impose closure under
averages and nesting only on their numerical completions after a
chosen date. Neither individual prices nor their number is bounded.
-/

namespace LogicalCoverageExamples

open Rati.LogicalInduction

open Compact Announcement Coverage

variable {Φ World : Type*} (W : WorldStream World) (v : World → Φ → ℚ)
  (D : ℕ → Set (Φ → ℚ)) (n : ℕ)
  (bounded : Panel.Bounded (W.atDay n) v)
  (nested : Coverage.Nested D n)

example : Panel.Individual W v D → Coverage.Test W v D := test_of_individual

include bounded nested

example : Panel.Joint W v D ↔ Coverage.Test W v D := (nested_iff bounded nested).2

example : Panel.Individual W v D ↔ Panel.Joint W v D :=
  (nested_iff bounded nested).1.trans (nested_iff bounded nested).2.symm

variable (full : ∀ i, (D i).Nonempty) (live : ∀ i, (W.atDay i).Nonempty)
  (cap : ∀ i, Universal.FiniteUpside (W.atDay i) v Set.univ)

include cap

include full in
example : (∃ q : ExprStrategy Φ ℚ, Today q.toTrader ∧ Risk.Backed W v q ∧
    Panel.Forces W v D q) ↔ ¬ Panel.Joint W v D := today_iff full cap bounded nested

include live

example (c : ℚ) (pos : 0 < c) : Below W v D n c ↔
    ∀ i ≥ n, Supports (W.atDay i) v (D i) c := below_iff live cap bounded nested pos

example (c : ℚ) (pos : 0 < c) : Below W v D n c ↔
    ∀ i ≥ n, ∀ d : ℚ, 0 < d → d < c → ¬ Within W v D 1 i (d, 0) :=
  Coverage.horizon_iff live cap bounded nested pos

end LogicalCoverageExamples
