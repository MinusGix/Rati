/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactQuoteSlopeGame

/-!
# Prices that move without nesting
-/

namespace LogicalChainsExamples

open Rati.LogicalInduction

open Compact Announcement Chain

variable {Φ World : Type*} (W : WorldStream World) (v : World → Φ → ℚ)
  (D : ℕ → Set (Φ → ℚ)) (n : ℕ)

example : OpenLoop W v D ↔ Chain.Test W v D := open_iff

example (bounded : ∀ i ≥ n, Panel.Bounded (D i) id) :
    OpenLoop W v D ↔ Panel.Joint W v (convexify D) :=
  convexify_iff bounded

example (full : ∀ i, (D i).Nonempty) (bounded : ∀ i ≥ n, Panel.Bounded (D i) id)
    (convex : ∀ i ≥ n, Mixtures.hull (D i) id ⊆ Game.numeric (D i)) :
    OpenLoop W v D ↔ Panel.Joint W v D :=
  (convex_criterion full bounded convex).1.trans
    (convex_criterion full bounded convex).2.2.symm

example (bounded : ∀ i ≥ n, EitherBound (W.atDay i) v (D i))
    (convex : ∀ i ≥ n, Mixtures.hull (D i) id ⊆ Game.numeric (D i)) :
    Panel.Joint W v D ↔ ScreenTest W v D :=
  (moving_iff (regular bounded convex)).2

example {c : ℚ} (pos : 0 < c) (full : ∀ i ≥ n, (D i).Nonempty)
    (ok : Regular W v D n) :
    Coverage.Below W v D n c ↔ ¬ Available W v D n c :=
  ok.below full pos

example : OpenLoop Slope.worlds Slope.pay (fun _ => Slope.menu) ∧
    ¬ Panel.Individual Slope.worlds Slope.pay (fun _ => Slope.menu) :=
  ⟨Slope.fixed_safe, Slope.no_protection⟩

example : Chain.Test Slope.worlds Slope.pay (fun _ => Slope.menu) ∧
    ¬ ScreenTest Slope.worlds Slope.pay (fun _ => Slope.menu) :=
  Slope.screening_essential

end LogicalChainsExamples
