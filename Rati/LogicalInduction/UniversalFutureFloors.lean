/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRealization

/-!
# Static tests against all future lower bounds

At one date, consider all lower payoff bounds certified at any later
date. Test one quote to a fixed accuracy in units of today's spreads.
The bound may be certified long after the date defining the spreads.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}

/-- Satisfy every future floor, up to an error measured today. -/
def FutureFit (W : WorldStream World) (eval : World → Φ → R)
    (i : ℕ) (ε : R) (p : Φ → R) : Prop :=
  ∀ q d, 0 ≤ d → Spread (W.atDay i) eval q d →
    ∀ n ≥ i, ∀ b, (∀ w ∈ W.atDay n, b ≤ value (eval w) q) →
      b ≤ value p q + ε*d

end Rati.LogicalInduction.Universal
