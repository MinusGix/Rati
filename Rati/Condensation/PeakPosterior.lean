/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PeakCharge
import Rati.Condensation.MomentPosterior

/-!
# Singleton posterior constraints and the mass of every message
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

open Marginal

variable {E F S : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {μ : Law E} {ν : Law F} {z : F → Fin n → E} {s : F → S}
    {v : F} {p : Fin n → Law E} {I A D a V : ℝ}

theorem Independent.logarithmic (y : Independent ν z s r)
    (w : ∀ i, post ν z s v i = (p i).p.prob) (h : ν.Push (μ.iid n) z) (l : 1 ≤ r) (t : 0 < n)
    (b : ∀ i, Peak (p i) (centeredLog p μ I i) A D a V) (d : 0 < A) (e : 0 < a) :
    n * I + log n / 2 - log (peakFactor A D a V) ≤ -log (ν.mass s (s v)) :=
  Agree.logarithmic (q := atMessage ν z s v) (y.moments w) l t
    (ν.mass_pos s v) (posterior_cap h s v) b d e

end Rati.Condensation.Law.Local
