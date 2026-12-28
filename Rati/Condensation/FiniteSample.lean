/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordEntropy
import Rati.Learning.EmpiricalFrequency

/-!
# Event probabilities and sample means for finite laws

The empirical distribution may miss possible outcomes. Its type allows
zeros, whereas the sampling law is carried on its positive support.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E I : Type} [Fintype E] (μ : Law E)

open Classical in
def chance (P : E → Prop) := μ.p.expect (fun w => if P w then 1 else 0)

theorem chance_nonneg (P : E → Prop) : 0 ≤ μ.chance P :=
  μ.p.chance_nonneg P

theorem chance_mono {P Q : E → Prop} (h : ∀ w, P w → Q w) : μ.chance P ≤ μ.chance Q :=
  μ.p.chance_mono h

theorem chance_or (P Q : E → Prop) :
    μ.chance (fun w => P w ∨ Q w) ≤ μ.chance P + μ.chance Q :=
  μ.p.chance_or P Q

theorem chance_union [Fintype I] (P : I → E → Prop) :
    μ.chance (fun w => ∃ i, P i w) ≤ ∑ i, μ.chance (P i) :=
  μ.p.chance_union P

theorem chance_zero {P : E → Prop} (h : ∀ w, ¬ P w) : μ.chance P = 0 :=
  μ.p.chance_zero h

variable {N : ℕ} [NeZero N]

open Classical in
/-- Empirical frequencies of a nonempty sample. -/
def empirical (w : Fin N → E) := (ProbDist.uniform (R := ℝ)).map w

theorem empirical_expect (w : Fin N → E) (f : E → ℝ) :
    (empirical w).expect f = (N : ℝ)⁻¹ * ∑ i, f (w i) :=
  ProbDist.empirical_expect w f

theorem empirical_map {X : Type} [Fintype X] [DecidableEq X]
    (w : Fin N → E) (x : E → X) :
    (empirical w).map x = empirical (x ∘ w) :=
  ProbDist.empirical_map w x

end Rati.Condensation.Law
