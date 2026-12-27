/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderPrice
import Rati.Condensation.ExactOrder
import Rati.Condensation.ParityExactRadius

/-!
# The asymptotic obstruction to exact product views

At vanishing price slack exact conditional independence can last
through only a sublinear number of positions.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Filter Topology Experiment

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}
    {Y D : Type} [Fintype D] {K : Channel State D ℝ} {v : ℝ}

/-- This relaxation allows arbitrary public behavior at each position.
Only the conditional independence of small sets of pairs is prescribed. -/
def Feasible (n r : ℕ) (v : ℝ) : Prop :=
  IndependentCode (square p) read n r v

theorem feasible_of_exact (a : ExactCode (square p) read K n r v) (b : 1 ≤ r) :
    Feasible p n r v :=
  a.independentCode b

theorem feasible_of_refine {h : ν.Push ((square p).iid n) z} {y : Bool → F → Y}
    (a : ExactCodeOn h y K r v) (b : 1 ≤ r)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) : Feasible p n r v :=
  a.independentCode b f g

theorem vanishing (k : ℕ → ℕ) (q : ∀ᶠ n in atTop, k n ≤ n)
    (a : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Feasible p n (k n) (binaryRate p.p + ε)) :
    Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  apply order_vanishes (imperfect p) k q
  rwa [rate_eq]

end Rati.Condensation.NoisyParity.Words.Order
