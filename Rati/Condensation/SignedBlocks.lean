/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedIsolation

/-!
# Products on fresh blocks

A contrast of mean zero need not be isolated, but a product of
k copies is orthogonal to every test of fewer than k letters.
The same product identity holds at every point of the simplex.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Sampling BitPoly
variable {E : Type} [Fintype E] {σ : Law E} {x y : ℝ} {m n r : ℕ}
    {f : (Fin m → E) → ℤ} {g : (Fin n → E) → ℤ}

def times (f : (Fin m → E) → ℤ) (g : (Fin n → E) → ℤ) (w : Fin (m + n) → E) :=
  f (w ∘ firstBlock m n) * g (w ∘ lastBlock m n)

theorem times_value (p : E → ℝ) (f : (Fin m → E) → ℤ) (g : (Fin n → E) → ℤ) :
    value p (times f g) = value p f * value p g :=
  value_blocks p f g

theorem Realizes.blocks (a : Realizes σ r x f) (b : Realizes σ r y g) :
    Realizes σ r (x*y) (times f g) := by
  have t : OrthogonalBelow σ 0 (fun w => (g w : ℝ)) :=
    fun _ h => (Nat.not_lt_zero _ h).elim
  have v : OrthogonalBelow σ 0 (fun _ : Fin m → E => -x) :=
    fun _ h => (Nat.not_lt_zero _ h).elim
  unfold Realizes at *
  have u := (a.blocks t).sub (by simpa only [zero_add] using v.blocks b :
    OrthogonalBelow σ (r + 1) (fun w : Fin (m + n) → E =>
      -x * ((g (w ∘ lastBlock m n) : ℝ) - y)))
  convert u using 1
  funext z
  simp only [times,Int.cast_mul]
  ring

theorem vanish_power (a : value σ.p f = 0) (k : ℕ) :
    ∃ (l : ℕ) (u : (Fin l → E) → ℤ),
      OrthogonalBelow σ k (fun w => u w) ∧ ∀ p, value p u = value p f ^ k := by
  induction k with
  | zero =>
    refine ⟨0,fun _ => 1,fun _ h => (Nat.not_lt_zero _ h).elim,fun p => ?_⟩
    simp [value]
  | succ k ih =>
    obtain ⟨l,u,h,t⟩ := ih
    have c : OrthogonalBelow σ 1 (fun w => (f w : ℝ)) := by
      simpa only [Realizes,sub_zero] using realizes_zero a
    refine ⟨_,times u f,?_,fun p => by rw [times_value,t,pow_succ]⟩
    simpa only [times,Int.cast_mul] using h.blocks c

end Rati.Condensation.Law.Marginal.Arithmetic
