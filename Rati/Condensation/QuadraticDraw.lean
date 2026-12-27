/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FixedDraw

/-!
# An integer test for isolated copies with quadratic odds
-/

namespace Rati.Condensation.Law.Quadratic
open Rati.Learning Function Marginal

variable {A B : ℕ} {σ : Law Bool} {n : ℕ} {z : ℝ}

/-- Evaluate a + b z in the basis 1,z. A true branch
multiplies by the odds z with z² = A z + B. -/
def branch (A B : ℕ) (p q : ℕ × ℕ) :=
  (p.1 + B * q.2, p.2 + q.1 + A * q.2)

/-- Unnormalized event mass as a pair of natural numbers. -/
def tally (A B : ℕ) : ∀ n : ℕ, ((Fin n → Bool) → Bool) → ℕ × ℕ
  | 0, f => if f (fun _ => false) then (1, 0) else (0, 0)
  | n + 1, f => branch A B
      (tally A B n (fun w => f (Fin.cons false w)))
      (tally A B n (fun w => f (Fin.cons true w)))

noncomputable def value (z : ℝ) (p : ℕ × ℕ) : ℝ := p.1 + p.2 * z

theorem value_branch (h : z ^ 2 = A * z + B) (p q : ℕ × ℕ) :
    value z (branch A B p q) = value z p + z * value z q := by
  simp only [value, branch, Nat.cast_add, Nat.cast_mul]
  linear_combination -(q.2 : ℝ) * h

private theorem next_mass (σ : Law Bool) (f : (Fin (n + 1) → Bool) → Bool) :
    (σ.iid (n + 1)).mass f true =
      σ.p false * (σ.iid n).mass (fun w => f (Fin.cons false w)) true +
      σ.p true * (σ.iid n).mass (fun w => f (Fin.cons true w)) true := by
  rw [← (σ.iid_prepend n).mass, Law.mass, Fintype.sum_prod_type,
    Law.mass, Law.mass, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_bool]
  simp [prepend, Law.prod_apply, mul_ite, mul_comm, add_comm]

theorem tally_mass (e : σ.p true = σ.p false * z) (h : z ^ 2 = A * z + B)
    (f : (Fin n → Bool) → Bool) :
    (σ.iid n).mass f true = σ.p false ^ n * value z (tally A B n f) := by
  induction n with
  | zero =>
    have w : ∀ x : Fin 0 → Bool, x = fun _ => false := fun _ => Subsingleton.elim _ _
    have a : f = fun _ => f (fun _ => false) := funext fun x => congrArg f (w x)
    rw [a, Law.mass, Fintype.sum_unique, iid_apply]
    by_cases c : f (fun _ => false) = true <;> simp [tally, value, c]
  | succ n ih =>
    rw [next_mass, ih, ih, tally, value_branch h, e, pow_succ]
    ring

/-- Equality with a projection certifies a new copy of the input. -/
def check (A B : ℕ) (f : (Fin (n + 1) → Bool) → Bool) : Bool :=
  decide (∀ i c, tally A B _ (fun w => f (update w i c)) =
    tally A B (n + 1) (fun w => w 0))

theorem check_sound (e : σ.p true = σ.p false * z) (h : z ^ 2 = A * z + B)
    {f : (Fin (n + 1) → Bool) → Bool} (a : check A B f) : IsolatedDraw σ σ 1 f := by
  have t := of_decide_eq_true a
  apply bool_draw (Nat.succ_pos _)
  intro i c
  refine Eq.trans ?_ (σ.iid_at (n + 1) 0 true)
  rw [tally_mass e h, tally_mass e h, t]

end Rati.Condensation.Law.Quadratic
