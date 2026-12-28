/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MovingReal
import Rati.Condensation.EventContact

/-!
# Isolation from even one letter forces algebraicity

If an event has the same probability after revealing any individual
letter, its mass cannot have a nonzero first-order variation. This
works with arbitrary real source weights and every finite alphabet.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open TrivSqZeroExt
variable {E : Type} [Fintype E] {σ : Law E} {n r : ℕ} {x : ℝ}

/-- In a first-order perturbation, every source weight changes
by a multiple of ε. Isolation kills the entire linear term. -/
theorem fixed_first_order (a : σ.IsolatedEvent n r x) (l : 1 ≤ r)
    (f : ℝ →+* DualNumber ℝ) (h : ∀ y, (f y).fst = y) :
    f x = inl x := by
  let q : sourceRing σ := ⟨x,event_mem a⟩
  obtain ⟨u,c⟩ := a
  let φ := (inlHom ℝ ℝ).comp (sourceRing σ).subtype
  let ψ := f.comp (sourceRing σ).subtype
  have b : ∑ i, ψ (weight σ i) = 1 := by rw [← map_sum,weight_sum,map_one]
  have d (i) : ψ (weight σ i) - φ (weight σ i) ∈ kerIdeal ℝ ℝ := by
    change (f (σ.p i) - inl (σ.p i)).fst = 0
    rw [fst_sub,h,fst_inl,sub_self]
  have p := Ideal.pow_le_pow_right (I := kerIdeal ℝ ℝ) (Nat.succ_le_succ l)
    (event_contact (q := q) c φ b d)
  rw [kerIdeal_sq,Ideal.mem_bot,sub_eq_zero] at p
  exact (event_image (q := q) c ψ).symm.trans p

theorem _root_.Rati.Condensation.Law.IsolatedEvent.algebraic
    (a : σ.IsolatedEvent n r x) (l : 1 ≤ r) : IsAlgebraic ℚ x := by
  by_contra t
  obtain ⟨f,h,b⟩ := move_transcendental t
  rw [fixed_first_order a l f h,snd_inl] at b
  exact zero_ne_one b

end Rati.Condensation.Law.Marginal.Arithmetic
