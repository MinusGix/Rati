/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordContact

/-!
# Two evaluations of an isolated event

Changing the letter weights by elements of an ideal changes the
mass of an isolated event only in a high power of that ideal.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E R : Type} [Fintype E] [CommRing R] {σ : Law E} {n r : ℕ}
    {q : sourceRing σ} {I : Ideal R} {f : (Fin n → E) → Bool}

def event (v : E → R) (f : (Fin n → E) → Bool) :=
  ∑ w, (∏ i, v (w i)) * (if f w then 1 else 0)

theorem event_image (h : Centered (fun _ => σ) r (fun w =>
    (if f w then 1 else 0) - q.val)) (φ : sourceRing σ →+* R) :
    event (φ ∘ weight σ) f = φ q := by
  have e : event (weight σ) f = q := by
    apply (sourceRing σ).subtype_injective
    refine Eq.trans ?_ (isolated_mass h)
    rw [event,map_sum,mass]
    exact sum_congr rfl fun w _ => by
      rw [map_mul,map_prod,iid_apply]
      cases f w <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_one,map_zero,
        mul_zero,mul_one]
      rfl
  conv_rhs => rw [← e]
  simp only [event,map_sum,map_mul,map_prod,comp_apply]
  exact sum_congr rfl fun w _ => by split <;> simp

theorem event_contact (h : Centered (fun _ => σ) r (fun w =>
    (if f w then 1 else 0) - q.val)) (φ : sourceRing σ →+* R)
    {v : E → R} (b : ∑ a, v a = 1) (d : ∀ a, v a - φ (weight σ a) ∈ I) :
    event v f - φ q ∈ I ^ (r + 1) := by
  let u := fun w => (if f w then 1 else 0) - q
  have t : Centered (fun _ => σ) r (fun w => (u w).val) := by
    convert h using 1
    funext w
    unfold u
    split <;> rfl
  have p : ∑ w : Fin n → E, ∏ i, v (w i) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => E) (fun _ a => v a)]
    simp [b]
  convert ideal_contact t φ d using 1
  conv_lhs => rhs; rw [← one_mul (φ q),← p]
  rw [event,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun w _ => by simp only [u]; split <;> simp [mul_sub]

/-- Only the order of isolation varies with the requested test.
The event and its input length may vary too. -/
def Recurring (σ : Law E) (x : ℝ) := ∀ r : ℕ, ∃ n : ℕ, σ.IsolatedEvent n r x

theorem Recurring.mem {x : ℝ} (u : Recurring σ x) : x ∈ sourceRing σ :=
  event_mem (u 0).choose_spec

theorem Recurring.contact (u : Recurring σ q.val)
    (φ ψ : sourceRing σ →+* R)
    (d : ∀ i, ψ (weight σ i) - φ (weight σ i) ∈ I) (k : ℕ) :
    ψ q - φ q ∈ I ^ k := by
  obtain ⟨n,f,h⟩ := u k
  rw [← event_image (q := q) h ψ]
  exact Ideal.pow_le_pow_right (Nat.le_succ k)
    (event_contact h φ (by simp only [comp_apply,← map_sum,weight_sum,map_one]) d)

end Rati.Condensation.Law.Marginal.Arithmetic
