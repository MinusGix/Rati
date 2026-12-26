/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Phase
import Rati.Condensation.BinaryRecord

/-! # Coarse graining an error record with latent marks

A block that moves as a unit reports a capped number of disagreements.
The mark specifies which microscopic pattern was drawn inside that class.
See docs/PARITY_SCALE.md for the application to independent blocks.
-/

noncomputable section
namespace Rati.Condensation.Scale
open Rati.Learning Real

/-- The probabilities of no disagreement and exactly one disagreement.
All remaining mass belongs to the class of two or more. -/
structure Counts where
  zero : ℝ
  one : ℝ

namespace Counts

def merge (a b : Counts) : Counts :=
  ⟨a.zero * b.zero, a.one * b.zero + a.zero * b.one⟩

theorem assoc (a b c : Counts) :
    merge (merge a b) c = merge a (merge b c) := by
  unfold merge
  congr 1 <;> ring

theorem comm (a b : Counts) : merge a b = merge b a := by
  unfold merge
  congr 1 <;> ring

def H (a : Counts) :=
  negMulLog a.zero + negMulLog a.one + negMulLog (1 - a.zero - a.one)

def charge (a b : Counts) := (a.H + b.H - (merge a b).H) / 2

theorem charge_assoc (a b c : Counts) :
    charge a b + charge (merge a b) c = charge b c + charge a (merge b c) := by
  unfold charge
  rw [assoc]
  ring

end Counts

variable {Ω X U J : Type} [Fintype Ω] (μ : Law Ω) (e : Ω → X) (u : Ω → U)

/-- Reference posterior on the latent marks after observing the fine error.
In the application, revealed marks are fixed and all others have their priors. -/
def offset (ref : X → U → ℝ) :=
  μ.p.expect (fun w => log (ref (e w) (u w) / μ.mass u (u w)))

private theorem joint (j : Ω → J)
    (recover : ∀ x y, u x = u y → (e x = e y ↔ j x = j y)) :
    μ.H (fun w => (e w, u w)) = μ.given j u + μ.H u := by
  rw [Law.given, sub_add_cancel]
  apply μ.H_congr
  intro x y
  simp only [Prod.mk.injEq]
  exact ⟨fun h => ⟨(recover x y h.2).mp h.1, h.2⟩,
    fun h => ⟨(recover x y h.2).mpr h.1, h.2⟩⟩

/-- The exact remainder is the average KL divergence between the actual
posterior of hidden marks and the reference posterior. -/
theorem decompose (j : Ω → J)
    (recover : ∀ x y, u x = u y → (e x = e y ↔ j x = j y))
    (ref : X → U → ℝ) (pos : ∀ w, 0 < ref (e w) (u w)) :
    μ.H e - (μ.given j u + offset μ e u ref) =
    μ.p.expect (fun w => log (μ.mass (fun x => (e x, u x)) (e w, u w) /
      (μ.mass e (e w) * ref (e w) (u w)))) := by
  have eq := joint μ e u j recover
  rw [show μ.given j u = μ.H (fun w => (e w, u w)) - μ.H u by linarith only [eq]]
  unfold Law.H offset ProbDist.expect
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only
  have a := μ.mass_pos e w
  have b := μ.mass_pos u w
  have c := μ.mass_pos (fun x => (e x, u x)) w
  rw [log_div (pos w).ne' b.ne', log_div c.ne' (mul_pos a (pos w)).ne',
    log_mul a.ne' (pos w).ne']
  ring

/-- Even routing that inspects the fine marks pays the entropy offset. -/
theorem lower [Finite X] [Fintype U] (j : Ω → J)
    (recover : ∀ x y, u x = u y → (e x = e y ↔ j x = j y))
    (ref : X → U → ℝ) (nn : ∀ x a, 0 ≤ ref x a)
    (norm : ∀ x, ∑ a, ref x a = 1) (pos : ∀ w, 0 < ref (e w) (u w)) :
    μ.given j u + offset μ e u ref ≤ μ.H e := by
  let _ := Fintype.ofFinite X
  rw [← sub_nonneg, decompose μ e u j recover ref pos]
  let pair := fun w => (e w, u w)
  let q := fun z : X × U => μ.mass e z.1 * ref z.1 z.2
  have total {T : Type} [Fintype T] (f : Ω → T) : ∑ t, μ.mass f t = 1 := by
    simpa [μ.p.sum_eq_one] using μ.group_on f Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => (1:ℝ))
  have sum : ∑ z, q z = 1 := by
    simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, norm, mul_one, total]
  let k := fun z => log (μ.mass pair z / q z)
  change 0 ≤ ∑ w, μ.p w * k (pair w)
  rw [← μ.group_on pair Finset.univ (fun _ => Finset.mem_univ _) k]
  calc
    0 = ∑ z, (μ.mass pair z - q z) := by rw [Finset.sum_sub_distrib, total, sum, sub_self]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      apply sub_le_mul_log_div (μ.mass_nonneg pair z)
        (mul_nonneg (μ.mass_nonneg e z.1) (nn z.1 z.2))
      intro ne
      obtain ⟨w, rfl⟩ := (μ.mass_pos_iff pair z).mp
        (lt_of_le_of_ne (μ.mass_nonneg pair z) (Ne.symm ne))
      exact (mul_pos (μ.mass_pos e w) (pos w)).ne'

theorem exact_of_posterior (j : Ω → J)
    (recover : ∀ x y, u x = u y → (e x = e y ↔ j x = j y))
    (ref : X → U → ℝ) (pos : ∀ w, 0 < ref (e w) (u w))
    (indep : ∀ w, μ.mass (fun x => (e x, u x)) (e w, u w) =
      μ.mass e (e w) * ref (e w) (u w)) :
    μ.H e = μ.given j u + offset μ e u ref := by
  rw [← sub_eq_zero, decompose μ e u j recover ref pos]
  apply Finset.sum_eq_zero
  intro w _
  simp only [indep, div_self (mul_pos (μ.mass_pos e w) (pos w)).ne', log_one, mul_zero]

end Rati.Condensation.Scale
