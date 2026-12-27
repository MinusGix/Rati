/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.WindowGrid
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Product weights at real and complex biases

At a nonphysical conjugate these weights still sum to one. The sum
of their norms grows exponentially, which will allow an exact
correction with small pointwise size.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open scoped ComplexConjugate

abbrev Input (n : ℕ) := Fin n → Bool

def coin (z : ℂ) (b : Bool) := if b then z else 1 - z
def mass (z : ℂ) {n : ℕ} (x : Input n) := ∏ i, coin z (x i)
def avg (z : ℂ) {n : ℕ} (f : Input n → ℂ) := ∑ x, mass z x * f x
def gain (z : ℂ) := ‖z‖ + ‖1 - z‖

variable {z : ℂ} {m n : ℕ}

theorem mass_total (z : ℂ) (n : ℕ) : ∑ x : Input n, mass z x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun _ : Fin n => coin z)]
  simp [coin]

theorem mass_norm (z : ℂ) (n : ℕ) : ∑ x : Input n, ‖mass z x‖ = gain z ^ n := by
  simp only [mass,norm_prod]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun b => ‖coin z b‖)]
  simp [coin,gain]

theorem mass_conj (z : ℂ) (x : Input n) : mass (conj z) x = conj (mass z x) := by
  simp [mass,coin,apply_ite conj]

theorem mass_append (z : ℂ) (x : Input m) (y : Input n) :
    mass z (Fin.append x y) = mass z x * mass z y := by
  rw [mass,Fin.prod_univ_add]
  simp [mass]

theorem avg_const (z c : ℂ) : avg (n := n) z (fun _ => c) = c := by
  rw [avg,← sum_mul,mass_total,one_mul]

theorem avg_add (z : ℂ) (f g : Input n → ℂ) :
    avg z (fun x => f x + g x) = avg z f + avg z g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (z : ℂ) (f g : Input n → ℂ) :
    avg z (fun x => f x - g x) = avg z f - avg z g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_sum (z : ℂ) {I : Type} (s : Finset I) (f : I → Input n → ℂ) :
    avg z (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg z (f i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

theorem avg_mul (z : ℂ) (f : Input n → ℂ) (c : ℂ) :
    avg z (fun x => f x * c) = avg z f * c := by
  simp only [avg,sum_mul,mul_assoc]

theorem avg_pair (z : ℂ) (f : Input m → ℂ) (g : Input n → ℂ) :
    avg z (fun w => f ((Fin.appendEquiv m n).symm w).1 *
      g ((Fin.appendEquiv m n).symm w).2) = avg z f * avg z g := by
  rw [avg,← (Fin.appendEquiv m n).sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,avg,sum_mul,mul_sum]
  rw [sum_comm (s := univ (α := Input n))]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change mass z (Fin.append x y) * (f x * g y) = _
  rw [mass_append]
  ring

/-- The indicator of a fixed prefix of true bits. -/
def prefixOn (k : ℕ) (x : Input n) : ℂ :=
  ∏ i, if i.val < k then (if x i then (1:ℂ) else 0) else 1

theorem prefix_avg {k : ℕ} (a : k ≤ n) (z : ℂ) :
    avg z (prefixOn (n := n) k) = z ^ k := by
  let f (i : Fin n) (b : Bool) := coin z b * (if i.val < k then (if b then (1:ℂ) else 0) else 1)
  have h (i : Fin n) : ∑ b, f i b = if i.val < k then z else 1 := by
    by_cases l : i.val < k <;> simp [f,coin,l]
  rw [avg]
  simp only [mass,prefixOn,← Finset.prod_mul_distrib]
  change (∑ x : Input n, ∏ i, f i (x i)) = _
  rw [← Fintype.prod_sum]
  simp_rw [h]
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < k then z else 1),← prod_filter]
  have e : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp (fun b => b.trans_le a)
  simp [e]

theorem prefix_grid (k : ℕ) (x : Input n) : Mesh 1 (prefixOn k x) := by
  unfold prefixOn
  simpa only [one_pow] using Mesh.prod (N := 1) (s := univ) (f := fun i : Fin n =>
    if i.val < k then (if x i then (1:ℂ) else 0) else 1)
    (fun _ _ => by split_ifs <;> first | exact Mesh.one | exact Mesh.zero)

end Rati.Condensation.Law.Marginal.Consensus
