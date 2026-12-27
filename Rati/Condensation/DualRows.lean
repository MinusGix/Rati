/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.PilotError

/-!
# Exact rows on all conjugates

Weights sum to one on every input. Averaging at any root recovers
the corresponding row of the identity, including the exterior nodes.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
open scoped ComplexConjugate
variable {m n : ℕ} {Q : ℤ[X]}

structure Exact (u : Input n → Node Q → ℂ) : Prop where
  total : ∀ x, ∑ j, u x j = 1
  row : ∀ i j, avg (point Q i) (fun x => u x j) = hit i j

def left (m n : ℕ) (x : Input (m + n)) : Input m := ((Fin.appendEquiv m n).symm x).1

def right (m n : ℕ) (x : Input (m + n)) : Input n := ((Fin.appendEquiv m n).symm x).2

theorem avg_block (z : ℂ) (f : Input m → ℂ) (g : Input n → ℂ) :
    avg z (fun x => f (left m n x) * g (right m n x)) = avg z f * avg z g :=
  avg_pair z f g

theorem avg_left (z : ℂ) (f : Input m → ℂ) (n : ℕ) :
    avg z (fun x => f (left m n x)) = avg z f := by
  simpa only [mul_one,avg_const] using avg_block z f (fun _ : Input n => 1)

theorem avg_right (z : ℂ) (m : ℕ) (g : Input n → ℂ) :
    avg z (fun x => g (right m n x)) = avg z g := by
  simpa only [one_mul,avg_const] using avg_block z (fun _ : Input m => 1) g

theorem rows_sum (z : ℂ) (f : Input n → Node Q → ℂ) (t : ∀ x, ∑ j, f x j = 1) :
    ∑ j, avg z (fun x => f x j) = 1 := by
  rw [← avg_sum]
  simp only [t,avg_const]

theorem Exact.reflected {u : Input n → Node Q → ℂ} (h : Exact u) :
    Exact (fun x => reflect (u x)) := by
  constructor
  · intro x
    change ∑ j, conj (u x (bar j)) = 1
    rw [← map_sum,show ∑ j, u x (bar j) = 1 from
      (Equiv.sum_comp (bars Q) (u x)).trans (h.total x),map_one]
  · intro i j
    have b := congrArg (starRingEnd ℂ) (h.row (bar i) (bar j))
    have e : bar i = bar j ↔ i = j := (bars Q).injective.eq_iff
    simpa only [avg,map_sum,point_bar,mass_conj,map_mul,Complex.conj_conj,reflect,hit,e,
      apply_ite conj,map_one,map_zero] using b

def blend (u : Node Q → ℂ) (i : Node Q) : ℂ := (u i + reflect u i) / 2

theorem Exact.blended {u : Input n → Node Q → ℂ} (h : Exact u) :
    Exact (fun x => blend (u x)) := by
  constructor
  · intro x
    unfold blend
    rw [← sum_div,sum_add_distrib,h.total,h.reflected.total]
    norm_num
  · intro i j
    change avg _ (fun x => (u x j + reflect (u x) j) / 2) = _
    simp only [div_eq_mul_inv,avg_mul,avg_add,h.row,h.reflected.row]
    ring

theorem blend_real (u : Node Q → ℂ) (k : ℕ) :
    ((moment (point Q) (blend u) k).re : ℂ) = moment (point Q) (blend u) k := by
  have a : reflect (blend u) = blend u := by
    ext1 i
    simp only [reflect,blend,bar_bar,map_div₀,map_ofNat,map_add,Complex.conj_conj,add_comm]
  apply Complex.conj_eq_iff_re.mp
  rw [← moment_reflect,a]

end Rati.Condensation.Law.Marginal.Consensus
