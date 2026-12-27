/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.DualRows
import Rati.Condensation.GridCoins

/-!
# Restoring all rows after rounding

A second, independent block estimates the rounding bias. Its
weights need only have the correct grid, since the precision of
the first block can be increased after both lengths are fixed.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {p : ℝ} {s g N : ℕ}

namespace Anchor

variable (a : Anchor Q s g)

def mix (y : Input (s + Q.natDegree)) (x : Input s) :=
  ∑ i, a.retract y i * mass (point Q i) x

def adjust (z : Input s → Node Q → ℂ) (y : Input (s + Q.natDegree)) (i : Node Q) :=
  a.retract y i - ∑ x, a.mix y x * z x i

def repair (z : Input s → Node Q → ℂ) (w : Input (s + (s + Q.natDegree))) (i : Node Q) :=
  z (left s (s + Q.natDegree) w) i + a.adjust z (right s (s + Q.natDegree) w) i

variable (z : Input s → Node Q → ℂ)

theorem adjust_total (t : ∀ x, ∑ j, z x j = 1) (y : Input (s + Q.natDegree)) :
    ∑ i, a.adjust z y i = 0 := by
  unfold adjust
  rw [sum_sub_distrib,a.retract_total,sum_comm]
  simp only [← mul_sum,t,mul_one,mix,a.mass_total,sub_self]

theorem adjust_avg (h : Bias Q p) (i j : Node Q) :
    avg (point Q i) (fun y => a.adjust z y j) =
    hit i j - avg (point Q i) (fun x => z x j) := by
  simp only [adjust,avg_sub,a.retract_avg h,avg_sum,avg_mul,mix,a.mass_avg h]
  rfl

theorem repair_exact (h : Bias Q p) (t : ∀ x, ∑ j, z x j = 1) : Exact (a.repair z) := by
  constructor
  · intro w
    simp only [repair,sum_add_distrib,t,a.adjust_total z t,add_zero]
  · intro i j
    unfold repair
    rw [avg_add,avg_left _ (fun x => z x j) _,avg_right _ _ (fun y => a.adjust z y j),
      a.adjust_avg z h,add_sub_cancel]

theorem repair_eq (c : Exact z) (w : Input (s + (s + Q.natDegree))) (i : Node Q) :
    a.repair z w i = z (left s (s + Q.natDegree) w) i := by
  have b (y) : ∑ x, a.mix y x * z x i = a.retract y i := by
    simp only [mix,sum_mul,mul_assoc]
    rw [sum_comm]
    have d (j) : ∑ x, mass (point Q j) x * z x i = hit j i := c.row _ _
    simp only [← mul_sum,d,hit,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
      ↓reduceIte]
  rw [repair,adjust,b,sub_self,add_zero]

theorem continuous_repair : Continuous a.repair := by
  unfold repair adjust
  fun_prop

theorem repair_grid (h : Bias Q p) (k : ℕ) (l : k < s + Q.natDegree)
    (t : ∀ x, Mesh N (moment (point Q) (z x) k)) (w : Input (s + (s + Q.natDegree))) :
    Mesh (g*N) (moment (point Q) (a.repair z w) k) := by
  let x := left s (s + Q.natDegree) w
  let y := right s (s + Q.natDegree) w
  have e : moment (point Q) (a.repair z w) k =
      moment (point Q) (z x) k + (moment (point Q) (a.retract y) k -
        ∑ v, a.mix y v * moment (point Q) (z v) k) := by
    simp only [repair,adjust,moment,add_mul,sum_add_distrib,sub_mul,sum_sub_distrib,
      sum_mul,mul_assoc,mul_sum,x,y]
    rw [sum_comm (s := univ (α := Node Q)) (t := univ (α := Input s))]
  rw [e]
  exact ((t _).scale (dvd_mul_left _ _)).add
    (((a.retract_grid h _ _ l).scale (dvd_mul_right _ _)).sub (Mesh.sum fun v _ =>
      (a.mass_grid h y v (Nat.lt_add_of_pos_right h.pos)).mul (t v)))

end Anchor

end Rati.Condensation.Law.Marginal.Consensus
