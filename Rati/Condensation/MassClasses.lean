/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedScores

/-!
# Counting words of equal mass

Any nonconstant word has many companions of equal mass. Two
families of transpositions give a linear lower bound without
any assumptions on arithmetic relations among the letter weights.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E X Y : Type} [Fintype E] [Fintype X] [Fintype Y] {σ : Law E} {n : ℕ}

def cell (μ : Law X) (z : ℝ) := univ.filter fun w => μ.p w = z

@[simp] theorem mem_cell {μ : Law X} {w : X} {z : ℝ} :
    w ∈ cell μ z ↔ μ.p w = z := by simp [cell]

open Classical in
theorem swap_bound {w : Fin n → E} (μ : Law E) (i : Fin n) :
    (univ.filter fun j => w j ≠ w i).card ≤ (cell (μ.iid n) ((μ.iid n).p w)).card := by
  let f := fun j => w ∘ Equiv.swap i j
  refine card_le_card_of_injOn f ?_ ?_
  · intro j _
    exact mem_cell.mpr (Equiv.prod_comp (Equiv.swap i j) (μ.p.prob ∘ w))
  intro j a k b h
  by_contra l
  have u := (mem_filter.mp a).2
  have e := congrFun h j
  simp only [f,comp_apply,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show j ≠ i by rintro rfl; exact u rfl) l] at e
  exact u e.symm

theorem small_cell_constant {w : Fin n → E} {z : ℝ} (a : w ∈ cell (σ.iid n) z)
    (b : 2 * (cell (σ.iid n) z).card < n) : ∃ x, w = fun _ => x := by
  classical
  have l : 0 < n := by omega
  rw [← mem_cell.mp a] at b
  let i : Fin n := ⟨0,l⟩
  refine ⟨w i,funext fun j => ?_⟩
  by_contra u
  have t := card_filter_add_card_filter_not (s := univ) (fun k => w k ≠ w i)
  have v : (univ.filter fun k => ¬ w k ≠ w i).card ≤
      (univ.filter fun k => w k ≠ w j).card :=
    card_le_card fun k e => mem_filter.mpr ⟨mem_univ _,fun d =>
      u ((d.symm.trans (not_not.mp (mem_filter.mp e).2)))⟩
  rw [card_univ,Fintype.card_fin] at t
  have x := swap_bound (w := w) σ i
  have y := swap_bound (w := w) σ j
  omega

def countSum (μ : Law X) (c : X → ℤ) (z : ℝ) := ∑ x ∈ cell μ z, c x

theorem count_one (μ : Law X) (z : ℝ) :
    countSum μ (fun _ => 1) z = (cell μ z).card := by simp [countSum]

theorem count_product (μ : Law X) (ν : Law Y) (c : X → ℤ) (d : Y → ℤ) (z : ℝ) :
    countSum (μ.prod ν) (fun w => c w.1 * d w.2) z =
      ∑ x, c x * countSum ν d (z / μ.p x) := by
  simp only [countSum,cell,sum_filter,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_ite,mul_zero]
  exact if_congr (by rw [prod_apply,eq_div_iff (μ.pos x).ne',mul_comm (ν.p y)]) rfl rfl

theorem weighted_counts (μ : Law X) (c : X → ℤ) :
    ∑ z ∈ univ.image μ.p, z * (countSum μ c z : ℝ) = μ.p.expect (fun x => (c x : ℝ)) := by
  rw [ProbDist.expect,← sum_fiberwise_of_maps_to (g := μ.p.prob) (s := univ) (t := univ.image μ.p)
    (fun _ h => mem_image_of_mem _ h) (fun x => μ.p x * (c x : ℝ))]
  refine sum_congr rfl fun z _ => ?_
  rw [countSum,Int.cast_sum,mul_sum]
  exact sum_congr rfl fun x b => by rw [(mem_filter.mp b).2]

end Rati.Condensation.Law.Marginal.Arithmetic
