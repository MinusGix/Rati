/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelMessage
import Rati.Condensation.ParityLocalRule

/-!
# Three costs of two separate messages

The first two use just the opposite local message. The third is the
sum of the information remaining in each product of two labels.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

open Classical in
/-- Indicator of a single local label. -/
def hit {I A : Type} (f : I → A) (z : A) (i : I) : Bool := decide (f i = z)

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J) (f : I → A) (g : J → B)

theorem first_cost :
    (tableCosts n x y (send f g)).1 = charge n y x g := given_left n x y f g

theorem second_cost :
    (tableCosts n x y (send f g)).2.1 = charge n x y f := given_right n x y f g

/-- Conditional information in one joint message, weighted by its probability. -/
def term (z : A × B) :=
  rect n.p (rate x (hit f z.1) false) (rate x (hit f z.1) true)
    (rate y (hit g z.2) false) (rate y (hit g z.2) true)

theorem term_nonneg (z : A × B) : 0 ≤ term n x y f g z :=
  rect_nonneg n (rate_mem _ _ _).1 (rate_mem _ _ _).1 (rate_mem _ _ _).1 (rate_mem _ _ _).1

theorem joint_sum [Fintype A] [Fintype B] :
    (tableCosts n x y (send f g)).2.2 = ∑ z, term n x y f g z := by
  refine (Cells.joint (send f g) n x y).symm.trans ?_
  apply Finset.sum_congr rfl
  intro z _
  have e : Cells.piece (Axis.table n x y) (send f g) z =
      Local.cut n x y (hit f z.1) (hit g z.2) := by
    funext w
    rcases z with ⟨a,b⟩
    by_cases p : f w.1 = a <;> by_cases q : g w.2 = b <;>
      simp [Cells.piece,Local.cut,hit,send,p,q]
  rw [e,cut_contribution]
  rfl

variable [Finite A] [Finite B]

theorem joint_nonneg : 0 ≤ (tableCosts n x y (send f g)).2.2 := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [joint_sum]
  exact Finset.sum_nonneg (fun z _ => term_nonneg n x y f g z)

theorem term_le (z : A × B) : term n x y f g z ≤ (tableCosts n x y (send f g)).2.2 := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [joint_sum]
  exact Finset.single_le_sum (fun t _ => term_nonneg n x y f g t) (Finset.mem_univ _)

/-- Designate one label as silence, without changing the partition. -/
def miss {I A : Type} (f : I → A) (z : A) := fun i => !hit f z i

theorem silent (a : A) (b : B) :
    rect n.p (1-rate x (miss f a) false) (1-rate x (miss f a) true)
        (1-rate y (miss g b) false) (1-rate y (miss g b) true) ≤
      (tableCosts n x y (send f g)).2.2 := by
  unfold miss
  simp only [rate_compl,sub_sub_cancel]
  exact term_le n x y f g (a,b)

end Rati.Condensation.NoisyParity.Masks.Parallel
