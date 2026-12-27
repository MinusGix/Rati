/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelHeavyLabel

/-!
# What equality forces on the heavy row and column
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V A B : Type} [Fintype U] [Fintype V] {p q r s t : ℝ}
  {μ : Law U} {ν : Law V} {n : Noise}
  {i : U} {j : V} {f : Bool × U → A} {g : Bool × V → B} {a : A} {b : B}

/-- Information remaining if the two senders reveal their bits
everywhere except at the respective atoms i and j. -/
def hiddenCost (n : Noise) (μ : Law U) (ν : Law V) (i : U) (j : V) :=
  μ.p i * ν.p j * (log 2 - binEntropy n.p)

theorem hidden_rectangle (n : Noise) (μ : Law U) (ν : Law V)
    (h : Hides f i a) (k : Hides g j b) :
    hiddenCost n μ ν i j ≤ term n (Axis.ofMask μ) (Axis.ofMask ν) f g (a, b) :=
  rect_floor n (h.mass μ false) (h.mass μ true) (k.mass ν false) (k.mass ν true)
    (μ.pos i).le (ν.pos j).le

variable [Finite A] [Finite B]

theorem hidden_le (n : Noise) (μ : Law U) (ν : Law V)
    (h : Hides f i a) (k : Hides g j b) :
    hiddenCost n μ ν i j ≤ (tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g)).2.2 :=
  (hidden_rectangle n μ ν h k).trans (term_le _ _ _ _ _ _)

theorem other_zero {z : A × B} (ne : z ≠ (a, b)) (h : Hides f i a) (k : Hides g j b)
    (eq : (tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g)).2.2 ≤ hiddenCost n μ ν i j) :
    term n (Axis.ofMask μ) (Axis.ofMask ν) f g z = 0 := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let w := term n (Axis.ofMask μ) (Axis.ofMask ν) f g
  have nn (c) : 0 ≤ w c := term_nonneg _ _ _ _ _ _
  have low : hiddenCost n μ ν i j ≤ w (a, b) := hidden_rectangle n μ ν h k
  have cap : ∑ c, w c ≤ hiddenCost n μ ν i j := (joint_sum _ _ _ _ _).symm.trans_le eq
  have e := Finset.single_le_sum (f := w) (fun c _ => nn c)
    (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ z⟩)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a, b))] at cap
  exact (nn z).antisymm' (by linarith only [e,cap,low])

theorem joint_swap_labels (n : Noise) (μ : Law U) (ν : Law V)
    (f : Bool × U → A) (g : Bool × V → B) :
    (tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g)).2.2 =
      (tableCosts n (Axis.ofMask ν) (Axis.ofMask μ) (send g f)).2.2 := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [joint_sum,joint_sum,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rect_swap _ _ _ _ _

theorem heavy_mass (h : Hides f i a) (k : Hides g j b)
    (eq : (tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g)).2.2 ≤ hiddenCost n μ ν i j) :
    ∀ d, output (Axis.ofMask μ) f d a = μ.p i := by
  let u := output (Axis.ofMask μ) f false a
  let v := output (Axis.ofMask μ) f true a
  have t := rect_homogeneous n (output_mem (Axis.ofMask μ) f false a).1
    (output_mem (Axis.ofMask μ) f true a).1 zero_le_one zero_le_one (ν.pos j).le
    (by simpa using k.mass ν false) (by simpa using k.mass ν true)
  simp only at t
  rw [rect_swap _ 1 1,rect_swap _ (output (Axis.ofMask ν) g false b)] at t
  have c : rect n.p u v 1 1 ≤ μ.p i * (log 2 - binEntropy n.p) := by
    apply (mul_le_mul_iff_right₀ (ν.pos j)).mp
    refine t.trans ((term_le n (Axis.ofMask μ) (Axis.ofMask ν) f g (a, b)).trans
      (eq.trans_eq ?_))
    unfold hiddenCost
    ring
  have e := rect_rigid n (μ.pos i) (h.mass μ false) (h.mass μ true) c
  rintro (_|_)
  · exact e.1
  exact e.2

end Rati.Condensation.NoisyParity.Masks.Parallel
