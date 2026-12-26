/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Energy
import Rati.Condensation.Entropy

/-! # Conditional resampling, Dirichlet energy and least squares -/

noncomputable section
namespace Rati.Condensation.Law
open Rati.Learning

variable {E X : Type} [Fintype E] (μ : Law E) (z : E → X)

open Classical in
/-- Conditional mean on a reading. Off the support this returns zero. -/
def predict (f : E → ℝ) (a : X) : ℝ :=
  (∑ y, if z y = a then μ.p y * f y else 0) / μ.mass z a

open Classical in
/-- Stationary flow from keeping the reading and resampling the world. -/
def flow (x y : E) : ℝ :=
  if z y = z x then μ.p x * μ.p y / μ.mass z (z x) else 0

theorem flow_nonneg (x y : E) : 0 ≤ μ.flow z x y := by
  unfold flow
  split
  · exact (div_pos (mul_pos (μ.pos _) (μ.pos _)) (μ.mass_pos _ _)).le
  · exact le_rfl

theorem flow_symm (x y : E) : μ.flow z x y = μ.flow z y x := by
  by_cases h : z x = z y <;> simp [flow, h, eq_comm, mul_comm]

theorem flow_apply (f : E → ℝ) (x : E) :
    ∑ y, μ.flow z x y * f y = μ.p x * μ.predict z f (z x) := by
  rw [predict, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : z y = z x <;> simp [flow, h]; ring

theorem flow_sum (x : E) : ∑ y, μ.flow z x y = μ.p x := by
  have h : μ.predict z (fun _ => 1) (z x) = 1 := by
    simpa [predict, mass] using div_self (μ.mass_pos z x).ne'
  simpa [h] using μ.flow_apply z (fun _ => 1) x

/-- Orthogonal projection onto the functions of the reading. -/
theorem predict_mul (f : E → ℝ) (g : X → ℝ) :
    μ.p.expect (fun x => μ.predict z f (z x) * g (z x)) =
    μ.p.expect (fun x => f x * g (z x)) := by
  simp only [ProbDist.expect, ← mul_assoc, ← μ.flow_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← μ.flow_sum z y, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [μ.flow_symm z x y]
  by_cases h : z x = z y
  · rw [h]
  · simp [flow, h]

theorem flow_energy (f : E → ℝ) :
    energy (μ.flow z) f =
      2 * μ.p.expect (fun x => f x ^ 2 - μ.predict z f (z x) * f x) := by
  let a := fun x y => μ.flow z x y * (f x ^ 2 - f y * f x)
  have half : ∑ x, ∑ y, a x y =
      μ.p.expect (fun x => f x ^ 2 - μ.predict z f (z x) * f x) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [a, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul,
      μ.flow_sum, μ.flow_apply z f]
  rw [energy, Fintype.sum_prod_type, ← half, two_mul,
    show (∑ x, ∑ y, a x y) + (∑ x, ∑ y, a x y) =
      (∑ x, ∑ y, a x y) + (∑ y, ∑ x, a x y) from congrArg _ Finset.sum_comm,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [a]
  rw [μ.flow_symm z y x]
  ring

/-- The exact excess squared loss of any translated scalar value table. -/
theorem least_squares (f : E → ℝ) (g : X → ℝ) :
    μ.p.expect (fun x => (f x - g (z x)) ^ 2) =
      energy (μ.flow z) f / 2 +
        μ.p.expect (fun x => (μ.predict z f (z x) - g (z x)) ^ 2) := by
  rw [μ.flow_energy, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have eq := μ.predict_mul z f (μ.predict z f)
  have cross := μ.predict_mul z f g
  rw [← sub_eq_zero] at eq cross
  rw [← ProbDist.expect_sub] at eq cross
  rw [← ProbDist.expect_add, ← sub_eq_zero, ← ProbDist.expect_sub]
  calc
    _ = μ.p.expect (fun x => 2 * (μ.predict z f (z x) * g (z x) - f x * g (z x)) -
        (μ.predict z f (z x) * μ.predict z f (z x) - f x * μ.predict z f (z x))) := by
          apply ProbDist.expect_congr
          intro x
          ring
    _ = 0 := by rw [ProbDist.expect_sub, ProbDist.expect_const_mul, eq, cross]; ring

theorem predict_loss (f : E → ℝ) :
    μ.p.expect (fun x => (f x - μ.predict z f (z x)) ^ 2) = energy (μ.flow z) f / 2 := by
  simpa using μ.least_squares z f (μ.predict z f)

variable {I : Type} [Fintype I] {O : I → Type} (obs : (i : I) → E → O i) (α : Law I)

def conductance (x y : E) := ∑ i, α.p i * μ.flow (obs i) x y

theorem conductance_symm (x y : E) :
    μ.conductance obs α x y = μ.conductance obs α y x :=
  Finset.sum_congr rfl fun i _ => congrArg (α.p i * ·) (μ.flow_symm _ x y)

theorem conductance_sum (x : E) : ∑ y, μ.conductance obs α x y = μ.p x := by
  unfold conductance
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, μ.flow_sum, ← Finset.sum_mul, α.p.sum_eq_one, one_mul]

theorem conductance_support (x y : E) :
    0 < μ.conductance obs α x y ↔ Edge obs Finset.univ x y := by
  constructor
  · intro pos
    by_contra no
    have ne (i : I) : obs i y ≠ obs i x :=
      fun he => no ⟨i, Finset.mem_univ _, he.symm⟩
    simp [conductance, flow, ne] at pos
  · rintro ⟨i, _, he⟩
    apply Finset.sum_pos' (fun j _ => mul_nonneg (α.p.nonneg _) (μ.flow_nonneg _ _ _))
    refine ⟨i, Finset.mem_univ _, mul_pos (α.pos _) ?_⟩
    rw [flow, ite_eq_left he.symm]
    exact div_pos (mul_pos (μ.pos _) (μ.pos _)) (μ.mass_pos _ _)

theorem conductance_zero (f : E → ℝ) :
    energy (μ.conductance obs α) f = 0 ↔ Function.FactorsThrough f (part obs Finset.univ) :=
  energy_zero_iff obs _ (fun _ _ =>
    Finset.sum_nonneg fun i _ => mul_nonneg (α.p.nonneg i) (μ.flow_nonneg _ _ _))
    (μ.conductance_support obs α) f

theorem conductance_energy (f : E → ℝ) :
    energy (μ.conductance obs α) f / 2 =
      α.p.expect (fun i => μ.p.expect
        (fun x => (f x - μ.predict (obs i) f (obs i x)) ^ 2)) := by
  simp only [μ.predict_loss]
  simp only [energy, conductance, ProbDist.expect, Finset.sum_mul,
    ← mul_div_assoc, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [mul_assoc, Finset.mul_sum]

theorem conductance_lower (f : E → ℝ) (g : (i : I) → O i → ℝ) :
    energy (μ.conductance obs α) f / 2 ≤
      α.p.expect (fun i => μ.p.expect (fun x => (f x - g i (obs i x)) ^ 2)) := by
  rw [μ.conductance_energy]
  apply α.p.expect_mono
  intro i
  rw [μ.predict_loss, μ.least_squares (obs i) f (g i)]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ =>
    mul_nonneg (μ.p.nonneg x) (sq_nonneg _))

end Rati.Condensation.Law
