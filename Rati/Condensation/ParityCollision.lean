/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRareEvent

/-!
# Two charges on a product space

On a collision, let each reader charge zero or one. A genuinely mixed
assignment must produce variation within rows or columns, or points
where both readers make the same decision.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning

variable {I J : Type} [Fintype I] [Fintype J] (μ : ProbDist I ℝ) (ν : ProbDist J ℝ)

theorem mean_comm (f : I → J → ℝ) :
    μ.expect (fun i => ν.expect (f i)) = ν.expect (fun j => μ.expect (fun i => f i j)) := by
  simp only [ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

/-- Along any path from one to zero there is a downward step. -/
private theorem path {a b c d e : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1) :
    a * (1-e) ≤ a * (1-b) + b*c + (1-c)*d + (1-d)*(1-e) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num

variable (f : I → J → ℝ) (g : J → I → ℝ)

/-- Compare opposite corners of a random rectangle. The two intermediate
decisions at the shared corner account for the double charge. -/
theorem collision_path (hf : ∀ i j, f i j = 0 ∨ f i j = 1)
    (hg : ∀ j i, g j i = 0 ∨ g j i = 1) :
    let a := μ.expect (fun i => ν.expect (f i))
    a * (1-a) ≤
      μ.expect (fun i => ν.expect (f i) * (1-ν.expect (f i))) +
      ν.expect (fun j => μ.expect (g j) * (1-μ.expect (g j))) +
      μ.expect (fun i => ν.expect (fun j => f i j * g j i)) +
      μ.expect (fun i => ν.expect (fun j => (1-f i j)*(1-g j i))) := by
  have step (i : I) (j : J) (k : I) (l : J) :=
    path (hf i l) (hf i j) (hg j i) (hg j k) (hf k j)
  have s := μ.expect_mono (fun i => ν.expect_mono (fun j => μ.expect_mono
    (fun k => ν.expect_mono (fun l => step i j k l))))
  simp only [ProbDist.expect_add,ProbDist.expect_const,ProbDist.expect_sub,
    ProbDist.expect_const_mul,ProbDist.expect_mul_const] at s
  rw [← mean_comm μ ν f,
    ← mean_comm μ ν (fun i j => (1-g j i)*(1-f i j)),
    mean_comm μ ν (fun i j => (1-g j i)*μ.expect (g j))] at s
  simp only [ProbDist.expect_mul_const,ProbDist.expect_sub,ProbDist.expect_const] at s
  simp_rw [mul_comm (1-g _ _) (1-f _ _),mul_comm (1-μ.expect (g _)) (μ.expect (g _))] at s
  linarith only [s]

theorem collision_total :
    μ.expect (fun i => ν.expect (f i)) + ν.expect (fun j => μ.expect (g j)) =
      1 + μ.expect (fun i => ν.expect (fun j => f i j * g j i)) -
        μ.expect (fun i => ν.expect (fun j => (1-f i j)*(1-g j i))) := by
  have h (i j) : (1-f i j)*(1-g j i) = 1 + f i j * g j i - (f i j + g j i) := by ring
  rw [mean_comm ν μ g]
  simp only [h,ProbDist.expect_sub,ProbDist.expect_const,ProbDist.expect_add]
  ring

/-- Pick the cheaper direction. Its charge is controlled by twice the
sum of the variances plus the two types of agreement. -/
theorem collision_balance (hf : ∀ i j, f i j = 0 ∨ f i j = 1)
    (hg : ∀ j i, g j i = 0 ∨ g j i = 1)
    (le : μ.expect (fun i => ν.expect (f i)) ≤ ν.expect (fun j => μ.expect (g j))) :
    μ.expect (fun i => ν.expect (f i)) ≤
      2 * (μ.expect (fun i => ν.expect (f i) * (1-ν.expect (f i))) +
        ν.expect (fun j => μ.expect (g j) * (1-μ.expect (g j)))) +
      3 * μ.expect (fun i => ν.expect (fun j => f i j * g j i)) +
      2 * μ.expect (fun i => ν.expect (fun j => (1-f i j)*(1-g j i))) := by
  let a := μ.expect (fun i => ν.expect (f i))
  let u := μ.expect (fun i => ν.expect (fun j => f i j * g j i))
  have l (i j) : f i j ∈ Icc (0:ℝ) 1 := by rcases hf i j with e | e <;> simp [e]
  have r (j i) : g j i ∈ Icc (0:ℝ) 1 := by rcases hg j i with e | e <;> simp [e]
  have pos : 0 ≤ a := mean_nonneg _ (fun i => mean_nonneg _ (fun j => (l i j).1))
  have hi : a ≤ 1 := by
    have h := μ.expect_mono (fun i => ν.expect_mono (fun j => (l i j).2))
    simpa only [ProbDist.expect_const] using h
  have up : 0 ≤ u := mean_nonneg _ (fun i => mean_nonneg _ (fun j =>
    mul_nonneg (l i j).1 (r j i).1))
  have z := mean_nonneg μ (fun i => mean_nonneg ν (fun j =>
    mul_nonneg (sub_nonneg.mpr (l i j).2) (sub_nonneg.mpr (r j i).2)))
  have low : 2*a ≤ 1+u := by linarith only [z,le,collision_total μ ν f g]
  have k : a ≤ 2*a*(1-a) + u := by
    linarith only [mul_le_mul_of_nonneg_left low pos,mul_le_of_le_one_left up hi]
  linarith only [k,collision_path μ ν f g hf hg]

end Rati.Condensation.NoisyParity.Masks.Weak
