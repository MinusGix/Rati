/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.NoisyParity
import Rati.Condensation.Translation

/-! # Exact predictive risk, entropy and value of noisy parity -/

noncomputable section
namespace Rati.Condensation.NoisyParity.Noise
open Rati.Learning
variable (n : Noise)

theorem posterior (a : Report) (b : Bool) :
    n.law.posterior left Prod.snd a b = if b = bit a then 1 - n.p else n.p := by
  rw [Law.posterior, n.right_mass]
  rcases a with ⟨i,j⟩
  cases i <;> cases j <;> cases b <;>
    norm_num [Law.mass, law, weight, left, right, bit, Fintype.sum_prod_type, Fintype.sum_bool] <;>
    ring

theorem expect_flip (a b : ℝ) :
    n.law.p.expect (fun w => if left w = right w then a else b) =
      (1 - n.p) * a + n.p * b := by
  norm_num [ProbDist.expect, law, weight, left, right, bit, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

def binaryEntropy := -(1 - n.p) * Real.log (1 - n.p) - n.p * Real.log n.p

theorem entropy : n.law.given left Prod.snd = n.binaryEntropy := by
  rw [Law.given_log]
  calc
    _ = n.law.p.expect (fun w => if left w = right w then -Real.log (1 - n.p)
        else -Real.log n.p) := by
      apply ProbDist.expect_congr
      intro w
      rw [n.posterior]
      unfold right
      split <;> rfl
    _ = _ := by rw [expect_flip, binaryEntropy]; ring

theorem disagreement : n.law.disagreement left Prod.snd = 2 * n.p * (1 - n.p) := by
  simp only [Law.disagreement, n.posterior]
  rw [show (fun w : World => if left w = bit w.2 then 1 - n.p else n.p) =
    (fun w => if left w = right w then 1 - n.p else n.p) from rfl, expect_flip]
  ring

theorem bit_error : n.law.error left Prod.snd bit = n.p := by
  rw [Law.error_eq]
  simp [n.posterior]

/-- Optimal even among rules that see both raw bits of the second report. -/
theorem optimal (d : Report → Bool) : n.p ≤ n.law.error left Prod.snd d := by
  rw [← n.bit_error, Law.error_eq, Law.error_eq]
  apply sub_le_sub_left
  apply ProbDist.expect_mono
  intro w
  simp only [n.posterior, ↓reduceIte]
  split <;> linarith [n.small]

theorem translate {D : Type} (u : Bool → D → ℝ) (best : Bool → D)
    {R : ℝ} (hr : 0 ≤ R) (width : ∀ a i j, u a i - u a j ≤ R) :
    n.law.regret left Prod.snd bit u best ≤ R * n.p := by
  simpa [n.bit_error] using
    n.law.regret_le left Prod.snd n.law bit u best hr (c := 1) (by simp) width

/-- The unit reward for restoring the original parity attains the bound. -/
def reward (b a : Bool) : ℝ := if b = a then 1 else 0

theorem restoration (d : Report → Bool) :
    n.law.regret left Prod.snd d reward id = n.law.error left Prod.snd d := by
  apply ProbDist.expect_congr
  intro x
  by_cases h : left x = d x.2 <;> simp [reward, h]

theorem flipped_failure (w : World) (flip : left w ≠ right w) :
    reward (left w) (left w) - reward (left w) (bit w.2) = 1 := by
  simp [reward, ← show right w = bit w.2 from rfl, flip]

end Rati.Condensation.NoisyParity.Noise
