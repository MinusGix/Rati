/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ShellMean

/-!
# Hit the desired frequency exactly

Dilute the selected layers with fair independent letters.
The mixture probability is the same for every active set.
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set Rati.Learning

open Marginal

variable {n m : ℕ} {γ q R : ℝ} {ρ ν : Law Bool} {d : ℕ → ℕ → ℝ}

theorem count_mean (f : ∀ x, ν.p x = 1 / 2) (A : Finset (Fin n)) :
    (ν.iid n).p.expect (fun x => (count A x : ℝ)) = A.card * (1/2 : ℝ) := by
  have t (i : Fin n) : (ν.iid n).p.expect
      (fun x => if i ∈ A ∧ x i then (1:ℝ) else 0) = if i ∈ A then (1/2:ℝ) else 0 := by
    rw [← tensor_const,expect_letter (fun _ => ν) i (fun y => if i ∈ A ∧ y then (1:ℝ) else 0)]
    by_cases e : i ∈ A <;> simp [ProbDist.expect,e,f]
  simp only [count_sum,expect_partial,t]
  rw [← Finset.sum_filter]
  simp

def thin (d : ℕ → ℕ → ℝ) (t : ℝ) (m k : ℕ) := (1-t) + t * d m k

theorem Bounded.thin {t : ℝ} (l : Bounded ν n R d) (h : 1 ≤ R) (e : t ∈ Icc (0 : ℝ) 1) :
    Bounded ν n R (Shell.thin d t) := by
  constructor
  · intro m j k
    unfold Shell.thin
    obtain ⟨y,z⟩ := l.mem m j k
    exact ⟨add_nonneg (sub_nonneg.mpr e.2) (mul_nonneg e.1 y),by
      linarith only [mul_le_mul_of_nonneg_left z e.1,
        mul_le_mul_of_nonneg_left h (sub_nonneg.mpr e.2)]⟩
  intro z
  have v := l.normalized z
  unfold weights at v ⊢
  simp only [Shell.thin,ProbDist.expect_add,ProbDist.expect_const,ProbDist.expect_const_mul,v]
  ring

theorem reward_thin (ρ : Law Bool) (d : ℕ → ℕ → ℝ) (n : ℕ) (f : ∀ x, ν.p x = 1 / 2) (t : ℝ) :
    reward ρ ν n (thin d t) =
      (1-t) * (n * ρ.p true * (1/2)) + t * reward ρ ν n d := by
  simp only [reward,weights,thin,add_mul,mul_assoc t,ProbDist.expect_add,
    ProbDist.expect_const_mul,count_mean f,ProbDist.expect_mul_const,active_mean]

theorem exists_weights (a : Parameters (ρ.p true) q) (b : Ready (ρ.p true) q n)
    (y : 1 / 2 < q) (f : ∀ x, ν.p x = 1 / 2) :
    ∃ d, Bounded ν n (budget (ρ.p true) q n) d ∧ reward ρ ν n d = n * (ρ.p true * q) := by
  let u := (n:ℝ) * ρ.p true * (1/2)
  let v := (n:ℝ) * (ρ.p true * q)
  let d := selected (ρ.p true) q n
  have h : u < v := by
    unfold u v
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_left y (mul_pos (Nat.cast_pos.mpr b.pos) (ρ.pos true))
  have m : v ≤ reward ρ ν n d := selected_reward a b f
  have s := sub_pos.mpr (h.trans_le m)
  let t := (v - u) / (reward ρ ν n d - u)
  have k : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr h.le) s.le,(div_le_one s).mpr (sub_le_sub m le_rfl)⟩
  refine ⟨thin d t,(selected_bound a b f).thin (budget_one a b.pos) k,?_⟩
  rw [reward_thin ρ d n f t]
  have z : t * (reward ρ ν n d - u) = v - u := div_mul_cancel₀ _ s.ne'
  change (1-t) * u + t * reward ρ ν n d = v
  linarith only [z]

end Rati.Condensation.Law.Shell
