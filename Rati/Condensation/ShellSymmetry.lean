/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ShellBalance
import Rati.Condensation.HistogramPosterior

/-!
# A single aggregate count determines every named marginal

The density depends only on the two counts. The law of the
positions is therefore invariant under simultaneous permutations.
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set Rati.Learning

open Marginal

variable {n m : ℕ} {γ q R : ℝ} {ρ ν : Law Bool} {d : ℕ → ℕ → ℝ}
variable {i : Fin n}

theorem active_perm (x : Fin n → Bool) (σ : Shuffle n) :
    (active (x ∘ σ)).card = (active x).card := by
  apply Nat.cast_injective (R := ℝ)
  rw [active_sum,active_sum]
  exact Equiv.sum_comp σ (fun i => if x i then (1:ℝ) else 0)

theorem count_perm (z x : Fin n → Bool) (σ : Shuffle n) :
    count (active (z ∘ σ)) (x ∘ σ) = count (active z) x := by
  apply Nat.cast_injective (R := ℝ)
  rw [count_sum,count_sum]
  simpa only [active,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply] using
    Equiv.sum_comp σ (fun i => if z i ∧ x i then (1:ℝ) else 0)

theorem weights_perm (d : ℕ → ℕ → ℝ) (z x : Fin n → Bool) (σ : Shuffle n) :
    weights d (z ∘ σ) (x ∘ σ) = weights d z x := by
  rw [weights,active_perm,count_perm]
  rfl

def success (ρ ν : Law Bool) (d : ℕ → ℕ → ℝ) (i : Fin n) :=
  (ρ.iid n).p.expect (fun z => (ν.iid n).p.expect (fun x =>
    weights d z x * if z i ∧ x i then (1:ℝ) else 0))

theorem success_perm (ρ ν : Law Bool) (d : ℕ → ℕ → ℝ) (i j : Fin n) :
    success ρ ν d i = success ρ ν d j := by
  let σ := Equiv.swap i j
  have h : σ i = j := Equiv.swap_apply_left i j
  unfold success
  refine ((ρ.iid_perm σ).expect _).symm.trans ((ρ.iid n).p.expect_congr fun z => ?_)
  refine ((ν.iid_perm σ).expect _).symm.trans ((ν.iid n).p.expect_congr fun x => ?_)
  simp only [Function.comp_apply,h,weights_perm]

theorem success_sum (ρ ν : Law Bool) (d : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, success ρ ν d i) = reward ρ ν n d := by
  simp only [reward,success,count_sum,active,Finset.mem_filter,Finset.mem_univ,
    true_and,Finset.mul_sum,expect_partial]

theorem success_eq (g : reward ρ ν n d = n * (ρ.p true * q)) (i : Fin n) :
    success ρ ν d i = ρ.p true * q := by
  have h : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  apply mul_left_cancel₀ h.ne'
  rw [← g,← success_sum]
  simp only [fun j : Fin n => success_perm ρ ν d j i,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Rati.Condensation.Law.Shell
