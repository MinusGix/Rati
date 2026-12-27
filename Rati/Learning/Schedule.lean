/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.BalancedChoice

/-!
# Fixed schedules for one common task
-/

noncomputable section
namespace Rati.Learning.Choice

open Set

variable {I : Type*} [Fintype I] [DecidableEq I] {n k : ℕ} [NeZero n]
  {S : Set I} {T : Set (I → ℝ)} {x y : I} {a b ε : ℝ}

/-- The observer knows the schedule. Evaluate one common task by
averaging the optimized payoffs on the individual rounds. -/
def frequency (s : Fin n → I) : ProbDist I ℝ := ProbDist.uniform.map s

theorem average (s : Fin n → I) (u : I → ℝ) :
    (frequency s).expect u = (∑ j, u (s j)) / n := by
  rw [frequency,ProbDist.expect_map,ProbDist.expect]
  simp only [ProbDist.uniform_apply,Fintype.card_fin,← Finset.mul_sum,div_eq_inv_mul]

theorem frequency_apply (s : Fin n → I) (i : I) :
    frequency s i = ((Finset.univ.filter fun j => s j = i).card : ℝ) / n := by
  simp only [frequency,ProbDist.map_apply,ProbDist.uniform_apply,Fintype.card_fin,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem fraction_mem (r : k ≤ n) : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity,(div_le_one (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n)).mpr
    (by exact_mod_cast r)⟩

theorem realize (x y : I) (r : k ≤ n) :
    ∃ s : Fin n → I, frequency s = draw x y ((k : ℝ)/n) (fraction_mem r) := by
  obtain ⟨F,_,c⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa using r)
  refine ⟨fun j => if j ∈ F then y else x,?_⟩
  ext i
  have d : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [frequency,ProbDist.map_apply,ProbDist.uniform_apply,Fintype.card_fin,
    draw,ProbDist.mix_apply,ProbDist.dirac_apply]
  simp_rw [apply_ite (fun v => if v = i then (n : ℝ)⁻¹ else 0)]
  rw [Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.univ_inter,
    show Finset.univ.filter (fun j => j ∉ F) = Fᶜ by ext; simp]
  rw [Finset.sum_const,Finset.sum_const,Finset.card_compl,Fintype.card_fin,c]
  simp only [nsmul_eq_mul,Nat.cast_sub r,@eq_comm _ x i,@eq_comm _ y i]
  split_ifs <;> field_simp <;> ring

namespace Pair

variable (g : Pair S T x y a b)
include g

/-- A deterministic schedule has the same sharp two lower bounds
as a lottery, with the extra constraint of an integer count. -/
theorem schedule_iff :
    (∃ s : Fin n → I, Guarantees S T (frequency s) ε) ↔
    ∃ k : ℕ, k ≤ n ∧ (1-(k : ℝ)/n)*a ≤ ε ∧ k/(n : ℝ)*b ≤ ε := by
  constructor
  · rintro ⟨s,e⟩
    have v := g.lower e
    rw [frequency_apply] at v
    exact ⟨_,by simpa using Finset.card_filter_le Finset.univ (fun j => s j = y),v⟩
  rintro ⟨k,r,d⟩
  obtain ⟨s,e⟩ := realize x y r
  exact ⟨s,e.symm ▸ (g.draw_iff _ (fraction_mem r)).mpr d⟩

end Pair

end Rati.Learning.Choice
