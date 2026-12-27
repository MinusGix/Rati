/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Schedule

/-!
# Rounding an optimal public draw to a fixed schedule
-/

noncomputable section
namespace Rati.Learning.Choice

open Set

/-- Sharp guarantee for k uses of the second rule in n rounds,
with all remaining rounds assigned to the first. -/
def bound (a b : ℝ) (n k : ℕ) := max ((1-(k : ℝ)/n)*a) (k/(n : ℝ)*b)

/-- The optimal count uses n+1 even though there are n rounds. -/
def count (a b : ℝ) (n : ℕ) := ⌊((n : ℝ) + 1) * share a b⌋₊

def rounded (a b : ℝ) (n : ℕ) := bound a b n (count a b n)

namespace Pair
variable {I : Type*} {S : Set I} {T : Set (I → ℝ)} {x y : I} {a b : ℝ}
  (g : Pair S T x y a b) (n : ℕ)

include g

theorem count_le : count a b n ≤ n := by
  have z := g.share_mem
  apply Nat.le_of_lt_succ
  rw [count,Nat.floor_lt (mul_nonneg (by positivity) z.1.le),Nat.cast_succ]
  exact mul_lt_of_lt_one_right (by positivity) z.2

theorem count_bounds :
    count a b n ≤ ((n : ℝ) + 1) * share a b ∧
    ((n : ℝ) + 1) * share a b ≤ count a b n + (1 : ℝ) :=
  ⟨Nat.floor_le (mul_nonneg (by positivity) g.share_mem.1.le),(Nat.lt_floor_add_one _).le⟩

variable [NeZero n]

theorem bound_le (k : ℕ) :
    bound a b n k ≤ (1+1/(n : ℝ))*risk a b ↔
      k ≤ ((n : ℝ) + 1) * share a b ∧ ((n : ℝ) + 1) * share a b ≤ k+1 := by
  have p : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  rw [bound,max_le_iff,and_comm]
  apply and_congr
  · rw [← g.balance.2,← mul_assoc,mul_le_mul_iff_left₀ g.posY,div_le_iff₀ p]
    field_simp
  rw [← g.balance.1,← mul_assoc,mul_le_mul_iff_left₀ g.posX]
  field_simp
  constructor <;> intro v <;> linarith only [v]

theorem bound_ge (k : ℕ) (h : ((n : ℝ) + 1) * share a b ≤ k ∨
    (k : ℝ) + 1 ≤ ((n : ℝ) + 1) * share a b) :
    (1+1/(n : ℝ))*risk a b ≤ bound a b n k := by
  have p : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  rcases h with h|h
  · apply le_trans _ (le_max_right _ _)
    rw [← g.balance.2,← mul_assoc,mul_le_mul_iff_left₀ g.posY]
    field_simp
    linarith only [h]
  apply le_trans _ (le_max_left _ _)
  rw [← g.balance.1,← mul_assoc,mul_le_mul_iff_left₀ g.posX]
  field_simp
  linarith only [h]

/-- At most 1/n relative excess over the ideal public lottery. -/
theorem rounded_le : rounded a b n ≤ (1+1/(n : ℝ))*risk a b :=
  (g.bound_le n _).mpr (g.count_bounds n)

theorem optimal (k : ℕ) : rounded a b n ≤ bound a b n k := by
  have l := g.count_bounds n
  rcases lt_trichotomy k (count a b n) with h|h|h
  · have d : (k : ℝ) + 1 ≤ count a b n := by exact_mod_cast h
    exact (g.rounded_le n).trans (g.bound_ge n k (.inr (d.trans l.1)))
  · rw [h,rounded]
  have d : (count a b n : ℝ) + 1 ≤ k := by exact_mod_cast h
  exact (g.rounded_le n).trans (g.bound_ge n k (.inl (l.2.trans d)))

/-- A second count ties exactly when (n+1) times the optimal share
is an integer. The two choices then differ by one. -/
theorem optimal_iff (k : ℕ) :
    bound a b n k = rounded a b n ↔
      k ≤ ((n : ℝ) + 1) * share a b ∧ ((n : ℝ) + 1) * share a b ≤ k+1 := by
  refine ⟨fun h => (g.bound_le n k).mp (h.trans_le (g.rounded_le n)),fun v => ?_⟩
  refine le_antisymm ?_ (g.optimal n k)
  rcases lt_trichotomy k (count a b n) with h|h|h
  · have d : (k : ℝ) + 1 ≤ count a b n := by exact_mod_cast h
    exact ((g.bound_le n k).mpr v).trans (g.bound_ge n _ (.inl (v.2.trans d)))
  · rw [h,rounded]
  have d : (count a b n : ℝ) + 1 ≤ k := by exact_mod_cast h
  exact ((g.bound_le n k).mpr v).trans (g.bound_ge n _ (.inr (d.trans v.1)))

variable [Fintype I] [DecidableEq I]

theorem schedule_minimax :
    IsLeast {ε | ∃ s : Fin n → I, Guarantees S T (frequency s) ε} (rounded a b n) := by
  refine ⟨(g.schedule_iff (n := n)).mpr ⟨_,g.count_le n,le_max_left _ _,le_max_right _ _⟩,?_⟩
  intro ε h
  obtain ⟨k,_,l,r⟩ := (g.schedule_iff (n := n)).mp h
  exact (g.optimal n k).trans (max_le l r)

omit [Fintype I] [DecidableEq I] [NeZero n] in
theorem risk_le : risk a b ≤ rounded a b n := by
  rcases le_total ((count a b n : ℝ) / n) (share a b) with h|h
  · rw [← g.balance.1]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left h _) g.posX.le).trans (le_max_left _ _)
  rw [← g.balance.2]
  exact (mul_le_mul_of_nonneg_right h g.posY.le).trans (le_max_right _ _)

omit [Fintype I] [DecidableEq I] in
/-- The ideal guarantee is attainable exactly for integral counts. -/
theorem exact_iff : rounded a b n = risk a b ↔ ∃ k : ℕ, k = (n : ℝ) * share a b := by
  have p : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  constructor
  · intro h
    have v := max_le_iff.mp (show bound a b n (count a b n) ≤ risk a b from h.le)
    have x := le_of_mul_le_mul_right (v.1.trans_eq g.balance.1.symm) g.posX
    have y := le_of_mul_le_mul_right (v.2.trans_eq g.balance.2.symm) g.posY
    refine ⟨count a b n,?_⟩
    rw [mul_comm,← div_eq_iff p.ne']
    exact y.antisymm (by linarith only [x])
  rintro ⟨k,e⟩
  refine le_antisymm ((g.optimal n k).trans ?_) (g.risk_le n)
  rw [bound,e,mul_div_cancel_left₀ _ p.ne',g.balance.1,g.balance.2,max_self]

omit [Fintype I] [DecidableEq I] in
/-- Using the second rule even once helps precisely above b/a rounds. -/
theorem improves_iff : rounded a b n < a ↔ b < (n : ℝ) * a := by
  have p : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have z : bound a b n 0 = a := by
    simp [bound,max_eq_left g.posX.le]
  have e := g.optimal n 0
  have f := g.optimal_iff n 0
  rw [z] at e f
  rw [lt_iff_le_and_ne,and_iff_right e,ne_comm,ne_eq,f]
  have u : 0 ≤ ((n : ℝ) + 1) * share a b := mul_nonneg (by positivity) g.share_mem.1.le
  rw [Nat.cast_zero,zero_add,and_iff_right u,not_le,share,← mul_div_assoc,
    lt_div_iff₀ (add_pos g.posX g.posY)]
  constructor <;> intro h <;> linarith only [h]

end Pair

end Rati.Learning.Choice
