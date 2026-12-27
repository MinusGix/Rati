/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentReserve
import Rati.Condensation.BitMonomials

/-!
# Rounding a short list and leaving room for the exact correction
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset
namespace BitMoments

variable {n r b t : ℕ} {u z : ℝ}

/-- Both the number of low moments and the cost of concentrating a
degree-r test are bounded by a common power of two. -/
structure Budget (σ : Law Bool) (n r t : ℕ) : Prop where
  pos : 0 < t
  order : r ≤ t
  count : (Fintype.card (Small n r) : ℝ) ≤ 2 ^ t
  cost : ∃ C : ℝ, 0 ≤ C ∧ (∀ a, 1 ≤ C * σ.p a) ∧ degreeCost r n C ≤ 2 ^ t

def reserve (t : ℕ) : ℝ := 1 / 2 ^ (2*t)

theorem reserve_grid (h : 6 * t ≤ b) : OnGrid b (reserve t) :=
  (OnGrid.unit _).mono (by omega)

theorem fits (m : 0 ≤ u) (l : u ≤ 2 ^ t) (a : z ≤ 2 ^ t) :
    reserve t * u * z ≤ 1 := by
  have w := mul_le_mul_of_nonneg_left l (show 0 ≤ reserve t by unfold reserve; positivity)
  refine le_trans (mul_le_mul_of_nonneg_left a (by unfold reserve; positivity)) ?_
  refine (mul_le_mul_of_nonneg_right w (by positivity : 0 ≤ (2:ℝ)^t)).trans_eq ?_
  rw [reserve,mul_assoc,← pow_add,← two_mul,one_div,inv_mul_cancel₀ (by positivity)]

theorem correction_fits (h : 0 < t) :
    (2:ℝ)^t * (1 / 2 ^ (6 * t) + (2 ^ t + 1) * (1 / 2 ^ (6 * t))) ≤ reserve t := by
  have v : 2 ≤ (2:ℝ)^t := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  have e : (2:ℝ)^t * ((2 ^ t+2) * (1 / 2 ^ (6 * t))) ≤
      2 ^ t * ((2 ^ t+2 ^ t) * (1 / 2 ^ (6 * t))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
      (by positivity)
  refine (le_of_eq (by ring)).trans (e.trans ?_)
  rw [reserve,← two_mul,← mul_assoc,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_succ',← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem rounded_list (d : Draw (Fin n → Bool)) (p : 0 ≤ u) (h : 6 * t ≤ b)
    (k : (d.size : ℝ) ≤ 2 ^ t + 1) :
    ∃ v : d.Ω → ℝ, (∀ i, OnGrid b (v i) ∧ 0 ≤ v i) ∧
      ∀ a : Finset (Fin n), |u * d.eval (allOn a) - ∑ i, v i * allOn a (d.get i)| ≤
        (2 ^ t + 1) * (1 / 2 ^ (6 * t)) := by
  choose v g e l w using fun i => OnGrid.down b (mul_nonneg p (d.law.p.nonneg i))
  refine ⟨v,fun i => ⟨g i,e i⟩,fun a => ?_⟩
  simp only [Draw.eval,ProbDist.expect,comp_apply,mul_sum,← sum_sub_distrib,← mul_assoc,
    ← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1:ℝ)/2^b) ?_).trans ?_)
  · intro i _
    rcases allOn_cases a (d.get i) with z|z
    · rw [z,mul_zero,abs_zero]; positivity
    rw [z,mul_one,abs_of_nonneg (sub_nonneg.mpr (l i))]
    exact w i
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul k (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)) (by positivity) (by positivity)

theorem Budget.round {σ : Law Bool} (u : Budget σ n r t) (h : 6 * t ≤ b) :
    ∃ (d : Draw (Fin n → Bool)) (v : d.Ω → ℝ),
      (∀ i, OnGrid b (v i) ∧ 0 ≤ v i) ∧ ∀ a : Small n r,
      |σ.p true ^ a.val.card - ((∑ s : Small n r, reserve t * allOn a.val (bits s.val)) +
        ∑ i, v i * allOn a.val (d.get i))| ≤ (2 ^ t + 1) * (1 / 2 ^ (6 * t)) := by
  obtain ⟨C,c,l,e⟩ := u.cost
  have m := u.count
  have w : 0 ≤ reserve t := by unfold reserve; positivity
  let f (a : Small n r) := allOn a.val
  have k (a) : Degree r (f a) := .term (size a) (allOn_uses _)
  obtain ⟨d,j,z⟩ := moment_reserve σ f k c l w (fits (by positivity) m e)
    (fun s : Small n r => bits s.val)
  have q : reserve t * Fintype.card (Small n r) ≤ 1 := by
    simpa using fits (by positivity) m (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := t))
  have x : (d.size : ℝ) ≤ 2 ^ t + 1 :=
    (Nat.cast_le.mpr j).trans (by rw [Nat.cast_add,Nat.cast_one]; exact add_le_add_left m _)
  obtain ⟨v,g,b⟩ := rounded_list d (sub_nonneg.mpr q) h x
  refine ⟨d,v,g,fun a => ?_⟩
  rw [← allOn_mean,← mul_sum,z,add_sub_add_left_eq_sub]
  exact b _

end BitMoments

end Rati.Condensation.Law.Marginal
