/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RadixReserve
import Rati.Condensation.MixtureReserve

/-!
# Rounding the remaining list with a uniform pointwise error
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open Consensus
open BitMoments (Small bits)
variable {J D : Type} [Fintype J] [Fintype D] [DecidableEq D] {ρ : J → Law D}
    {n k r N t b : ℕ} {w : J → ℝ} {u : ℝ}

omit [Fintype D] in
theorem round_draw (F : Frame D n k) (d : Draw (Fin n → D)) (p : 0 ≤ u)
    (a : 1 < N) (h : 6 * t ≤ b) (l : (d.size : ℝ) ≤ (N : ℝ) ^ t + 1) :
    ∃ v : d.Ω → ℝ, (∀ i, Radix N b (v i) ∧ 0 ≤ v i) ∧
      ∀ j, |u * d.eval (F.test j) - ∑ i, v i * F.test j (d.get i)| ≤
        ((N : ℝ) ^ t + 1) * tolerance N t := by
  have m : (1:ℝ) < N := by exact_mod_cast a
  have g := Nat.zero_lt_of_lt a
  choose v z e k q using fun i => Radix.down g b (mul_nonneg p (d.law.p.nonneg i))
  refine ⟨v,fun i => ⟨z i,e i⟩,fun j => ?_⟩
  simp only [Draw.eval,ProbDist.expect,comp_apply,mul_sum,← sum_sub_distrib,← mul_assoc,
    ← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1 / (N:ℝ)^b) ?_).trans ?_)
  · intro i _
    rcases F.cases j (d.get i) with t|t
    · rw [t,mul_zero,abs_zero]; positivity
    rw [t,mul_one,abs_of_nonneg (sub_nonneg.mpr (k i))]
    exact q i
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul l (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ m.le h)) (by positivity) (by positivity)

def moment (F : Frame D n k) (ρ : J → Law D) (w : J → ℝ) (i : Small k r) :=
  ∑ j, w j * ((ρ j).iid n).p.expect (F.test i.val)

theorem Budget.round (a : Budget ρ n k r N t) (F : Frame D n k)
    (g : Weights w) (h : 6 * t ≤ b) :
    ∃ (d : Draw (Fin n → D)) (v : d.Ω → ℝ),
      (∀ i, Radix N b (v i) ∧ 0 ≤ v i) ∧ ∀ i : Small k r,
      |moment F ρ w i - ((∑ s : Small k r, reserve N t * F.test i.val (F.decode (bits s.val))) +
        ∑ j, v j * F.test i.val (d.get j))| ≤
          ((N : ℝ) ^ t + 1) * tolerance N t := by
  obtain ⟨C,c,l,e⟩ := a.cost
  have x : (1:ℝ) < N := by exact_mod_cast a.base
  have m := a.count
  have y : 0 ≤ reserve N t := by unfold reserve; positivity
  obtain ⟨d,j,z⟩ := mixture_reserve ρ g _ F.test_degree c l y (fits a.base (by positivity) m e)
    (fun s : Small k r => F.decode (bits s.val))
  have q : reserve N t * Fintype.card (Small k r) ≤ 1 := by
    simpa only [mul_one] using fits a.base (by positivity) m (one_le_pow₀ x.le (n := t))
  have B : (d.size : ℝ) ≤ (N:ℝ)^t + 1 :=
    (Nat.cast_le.mpr j).trans (by rw [Nat.cast_add,Nat.cast_one]; exact add_le_add_left m _)
  obtain ⟨v,f,u⟩ := round_draw F d (sub_nonneg.mpr q) a.base h B
  refine ⟨d,v,f,fun i => ?_⟩
  rw [moment,← mul_sum,z,add_sub_add_left_eq_sub]
  exact u _

end Rati.Condensation.Law.Marginal.Table
