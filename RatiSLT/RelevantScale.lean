/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PolynomialMenu

/-! # Relevant degrees and their individual costs

An action-independent term can be arbitrarily large. Every nonzero
coefficient difference between essential actions yields its own
lower bound on the polynomial menu scale.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Asymptotics Rati.Math
local instance : Nonempty Population := ⟨neutral⟩
variable {B : Type*} [Fintype B] [Nonempty B] {t : ℝ}
variable {d : ℕ} {v : B → Polynomial ℝ} {V : ℕ → B → Polynomial ℝ}
variable {j k : ℕ}

theorem Schedule.orderScale_zero (S : Schedule) (k : ℕ) : S.orderScale k 0 = 1 := by
  simp [orderScale, orderBudget, noiseScale]

theorem Schedule.orderScale_hidden (S : Schedule) (hm : ∀ i, S.m i < width k) (n : ℕ) :
    S.orderScale k n = 1 := by
  simp [orderScale, orderBudget, pooledWeight, (hm _).not_ge, noiseScale]

theorem Schedule.orderScale_mono (S : Schedule) (hj : j ≤ k)
    (hw : ∀ i, width k ≤ S.m i → width j ≤ S.m i) (n : ℕ) :
    S.orderScale j n ≤ S.orderScale k n := by
  apply noiseScale_antitone (S.orderBudget_nonneg _ _)
  apply Finset.sum_le_sum
  intro i _
  by_cases hm : width k ≤ S.m i
  · rw [pooledWeight, pooledWeight, ite_eq_left hm, ite_eq_left (hw i hm)]
    have h0 : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (le_min zero_le_one h0) (min_le_left _ _) hj) (by positivity)
  rw [pooledWeight, ite_eq_right hm]
  exact pooledWeight_nonneg _ _ _ _

omit [Fintype B] [Nonempty B] in
theorem menuDegree_iff : MenuDegree v d ↔ ∀ k, RelevantDegree v k → k ≤ d := by
  constructor
  · rintro h k ⟨_, a, ha, b, hb, hn⟩
    exact (Polynomial.le_natDegree_of_ne_zero (show (v a - v b).coeff k ≠ 0 by
      rwa [Polynomial.coeff_sub, sub_ne_zero])).trans (h a ha b hb)
  intro h a ha b hb
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [Polynomial.coeff_sub, sub_eq_zero]
  exact by_contra fun hn => hk.not_ge (h _ ⟨(Nat.zero_le _).trans_lt hk, a, ha, b, hb, hn⟩)

theorem RelevantDegree.lower (h : RelevantDegree v k) (hk : k ≤ d) :
    ∃ c > (0 : ℝ), ∀ (S : Schedule) n, c * S.orderScale k n ≤ S.polynomialMenu d n v := by
  obtain ⟨hp, a, ha, b, hb, hn⟩ := h
  have he : (v a - v b).coeff k ≠ 0 := by rwa [Polynomial.coeff_sub, sub_ne_zero]
  refine ⟨|(v a - v b).coeff k|, abs_pos.mpr he, fun S n => ?_⟩
  unfold Schedule.polynomialMenu
  apply le_trans _ (le_finMax _ (a, b))
  dsimp only
  rw [ite_eq_left (And.intro ha hb), Schedule.polynomialScale]
  let i : Fin d := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := Nat.sub_add_cancel hp
  apply le_trans _ (Finset.single_le_sum
    (fun _ _ => mul_nonneg (abs_nonneg _) (S.orderScale_pos _ _).le) (Finset.mem_univ i))
  rw [hi]

end Rati.SLT.DiscountProbe.FreshPanel
