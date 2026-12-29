/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelReduction

/-!
# Why a check on amplified identities is necessary

One claim pays the world coordinate, the other pays zero.
The permitted rows are (t, 1/t), for t at least one. Every
finite set of fixed unit-spread portfolios passes at any positive
tolerance, even though a continuous trader earns one unit daily.
-/

namespace LogicalAmplificationExamples

open Rati.LogicalInduction

open Universal Compact.Panel

def pay (w : ℚ) (j : Bool) : ℚ := if j then w else 0

def worlds : WorldStream ℚ := .const Set.univ

def row (t : ℚ) (j : Bool) := if j then t else t⁻¹

def rows (_ : ℕ) := {p | ∃ t : ℚ, 1 ≤ t ∧ p = row t}

#guard (List.map (fun t : ℚ => row t true * row t false) [1, 7, 1000]) == [1, 1, 1]

theorem amount (p : Bool → ℚ) (q : Portfolio Bool ℚ) :
    value p q = q true * p true + q false * p false := by
  rw [value, Finsupp.sum_of_support_subset q (Finset.subset_univ _)
    (fun j a => a * p j) (fun _ _ => zero_mul _), Fintype.sum_bool]

theorem live (n : ℕ) : (worlds.atDay n).Nonempty := ⟨0, trivial⟩

theorem fixed {q : Portfolio Bool ℚ} {b : ℚ}
    (low : ∀ w : ℚ, b ≤ value (pay w) q) : q true = 0 := by
  by_contra ne
  have h := low ((b - 1) / q true)
  simp [amount, pay, mul_div_cancel₀ _ ne] at h
  norm_num at h

theorem contracts : Contracts worlds pay := by
  refine ⟨0, 0, fun _ _ q wide w _ z _ => ?_⟩
  have zero := fixed (q := q) (b := value (pay 0) q - 1)
    (fun v => sub_le_comm.mp (wide 0 trivial v trivial))
  simp [amount, pay, zero]

theorem reference : IsLogicalInductorStream worlds pay Set.univ (fun _ => pay 0) := by
  apply li_of_centered (K := 1)
  intro q risk w _
  simp only [profit_value, amount, pay, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero,
    sub_zero] at risk ⊢
  have zero := fixed (q := q) (b := -1) (fun v => by simpa [amount, pay] using risk v trivial)
  simp [zero]

theorem passes (n : ℕ) {a : ℚ} (pos : 0 < a) :
    Test (worlds.atDay n) pay (pay 0) (rows n) a := by
  intro F
  let b := ∑ q ∈ F, |q false|
  let t := b / a + 1
  have nn : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ge : 1 ≤ t := le_add_of_nonneg_left (div_nonneg nn pos.le)
  have tp := one_pos.trans_le ge
  refine ⟨row t, ⟨t, ge, rfl⟩, fun q hit wide => ?_⟩
  have zero := fixed (q := q) (b := value (pay 0) q - 1)
    (fun v => sub_le_comm.mp (wide 0 trivial v trivial))
  have le : |q false| ≤ b := Finset.single_le_sum
    (f := fun z : Portfolio Bool ℚ => |z false|) (fun _ _ => abs_nonneg _) hit
  have paid : -q false ≤ a * t := by
    unfold t
    rw [mul_add, mul_div_cancel₀ _ pos.ne']
    linarith only [neg_le_abs (q false), le, pos]
  simpa [amount, pay, row, zero, div_eq_mul_inv] using (div_le_iff₀ tp).mpr paid

theorem plain : FutureBudget worlds pay rows := by
  refine ⟨fun n => ⟨row 1, 1, le_rfl, rfl⟩, 0, _, half_cost, fun n _ F => ?_⟩
  obtain ⟨p, inside, pass⟩ := passes n (a := (1 / 2 : ℚ)^(n+1)) (by positivity) F
  exact ⟨p, inside, fun q hq wide _ _ _ low =>
    (sub_le_sub_right (low 0 trivial) _).trans (pass q hq wide)⟩

theorem amplified : ¬ Scaled.FutureBudget worlds pay rows := by
  rintro ⟨_, m, _, _, ok⟩
  let x : Scaled.Check Bool := (Finsupp.single false 2, [true])
  obtain ⟨p, ⟨⟨t, ge, rfl⟩, test⟩, _⟩ := ok m le_rfl {x} ∅
  have h := test x (Finset.mem_singleton_self _) 0 trivial (by simp [Spread, x, pay])
  have tp := one_pos.trans_le ge
  have eq : Scaled.factor (row t) x.2 * edge (pay 0) (row t) x.1 = -2 := by
    simp [Scaled.factor, x, edge, pay, row, abs_of_pos tp, max_eq_right ge]
    field_simp
  rw [eq] at h
  norm_num at h

/-- A direct expression for the trader. Its mark is a square
on arbitrary prices, and that square is one on the permitted rows. -/
def strategy : ExprStrategy Bool ℚ where
  day i := ⟨[(false, .neg (.mul (.mul (.price i true) (.price i true)) (.price i false)))]⟩
  causal i := by simp [DayStrategy.rank, ExpressibleFeature.rank]

theorem profit (P : Market Bool ℚ) (n : ℕ) (w : ℚ) :
    worldProfit P pay (strategy.toTrader P) w n =
      ∑ i ∈ Finset.range (n+1), (P i true * P i false)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  simp [dayProfit, strategy, ExprStrategy.toTrader, DayStrategy.toPortfolio,
    portfolioProfit_neg, portfolioProfit_single, pay, ExpressibleFeature.eval]
  ring

theorem backed : Compact.Risk.Backed worlds pay strategy := by
  intro P n w _
  rw [profit]
  exact (by norm_num : (-1 : ℚ) ≤ 0).trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem defeats : Wins worlds pay rows strategy := by
  intro B
  obtain ⟨N, large⟩ := exists_nat_gt B
  refine ⟨N, fun n late P fit w _ => ?_⟩
  have unit (i) : P i true * P i false = 1 := by
    obtain ⟨t, ge, eq⟩ := fit i
    simpa [eq, row] using mul_inv_cancel₀ (one_pos.trans_le ge).ne'
  rw [profit]
  simp only [unit, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one]
  exact large.trans_le (Nat.cast_le.mpr (late.trans (Nat.le_succ _)))

theorem no_joint : ¬ Joint worlds pay rows :=
  fun ok => ok.individual.reject backed (defeats.forces live)

end LogicalAmplificationExamples
