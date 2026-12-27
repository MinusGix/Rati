/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GridBudget
import Rati.Condensation.InspectionSize

/-!
# A precision budget of order r log(en/r) at every length
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

namespace BitMoments

variable {n r t : ℕ}

theorem log_binomial {C : ℝ} (c : 1 ≤ C) (a : 1 ≤ r) (l : r ≤ n)
    (b : 2 * C * inspectionSize n r ≤ t * log 2) :
    r ≤ t ∧ ∃ z ∈ Ioc (0 : ℝ) 1, (1 + 2 * C * z)^n ≤ 2^t * z^r := by
  have d : 0 < (n:ℝ) := Nat.cast_pos.mpr (a.trans l)
  have z : (r:ℝ)/n ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr a) d,(div_le_one d).mpr (Nat.cast_le.mpr l)⟩
  have k : r ≤ t := by
    have p := le_inspectionSize a l
    have f : 0 ≤ inspectionSize n r := (Nat.cast_nonneg _).trans p
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith only [p,b,mul_le_mul_of_nonneg_right c f,f,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos zero_lt_two) (Nat.cast_nonneg (α := ℝ) t)]
  refine ⟨k,_,z,?_⟩
  have v := z.1
  have h := zero_lt_one.trans_le c
  have w : 0 < 1 + 2*C*((r:ℝ)/n) := by positivity
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow]
  have e := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos w) d.le
  rw [add_sub_cancel_left, mul_left_comm, mul_div_cancel₀ _ d.ne'] at e
  rw [inspectionSize_eq (a.trans l),modulus,mul_sub,← mul_assoc,mul_div_cancel₀ _ d.ne'] at b
  have f := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) r) (log_nonpos v.le z.2)
  linarith only [e,b,f,mul_le_mul_of_nonpos_right c f]

theorem log_budget {σ : Law Bool} {C : ℝ}
    (c : 1 ≤ C) (u : ∀ a, 1 ≤ C * σ.p a) (a : 1 ≤ r) (l : r ≤ n)
    (b : 2 * C * inspectionSize n r ≤ t * log 2) : Budget σ n r t := by
  obtain ⟨m,_,z,g⟩ := log_binomial c a l b
  exact of_binomial c u z (a.trans m) m g

theorem binomial_size {C : ℝ} (c : 1 ≤ C) (a : 1 ≤ r) (l : r ≤ n) :
    ∃ t : ℕ, (t : ℝ) ≤ (2*C/log 2 + 1) * inspectionSize n r ∧
      2 * C * inspectionSize n r ≤ t * log 2 := by
  have y : 0 < log 2 := log_pos (by norm_num)
  have d := zero_lt_one.trans_le c
  let z := 2*C*inspectionSize n r/log 2
  have h : 1 ≤ inspectionSize n r := (show (1:ℝ) ≤ r by exact_mod_cast a).trans
    (le_inspectionSize a l)
  refine ⟨⌈z⌉₊,?_,(div_le_iff₀ y).mp (Nat.le_ceil z)⟩
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  exact (Nat.ceil_lt_add_one (show 0 ≤ z by unfold z; positivity)).le.trans (add_le_add le_rfl h)

theorem budget_size (σ : Law Bool) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
      ∃ t : ℕ, (t : ℝ) ≤ A * inspectionSize n r ∧ Budget σ n r t := by
  obtain ⟨C,c,u⟩ := inverse_ceiling (fun _ : Unit => σ)
  have y : 0 < log 2 := log_pos (by norm_num)
  have d := zero_lt_one.trans_le c
  refine ⟨2*C/log 2 + 1,by positivity, fun {n r} a l => ?_⟩
  obtain ⟨t,e,b⟩ := binomial_size c a l
  exact ⟨t,e,log_budget c (u ()) a l b⟩

end BitMoments

end Rati.Condensation.Law.Marginal
