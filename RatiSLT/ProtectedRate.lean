/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogRateComparison

/-! # Logarithmic comparisons with a lower cutoff

The effective rate allows exact zeros. Its value
cannot fall below the rate of the cutoff itself.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Filter Set Asymptotics
open scoped Topology
variable {T X Y : ℕ → ℝ} {x y a b u v s k : ℝ}

def ProtectedRate (T X : ℕ → ℝ) (u v : ℝ) :=
  LogRate T (fun n => max (X n) (exp (-u * T n))) v

theorem LogRate.protectedRate (h : LogRate T X x) (ht : Tendsto T atTop atTop) (u : ℝ) :
    ProtectedRate T X u (max x (-u)) :=
  h.maximum (.exponential ht _) ht

theorem ProtectedRate.of_small (ht : Tendsto T atTop atTop)
    (hh : ∀ᶠ n in atTop, X n ≤ exp (-u * T n)) : ProtectedRate T X u (-u) :=
  (LogRate.exponential ht (-u)).congr (hh.mono fun _ hn => (max_eq_right hn).symm)

theorem ProtectedRate.floor (h : ProtectedRate T X u v) (ht : Tendsto T atTop atTop) :
    -u ≤ v :=
  (LogRate.exponential ht (-u)).ordered h ht (.of_forall fun _ => le_max_right _ _)

theorem ProtectedRate.smaller (h : ProtectedRate T X u v) (ht : Tendsto T atTop atTop)
    {Z : ℕ → ℝ} (hz : LogRate T Z 0)
    (hh : ∀ᶠ n in atTop, Y n ≤ X n ∧
      max (X n) (exp (-u * T n)) ≤ Z n * max (Y n) (exp (-u * T n))) :
    ProtectedRate T Y u v := by
  have hl := LogRate.div h hz
  rw [sub_zero] at hl
  refine hl.squeeze h ht ?_
  filter_upwards [hh, hz.positive] with n hn hp
  exact ⟨(div_le_iff₀' hp).mpr hn.2, max_le_max hn.1 le_rfl⟩

theorem ProtectedRate.constant_factor (h : ProtectedRate T X u v) (ht : Tendsto T atTop atTop)
    (ha : 1 ≤ a) (hh : ∀ᶠ n in atTop, Y n ≤ X n ∧ X n ≤ a * Y n) :
    ProtectedRate T Y u v := by
  refine h.smaller ht (.fixed ht (zero_lt_one.trans_le ha)) ?_
  filter_upwards [hh] with n hn
  refine ⟨hn.1, max_le (hn.2.trans ?_) ?_⟩
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans ha)
  exact (le_max_right _ _).trans (le_mul_of_one_le_left (lt_max_of_lt_right (exp_pos _)).le ha)

theorem ProtectedRate.larger (h : ProtectedRate T X u v) (ht : Tendsto T atTop atTop)
    (ha : 1 ≤ a) (hh : ∀ᶠ n in atTop, X n ≤ Y n ∧ Y n ≤ a * X n) :
    ProtectedRate T Y u v := by
  refine LogRate.squeeze h (LogRate.mul_fixed h ht (zero_lt_one.trans_le ha)) ht ?_
  filter_upwards [hh] with n hn
  refine ⟨max_le_max hn.1 le_rfl, max_le (hn.2.trans ?_) ?_⟩
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans ha)
  exact (le_max_right _ _).trans (le_mul_of_one_le_left (lt_max_of_lt_right (exp_pos _)).le ha)

end Rati.SLT.Switch
