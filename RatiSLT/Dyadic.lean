/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log

/-!
# Turning block bounds into almost sure rates

Exponential decay in log time suffices if the bound covers a whole
doubling block. No independence of the exceptional events is needed.
-/

noncomputable section
namespace Rati.SLT.Dyadic

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {c C : ℝ}

def decay (c : ℝ) (n : ℕ) := Real.exp (-(c * Real.log n))

theorem decay_pos (c : ℝ) (n : ℕ) : 0 < decay c n := Real.exp_pos _

theorem decay_zero (hc : 0 < c) : Tendsto (decay c) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)

theorem eventually_not {E : ℕ → Set Ω} (hs : Summable fun n => P.real (E n)) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∉ E j := by
  apply ae_eventually_notMem
  have he : (fun i => P (E i)) = fun i => ENNReal.ofReal (P.real (E i)) :=
    funext fun i => (ENNReal.ofReal_toReal (measure_ne_top P (E i))).symm
  rw [he, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs]
  exact ENNReal.ofReal_ne_top

theorem pow_atTop : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem log_atTop : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.2 fun j => (eventually_ge_atTop (2^j)).mono fun _ hn =>
    Nat.le_log_of_pow_le (by decide) hn

theorem doubling {E : ℕ → Set Ω} (hc : 0 < c)
    (he : ∀ᶠ n in atTop, P.real (E n) ≤ C * decay c n) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop, ω ∉ E (2 ^ j) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht := summable_geometric_of_lt_one (Real.exp_pos (-(c * Real.log 2))).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hc hp)))
  refine eventually_not (E := fun j => E (2 ^ j)) ((ht.mul_left C).of_norm_bounded_eventually ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [pow_atTop.eventually he] with j hj
  rw [Real.norm_of_nonneg measureReal_nonneg]
  refine hj.trans_eq ?_
  rw [decay, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← Real.exp_nat_mul]
  congr 2
  ring

theorem eventual_rate {f : ℕ → Ω → ℝ} (hc : 0 < c)
    (he : ∀ᶠ n in atTop, P.real {ω | ∃ m ∈ Icc n (2*n), decay c n ≤ |f m ω|} ≤
      C * decay c n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |f n ω| ≤ decay (c/2) n := by
  filter_upwards [doubling hc he] with ω hw
  filter_upwards [log_atTop.eventually hw, eventually_ge_atTop 2] with n hn hn'
  let k := 2 ^ Nat.log 2 n
  have hk : 2 ≤ k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 1 ≤ Nat.log 2 n from Nat.log_pos (by decide) hn')
  have h₁ : k ≤ n := Nat.pow_log_le_self _ (by omega)
  have h₂ : n ≤ 2*k := by
    have hu := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    rw [pow_succ', ← show k = 2 ^ Nat.log 2 n from rfl] at hu
    exact hu.le
  have hh : |f n ω| < decay c k := lt_of_not_ge fun h => hn ⟨n, ⟨h₁, h₂⟩, h⟩
  refine hh.le.trans ?_
  have hl := Real.log_le_log (by positivity : 0 < (n : ℝ))
    (show (n : ℝ) ≤ (k : ℝ) ^ 2 by exact_mod_cast (by nlinarith : n ≤ k ^ 2))
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  rw [decay, decay, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl hc.le]

theorem converges {f : ℕ → ℝ} (hc : 0 < c)
    (he : ∀ᶠ n in atTop, |f n| ≤ decay c n) : Tendsto f atTop (𝓝 0) :=
  squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using he) (decay_zero hc)

end Rati.SLT.Dyadic
