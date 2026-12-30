/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalStability
import Rati.LogicalInduction.UniversalInterval

/-!
# Relative price error on an interval

The general test on all portfolios reduces to the absolute error divided
by the length of the interval. The undivided form covers singletons.
-/

namespace Rati.LogicalInduction.Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {p p' : Unit → R} {c r e d : R} {P Q : Market Unit R} {q : Portfolio Unit R}

theorem spread_iff (nn : 0 ≤ r) :
    Spread (band c r) payoff q d ↔ |q ()| * (2*r) ≤ d := by
  constructor
  · intro width
    have a := width _ (right c nn) _ (left c nn)
    have b := width _ (left c nn) _ (right c nn)
    simp only [scalar_value, payoff] at a b
    rw [← abs_of_nonneg (by positivity : 0 ≤ 2*r), ← abs_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro width w hw v hv
  have bound : |w - v| ≤ 2*r := by
    have l : |w - c| ≤ r := hw
    have u : |v - c| ≤ r := hv
    exact (abs_sub_le _ c _).trans (by rw [abs_sub_comm c]; linarith)
  rw [scalar_value, scalar_value, ← mul_sub, payoff, payoff]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans width

theorem within_iff (nn : 0 ≤ r) (pos : 0 ≤ e) :
    Within (band c r) payoff p p' e ↔ |p () - p' ()| ≤ e * (2*r) := by
  constructor
  · intro h
    have test := h (Finsupp.single () 1) (2*r) (by positivity)
      ((spread_iff nn).mpr (by simp))
    simpa using test
  intro small q d _ width
  rw [scalar_value, scalar_value, ← mul_sub, abs_mul]
  calc
    _ ≤ |q ()| * (e * (2*r)) := mul_le_mul_of_nonneg_left small (abs_nonneg _)
    _ = e * (|q ()| * (2*r)) := mul_left_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_left ((spread_iff nn).mp width) pos

theorem Bands.safe_of_close [Archimedean R] (a : Bands R) {g : ℕ → R}
    (safe : IsLogicalInductorStream a.worlds payoff Set.univ P) (cost : FiniteCost g)
    (close : ∀ i, |P i () - Q i ()| ≤ g i * (2 * a.radius i)) :
    IsLogicalInductorStream a.worlds payoff Set.univ Q :=
  NearOn.safe (m := 0) (fun i _ => (within_iff (a.nn i) (cost.1 i)).mpr (close i)) cost safe

end Rati.LogicalInduction.Universal.Interval
