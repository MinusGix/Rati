/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactQuoteSlope

/-!
# Convexity alone does not make fixed orders sufficient

Both claims pay zero in the only world. Every fixed rational schedule
can have zero profit every day. Yet bidding minus four times each quote
pays at least four thirds throughout the menu, and is riskless everywhere.
The separation holds on one stationary rationally convex menu.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Slope

open Announcement BooleanFrontier
open Signal (row)
open Universal (FiniteUpside)

variable {a b t : ℚ} {p : Bool → ℚ} {q : Portfolio Bool ℚ}

open Announcement.Mixtures (error residual)

def worlds : WorldStream Unit := .const Set.univ

def pay (_ : Unit) : Bool → ℚ := 0

theorem fixed_safe : Chain.OpenLoop worlds pay (fun _ => menu) := by
  intro T
  choose P fit eq using fun i => free (T i)
  refine ⟨P, fit, fun hit => ?_⟩
  obtain ⟨t, w, _, high⟩ := hit.2 0
  have zero (j) : dayProfit P pay T w j = 0 := by
    rw [dayProfit, Universal.profit_value, eq, Signal.amount]
    simp [pay]
  simp only [worldProfit, zero, sum_const_zero, lt_self_iff_false] at high

theorem gap (fit : p ∈ menu) : 1 ≤ 3 * error univ 0 p := by
  obtain ⟨a, b, lo, hi, bound⟩ := fit
  have ge := one_le_pow₀ (bound a le_rfl (ordered lo hi).le) (n := 2)
  have nn := mul_nonneg (sub_nonneg.mpr lo.2.le)
    (add_nonneg (sq_nonneg (p true)) (sq_nonneg (p false)))
  simp only [error, Fintype.sum_bool, Pi.zero_apply, zero_sub, neg_sq]
  linarith only [ge, nn, sq_nonneg (p true - a*p false)]

theorem growth (p : Bool → ℚ) (w : Unit) :
    Mixtures.gain (residual univ 0) p (pay w) = error univ 0 p := Mixtures.reward ..

theorem one_day (n : ℕ) (c : ℚ) (nn : 0 ≤ c) :
    Within worlds pay (fun _ => menu) 1 n (c, 0) := by
  rw [Within]
  refine ⟨_, (Mixtures.residual_bid univ 0).scale (.const 4), fun p w _ => ?_,
    fun p fit => .inl ⟨(), trivial, ?_⟩⟩
  · rw [Mixtures.scaled, growth]
    exact add_nonneg nn (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [Mixtures.scaled, growth]
  linarith only [gap fit, nn]

theorem no_protection : ¬ Panel.Individual worlds pay (fun _ => menu) := by
  intro ok
  obtain ⟨n, c, pos, safe⟩ := Coverage.necessary ok
  exact safe n le_rfl (one_day n c pos.le)

theorem regular : Chain.Regular worlds pay (fun _ => menu) 0 := by
  refine Chain.regular (fun _ _ _ => .inr ⟨0, fun _ _ => ?_⟩)
    fun _ _ => Set.Subset.trans convex (includes (fun _ => menu) 0)
  simp [pay]

theorem screening_essential : Chain.Test worlds pay (fun _ => menu) ∧
    ¬ Chain.ScreenTest worlds pay (fun _ => menu) :=
  ⟨Chain.test_of_open fixed_safe, fun ok => no_protection ((Chain.moving_iff regular).1.mpr ok)⟩

end Slope

end Rati.LogicalInduction.Compact
