/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementEndpoint

/-!
# Two purchases at the critical stake

Reserve a positive amount left over after a half-share order.
Wait until the lower end of the payoff interval covers the
remaining risk of one whole share. The cutoff in each order
ensures solvency at all quotes outside the menu as well.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Endpoint

variable {w q h u : ℚ} {r : Unit → ℚ} {b₀ : Gamble Unit ℚ}

noncomputable def buy (h u : ℚ) (r : Unit → ℚ) : Portfolio Unit ℚ :=
  (1 / max 1 ((r () - h) * (1 / 2 - h)⁻¹)) • Finsupp.single () u

theorem bid (h u) : Bid Unit (buy h u) :=
  (Bid.fixed _).scale (((Scalar.price ()).sub (.const h)).mul (.const _)).safeInv

theorem gain (b : Gamble Unit ℚ) (w : ℚ) (lt : h < 1 / 2) (fit : r ∈ menus n) :
    value (next b r (buy h u r)) (pay w) = value b (pay w) + u * (w - r ()) := by
  have le : (r () - h) * (1 / 2 - h)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (sub_pos.mpr lt)]
    linarith only [fit.2]
  simp only [mark_next, buy, max_eq_left le, div_one, one_smul, Universal.value_single,
    pay, mul_sub]

theorem risk (b : Gamble Unit ℚ) (r : Unit → ℚ) (lt : h < 1 / 2)
    (nn : 0 ≤ u) (hw : h ≤ w) :
    value b (pay w) - u * (1 / 2 - h) ≤ value (next b r (buy h u r)) (pay w) := by
  let x := 1 / max 1 ((r () - h) * (1 / 2 - h)⁻¹)
  have pos : 0 < x := by unfold x; positivity
  have cap : x * (r () - h) ≤ 1 / 2 - h := by
    unfold x
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have le := (div_le_iff₀ (sub_pos.mpr lt)).mp
      (show (r () - h) / (1 / 2 - h) ≤ max 1 ((r () - h) * (1 / 2 - h)⁻¹) by
        rw [div_eq_mul_inv]; exact le_max_right ..)
    exact le
  have bound := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left hw (r ())) pos.le).trans cap) nn
  simp only [mark_next, buy, Universal.value_smul, Universal.value_single, pay]
  unfold x at bound
  linarith only [bound]

theorem late (n : ℕ) (pos : 0 < ε) : ∃ m ≥ n, 1 / 2 ≤ ε + 3 / 2 * lower m := by
  obtain ⟨k, high⟩ := exists_nat_gt (2 / ε)
  let m := max n k
  have le : (k:ℚ) ≤ m := by exact_mod_cast le_max_right n k
  have close : 1 / (m + (3:ℚ)) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have lt : 2 / ε < (m:ℚ) + 3 := by linarith only [high, le]
    linarith only [(div_lt_iff₀ pos).mp lt]
  refine ⟨m, le_max_left .., ?_⟩
  rw [lower]
  linarith only [close, pos]

end Endpoint

end Announcement

end Rati.LogicalInduction.Compact
