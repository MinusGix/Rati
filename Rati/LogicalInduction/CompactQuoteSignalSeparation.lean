/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactQuoteSignal

/-!
# Identical prices of solvent portfolios, opposite answers

When y is free the market can let x approach zero with y
fixed. Under the link x*y ≥ 1 the expression -x*y² guarantees
a gain of at least one every day. Neither conclusion relies on
discontinuous observations or on remembering earlier prices.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Signal

open Announcement Announcement.Laws Announcement.Coverage
open BooleanFrontier
open Announcement.Mixtures (gain)
open Universal (FiniteUpside)

variable {x y t u : ℚ} {p : Bool → ℚ} {a : Gamble Bool ℚ} {q : Portfolio Bool ℚ}

theorem limit : row 0 1 ∈ Game.numeric separate := by
  intro F ε ep
  let x := min 1 ε
  have pos : 0 < x := lt_min one_pos ep
  refine ⟨row x 1, ⟨pos, min_le_left .., le_rfl⟩, fun j _ => ?_⟩
  cases j
  · change |0-x| ≤ ε
    rw [zero_sub, abs_neg, abs_of_pos pos]
    exact min_le_right ..
  exact (show |(1:ℚ)-1| ≤ ε by simpa using ep.le)

theorem free_prices : Prices Set.univ pay separate := by
  apply prices_of_limit rigid limit
  intro q known w _
  simp [amount, known_iff.mp known, pay, row]

theorem free_joint : Panel.Joint worlds pay (fun _ => separate) :=
  (Laws.stationary rigid).mpr free_prices

theorem supports : Supports Set.univ pay linked 1 := by
  have ok := (Laws.almost_iff (W := worlds) (eval := pay) (D := fun _ => separate)
    (n := 0) (fun _ _ => rigid)).mpr (fun _ _ => free_prices)
  have safe : Below worlds pay (fun _ => separate) 0 1 := ok
  intro w hw T low ε ep
  obtain ⟨p, fit, test⟩ := safe.supports one_pos le_rfl w hw T low ε ep
  obtain ⟨r, hr, same⟩ := same_books fit
  refine ⟨r, hr, fun a ha => ?_⟩
  rw [← same _ (low a ha)]
  exact test a ha

theorem uniform : Coverage.Test worlds pay (fun _ => linked) :=
  ⟨fun _ => supports.nonempty Set.univ_nonempty, fun _ => rigid.cap,
    0, 1, one_pos, fun _ _ => supports⟩

noncomputable def bet (p : Bool → ℚ) :=
  (-(p false * p true * p true)) • Finsupp.single false (1:ℚ)

theorem bid : Bid Bool bet :=
  (Bid.fixed _).scale (by
    simpa only [neg_one_mul] using (Scalar.const (-1)).mul
      (((Scalar.price false).mul (.price true)).mul (.price true)))

theorem reward (p : Bool → ℚ) (w : ℚ) : gain bet p (pay w) = (p false * p true)^2 := by
  simp only [gain, bet, Universal.value_smul, Universal.value_single, pay, row, Bool.false_eq_true,
    ite_false]
  ring

theorem one_turn (n) (c : ℚ) (nn : 0 ≤ c) :
    Within worlds pay (fun _ => linked) 1 n (c, 0) := by
  rw [Within]
  refine ⟨_, bid.scale (.const 2), fun p w _ => ?_, fun p fit => .inl ⟨0, trivial, ?_⟩⟩
  · rw [Mixtures.scaled, reward]
    exact add_nonneg nn (mul_nonneg (by norm_num) (sq_nonneg _))
  rw [Mixtures.scaled, reward]
  have high : 1 ≤ (p false * p true)^2 := one_le_pow₀ fit.2
  linarith only [nn, high]

theorem no_link : ¬ Panel.Individual worlds pay (fun _ => linked) := by
  intro ok
  obtain ⟨n, c, pos, safe⟩ := Coverage.necessary ok
  exact safe n le_rfl (one_turn n c pos.le)

theorem dangerous : ¬ Panel.Joint worlds pay (fun _ => linked) :=
  fun ok => no_link ok.individual

end Signal

end Rati.LogicalInduction.Compact
