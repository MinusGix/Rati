/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementUnitSign

/-!
# The unit stake detects any unresolved bounded direction

One trade wins immediately if a portfolio has a lower bound
without an upper bound. With both bounds, two distinct live marks
are enough. All orders stay solvent at every rational price.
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

namespace UnitStake

open Game.Replay (Request)

variable {A : Set (Φ → ℚ)} {F : Finset (Portfolio Φ ℚ)}
  {q : Portfolio Φ ℚ} {l h t x y : ℚ} {L : Request Φ}

def Safe (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) :=
  ¬ Within W eval D 1 n (1, 0)

theorem scaled (p r : Φ → ℚ) (q : Portfolio Φ ℚ) (t : ℚ) :
    value (next (1, 0) p (t • q)) r =
      1 + t * (Universal.value r q - Universal.value p q) := by
  rw [mark_next, value_cash, Universal.value_smul, Universal.value_smul, mul_sub]

theorem Safe.cap (ok : Safe W eval D n) : FiniteUpside (W.atDay n) eval Set.univ := by
  intro q _ b floor
  by_contra! big
  apply ok
  let cost p := max 1 (Universal.value p q - b)
  have pos p : 0 < cost p := zero_lt_one.trans_le (le_max_left ..)
  have rule : Bid Φ (fun p => (1 / cost p) • q) :=
    (Bid.fixed q).scale ((Scalar.cost q).sub (.const b)).safeInv
  rw [Within]
  refine ⟨_, rule, fun p w hw => ?_, fun p _ => .inl ?_⟩
  · rw [scaled, one_div, inv_mul_eq_div, ← neg_le_iff_add_nonneg', le_div_iff₀ (pos p)]
    unfold cost
    linarith only [floor w hw, le_max_right (1:ℚ) (Universal.value p q - b)]
  obtain ⟨w, hw, gt⟩ := big (Universal.value p q)
  refine ⟨w, hw, ?_⟩
  rw [scaled]
  exact lt_add_of_pos_right _ (mul_pos (one_div_pos.mpr (pos p)) (sub_pos.mpr gt))

theorem win (ok : q ∈ bounded (W.atDay n) eval)
    {v w : World} (hv : v ∈ W.atDay n) (hw : w ∈ W.atDay n)
    (lt : Universal.value (eval v) q < Universal.value (eval w) q) :
    Within W eval D 1 n (1, 0) := by
  obtain ⟨B, nn, cap⟩ := bounded_iff.mp ok
  let l := Universal.value (eval v) q
  let h := Universal.value (eval w) q
  let c := (4*B + 1)⁻¹
  have cp : 0 < c := by unfold c; positivity
  let x p := c * sign l h (Universal.value p q)
  have rule : Bid Φ (fun p => x p • q) :=
    (Bid.fixed _).scale ((Scalar.const _).mul (sign_scalar q l h))
  rw [Within]
  refine ⟨_, rule, fun p y hy => ?_, fun p _ => .inl ?_⟩
  · rw [scaled]
    have gain := gain_bound lt (abs_le.mp (cap v hv)).1 (abs_le.mp (cap w hw)).2
      (cap y hy) (Universal.value p q)
    have eq : c * (4*B + 1) = 1 := inv_mul_cancel₀ (by positivity)
    unfold x l h
    linarith only [mul_le_mul_of_nonneg_left gain cp.le, eq, cp]
  rcases direction lt (Universal.value p q) with ⟨pos, up⟩ | ⟨neg, down⟩
  · exact ⟨w, hw, by
      rw [scaled]
      exact lt_add_of_pos_right _ (mul_pos (mul_pos cp pos) (sub_pos.mpr up))⟩
  exact ⟨v, hv, by
    rw [scaled]
    exact lt_add_of_pos_right _
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg cp neg) (sub_neg.mpr down))⟩

theorem Safe.flat (ok : Safe W eval D n) (lim : q ∈ bounded (W.atDay n) eval)
    {v w} (hv : v ∈ W.atDay n) (hw : w ∈ W.atDay n) :
    Universal.value (eval v) q = Universal.value (eval w) q := by
  rcases lt_trichotomy (Universal.value (eval v) q) (Universal.value (eval w) q) with lt | eq | gt
  · exact (ok (win lim hv hw lt)).elim
  · exact eq
  exact (ok (win lim hw hv gt)).elim

end UnitStake

end Announcement

end Rati.LogicalInduction.Compact
