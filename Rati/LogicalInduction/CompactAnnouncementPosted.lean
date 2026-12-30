/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementWait
import Rati.LogicalInduction.CompactGameDepth

/-!
# A single posted quote

An expression can implement any specified order at one quoted
row, protecting the same risk at every other price. In the
stationary problem the defendable stakes at a posted quote
are exactly the same in both orders of play.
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

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

open Universal (Centered)

theorem budget_one (p : Φ → ℚ) (q : Portfolio Φ ℚ)
    (floor : ∀ w ∈ s, -1 ≤ Universal.value (eval w) q - Universal.value p q) :
    ∃ L, Bid Φ L ∧ L p = q ∧
      ∀ r, ∀ w ∈ s, -1 ≤ Universal.value (eval w) (L r) - Universal.value r (L r) := by
  let cost r := max 1 (1 + (Universal.value r q - Universal.value p q))
  let x r := 1 / cost r
  have ok : Scalar Φ x :=
    ((Scalar.const _).add ((Scalar.cost q).sub (.const _))).safeInv
  refine ⟨_, (Bid.fixed q).scale ok, ?_, fun r w hw => ?_⟩
  · simp [x, cost]
  have pos : 0 < cost r := zero_lt_one.trans_le (le_max_left ..)
  rw [Universal.value_smul, Universal.value_smul, ← mul_sub]
  unfold x
  rw [one_div, inv_mul_eq_div, le_div_iff₀ pos]
  unfold cost
  linarith only [floor w hw,
    le_max_right (1:ℚ) (1 + (Universal.value r q - Universal.value p q))]

theorem posted_center (fit : D n = {p}) (pos : 0 < c)
    (safe : ¬ Within W eval D 1 n (c, 0)) :
    Centered (W.atDay n) eval p (c⁻¹ - 1) := by
  intro q floor w hw
  simp only [Universal.profit_value] at floor ⊢
  by_contra! high
  obtain ⟨L, bid, same, low⟩ := budget_one p q floor
  apply safe
  rw [Within]
  refine ⟨_, bid.scale (.const c), fun r v hv => ?_, fun r hr => .inl ?_⟩
  · rw [mark_next, value_cash, Universal.value_smul, Universal.value_smul, ← mul_sub]
    linarith only [mul_le_mul_of_nonneg_left (low r v hv) pos.le]
  rw [fit, Set.mem_singleton_iff] at hr
  subst r
  refine ⟨w, hw, ?_⟩
  rw [same, mark_next, value_cash, Universal.value_smul, Universal.value_smul]
  linarith only [mul_lt_mul_of_pos_left high pos, mul_inv_cancel₀ pos.ne']

theorem posted_iff (pos : 0 < c) :
    (¬ Wins (.const s) eval (fun _ => {p}) n (c, 0)) ↔
      Centered s eval p (c⁻¹ - 1) := by
  refine ⟨fun safe => posted_center rfl pos (fun hit => safe hit.wins), fun center => ?_⟩
  refine defend_forever (p := p) pos (by simp) (fun _ _ => ⟨rfl, ?_⟩)
  intro b sol w hw
  have limit := centered_iff.mp center b sol w hw
  rwa [sub_add_cancel, le_inv_mul_iff₀ pos] at limit

theorem posted_game (pos : 0 < c) :
    (¬ Wins (.const s) eval (fun _ => {p}) n (c, 0)) ↔
      ¬ Game.Wins (.const s) eval (fun _ => {p}) n (c, 0) := by
  rw [posted_iff pos, Game.stationary_credit pos]
  simp

end Announcement

end Rati.LogicalInduction.Compact
