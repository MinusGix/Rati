/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementIntervalDefense
import Rati.LogicalInduction.CompactAnnouncementRebalance
import Rati.LogicalInduction.CompactAnnouncementUnitOpen

/-!
# A second-day purchase

If one endpoint cap has been exceeded and a positive reserve
remains, rebalance to the corresponding outcome. The saving is
positive uniformly in the entire menu.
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

namespace Interval

open Game.Replay (Request)
open Endpoint (pay affine)

variable {l h t u z : ℚ} {L : Request Unit} {v : World → Unit → ℚ}
  {x : (Unit → ℚ) → ℚ} {g : Gamble Unit ℚ} {r : Unit → ℚ}

noncomputable def ticket (t : ℚ) : Gamble Unit ℚ := (t, Finsupp.single () (1-2*t))

theorem cost_ticket (t : ℚ) (r : Unit → ℚ) : value (ticket t) r = t + (1-2*t)*r () := by
  change t + Universal.value r (Finsupp.single () (1-2*t)) = _
  rw [Universal.value_single]

theorem Spans.cap (span : Spans s v) : FiniteUpside s v Set.univ :=
  box_cap fun w hw j => by cases j; exact span.unit w hw

theorem already (sol : Solvent W v n g) (hit : High W v n g) (l h : ℚ) :
    Within W v (menu l h) 1 n g := by
  rw [Within]
  exact ⟨_, .fixed 0, fun p => by rw [next_zero]; exact sol,
    fun p _ => .inl (by rw [next_zero]; exact hit)⟩

theorem finish (span : Spans (W.atDay n) v) (pos : 0 < c)
    (room : ∀ w ∈ W.atDay n, c ≤ value g (v w))
    (bad : ¬ Fits l h g) : Within W v (menu l h) 1 n g := by
  have sol : Solvent W v n g := fun w hw => pos.le.trans (room _ hw)
  by_cases high : High W v n g
  · exact already sol high l h
  obtain ⟨x, hx, zero⟩ := span.zero
  obtain ⟨y, hy, one⟩ := span.one
  have bound w (hw : w ∈ W.atDay n) : value g (v w) ≤ 1 :=
    le_of_not_gt fun gt => high ⟨w, hw, gt⟩
  have left := bound x hx
  have right := bound y hy
  rw [price, zero] at left
  rw [price, one] at right
  obtain ⟨a, b⟩ := span.low sol
  simp only [mark, affine] at left right a b
  rcases not_and_or.mp bad with lo | hi
  · apply rebalance (b := ticket 1) span.cap pos room (sub_pos.mpr (lt_of_not_ge lo))
    · intro p fit
      have move := mul_nonneg (sub_nonneg.mpr fit.1)
        (show 0 ≤ 1 + g.2 () by linarith only [left, b])
      rw [cost_ticket, price]
      simp only [mark, affine]
      linarith only [move]
    · intro w hw
      rw [cost_ticket]
      linarith only [(span.unit w hw).2]
    exact ⟨x, hx, by rw [cost_ticket, zero]; norm_num⟩
  apply rebalance (b := ticket 0) span.cap pos room (sub_pos.mpr (lt_of_not_ge hi))
  · intro p fit
    have move := mul_nonneg (sub_nonneg.mpr fit.2)
      (show 0 ≤ 1 - g.2 () by linarith only [right, a])
    rw [cost_ticket, price]
    simp only [mark, affine]
    linarith only [move]
  · intro w hw
    rw [cost_ticket]
    simpa using (span.unit w hw).1
  exact ⟨y, hy, by rw [cost_ticket, one]; norm_num⟩

theorem first_trade (span : Spans (W.atDay n) v) (pos : 0 < c)
    (bad : ¬ Fits l h (c, 0)) : Within W v (menu l h) 1 n (c, 0) :=
  finish span pos (fun _ _ => by simp) bad

/-- If both comparisons are tight, the sign expression forces
a strict excess at one endpoint. The next trade can use it. -/
theorem two_turn (band : Band l h) (gap : l < h) (span : ∀ i, Spans (W.atDay i) v)
    (pos : 0 < c) (room : ∀ w ∈ W.atDay n, c ≤ value g (v w))
    (left : 1 - l ≤ mark g l) (right : h ≤ mark g h) :
    Within W v (menu l h) 2 n g := by
  let q : Portfolio Unit ℚ := Finsupp.single () 1
  let x (p : Unit → ℚ) := c/8 * UnitStake.sign l h (p ())
  let L p := x p • q
  have run : Bid Unit L := by
    have step : Scalar Unit (fun p => UnitStake.sign l h (p ())) := by
      simpa only [q, Universal.value_single, one_mul] using UnitStake.sign_scalar q l h
    exact (Bid.fixed _).scale ((Scalar.const _).mul step)
  have eq p t : mark (next g p (L p)) t = mark g t + x p * (t-p ()) := by
    simp [change_at, L, q]
  have low p w (hw : w ∈ W.atDay n) : c/2 ≤ value (next g p (L p)) (v w) := by
    have unit := (span n).unit w hw
    have bound := UnitStake.gain_bound (K := 1) gap
      (by linarith only [band.left]) band.right
      (show |v w ()| ≤ 1 by rw [abs_of_nonneg unit.1]; exact unit.2) (p ())
    rw [price, eq, ← price]
    unfold x
    linarith only [mul_le_mul_of_nonneg_left bound pos.le, room w hw]
  rw [Within]
  refine ⟨L, run, fun p w hw => (half_pos pos).le.trans (low p w hw), fun p _ => .inr ?_⟩
  apply finish (span _) (half_pos pos) (fun w hw => low p w (W.anti (Nat.le_succ _) hw))
  intro ok
  rcases UnitStake.direction gap (p ()) with ⟨buy, cheap⟩ | ⟨sell, dear⟩
  · have up := mul_pos (show 0 < x p from mul_pos (by positivity) buy) (sub_pos.mpr cheap)
    exact ok.2.not_gt (right.trans_lt
      ((lt_add_of_pos_right _ up).trans_eq (eq p h).symm))
  have up := mul_pos_of_neg_of_neg (show x p < 0 from mul_neg_of_pos_of_neg (by positivity) sell)
    (sub_neg.mpr dear)
  exact ok.1.not_gt (left.trans_lt ((lt_add_of_pos_right _ up).trans_eq (eq p l).symm))

end Interval

end Announcement

end Rati.LogicalInduction.Compact
