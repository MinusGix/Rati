/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementIntervalMarks

/-!
# Defending an interval with one strict inequality

One endpoint may already be tight. If the other endpoint has
any room at all, the market can preserve this invariant forever.
The slack may shrink with every move.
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

theorem Band.inside (band : Band l h) (fit : r ∈ menu l h n) :
    0 ≤ r () ∧ r () ≤ 1 :=
  ⟨band.left.trans fit.1, fit.2.trans band.right⟩

theorem alternative (band : Band l h) (bid : Bid Unit L) (pos : 0 < ε) (n) :
    (∃ r ∈ menu l h n, L r () * (l-r ()) ≤ 0 ∧ L r () * (h-r ()) ≤ 0) ∨
    ((∃ r ∈ menu l h n, |L r ()| ≤ ε ∧ L r () * (l-r ()) ≤ 0) ∧
     (∃ r ∈ menu l h n, |L r ()| ≤ ε ∧ L r () * (h-r ()) ≤ 0)) := by
  rcases le_or_gt (L (pay l) ()) 0 with le | buy
  · exact .inl ⟨pay l, ⟨le_rfl, band.le⟩, by simp [pay],
      mul_nonpos_of_nonpos_of_nonneg le (sub_nonneg.mpr band.le)⟩
  rcases le_or_gt 0 (L (pay h) ()) with le | sell
  · exact .inl ⟨pay h, ⟨band.le, le_rfl⟩,
      mul_nonpos_of_nonneg_of_nonpos le (sub_nonpos.mpr band.le), by simp [pay]⟩
  obtain ⟨⟨t, ht, pos₁, cap₁⟩, ⟨u, hu, cap₂, neg₂⟩⟩ :=
    crossing band (Mixtures.quantity bid ()) buy sell.le pos
  exact .inr ⟨⟨pay t, ht, (abs_of_nonneg pos₁).trans_le cap₁,
    mul_nonpos_of_nonneg_of_nonpos pos₁ (sub_nonpos.mpr ht.1)⟩,
    ⟨pay u, hu, (abs_of_nonpos neg₂).trans_le (neg_le.mp cap₂),
      mul_nonpos_of_nonpos_of_nonneg neg₂ (sub_nonneg.mpr hu.2)⟩⟩

theorem Slack.answer (ok : Slack l h g) (band : Band l h) (bid : Bid Unit L) (n) :
    ∃ r ∈ menu l h n, Slack l h (next g r (L r)) := by
  obtain ⟨⟨a, b⟩, strict⟩ := ok
  have good r (fit : r ∈ menu l h n) (lo : L r () * (l-r ()) ≤ 0)
      (hi : L r () * (h-r ()) ≤ 0) : ∃ p ∈ menu l h n, Slack l h (next g p (L p)) := by
    refine ⟨r, fit, ?_⟩
    rw [Slack, Fits, change_at, change_at]
    exact ⟨⟨by linarith only [lo, a], by linarith only [hi, b]⟩,
      strict.imp (fun lt => by linarith only [lt, lo]) (fun lt => by linarith only [lt, hi])⟩
  rcases strict with lt | lt
  · rcases alternative band bid (half_pos (sub_pos.mpr lt)) n with
      ⟨p, hp, lo, hi⟩ | ⟨_, p, hp, small, hi⟩
    · exact good _ hp lo hi
    have lo := small_gain ⟨band.left, band.le.trans band.right⟩ (band.inside hp) small
    refine ⟨p, hp, ?_⟩
    rw [Slack, Fits, change_at, change_at]
    exact ⟨⟨by linarith only [lo, lt], by linarith only [hi, b]⟩,
      .inl (by linarith only [lo, lt])⟩
  rcases alternative band bid (half_pos (sub_pos.mpr lt)) n with
    ⟨p, hp, lo, hi⟩ | ⟨⟨p, hp, small, lo⟩, _⟩
  · exact good _ hp lo hi
  have hi := small_gain ⟨band.left.trans band.le, band.right⟩ (band.inside hp) small
  refine ⟨p, hp, ?_⟩
  rw [Slack, Fits, change_at, change_at]
  exact ⟨⟨by linarith only [lo, a], by linarith only [hi, lt]⟩,
    .inr (by linarith only [hi, lt])⟩

theorem Slack.defend (ok : Slack l h g) (band : Band l h) (left : l < 1) (right : 0 < h)
    (span : ∀ i, Spans (W.atDay i) v) (n) : ¬ Wins W v (menu l h) n g := by
  intro win
  apply win (fun _ b => Slack l h b → False) _ ok
  rintro i b ⟨L, bid, sol, hit⟩ old
  obtain ⟨p, fit, new⟩ := old.answer band bid i
  exact (hit p fit).elim (new.1.blocks band left right (span i) (sol p)) (fun later => later new)

theorem Fits.one_day (ok : Fits l h (c, 0)) (small : c < 1)
    (band : Band l h) (left : l < 1) (right : 0 < h)
    (span : Spans (W.atDay n) v) : ¬ Within W v (menu l h) 1 n (c, 0) := by
  intro win
  rw [Within] at win
  obtain ⟨L, bid, sol, hit⟩ := win
  have high p (fit : p ∈ menu l h n) : High W v n (next (c, 0) p (L p)) :=
    (hit p fit).resolve_right (fun falsehood => falsehood)
  rcases alternative band bid (sub_pos.mpr small) n with
    ⟨p, hp, lo, hi⟩ | ⟨⟨p, hp, size, _⟩, _⟩
  · have new : Fits l h (next (c, 0) p (L p)) := by
      rw [Fits, change_at, change_at]
      exact ⟨(add_le_of_nonpos_right lo).trans ok.1, (add_le_of_nonpos_right hi).trans ok.2⟩
    exact new.blocks band left right span (sol p) (high p hp)
  obtain ⟨w, hw, gt⟩ := high p hp
  rw [price, change_at, cash] at gt
  exact gt.not_ge (add_le_of_le_sub_left (small_gain (span.unit w hw) (band.inside hp) size))

end Interval

end Announcement

end Rati.LogicalInduction.Compact
