/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementProjection
import Rati.LogicalInduction.CompactAnnouncementScale

/-!
# A continuous safeguard for a proposed order

Start from any solvent position. Given a positive tolerance and
target capital, modify the proposed bid so it never loses more
than the tolerance below zero. If the original position would be
solvent, the bid is unchanged or the modified position already
exceeds the target at a live world.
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

/-- A one-day budget test with no bound on quantities, prices or
individual claim payoffs. -/
theorem safeguard (live : (W.atDay n).Nonempty)
    (cap : FiniteUpside (W.atDay n) eval Set.univ)
    (start : Solvent W eval n a) (plan : Bid Φ L) (pos : 0 < ε) (K : ℚ) :
    ∃ M, Bid Φ M ∧
      (∀ p, ∀ w ∈ W.atDay n, -ε ≤ value (next a p (M p)) (eval w)) ∧
      ∀ p, Solvent W eval n (next a p (L p)) →
        M p = L p ∨ ∃ w ∈ W.atDay n, K < value (next a p (M p)) (eval w) := by
  let π := project (W.atDay n) eval
  let N (p) := π (L p)
  have ready : Bid Φ N := plan.linear π
  let B := |K| + ε
  have high : K < B := (le_abs_self K).trans_lt (lt_add_of_pos_right _ pos)
  have room : ε / 2 ≤ B := (half_le_self pos.le).trans (le_add_of_nonneg_left (abs_nonneg _))
  have old := bounded_of_solvent cap start
  obtain ⟨T, inside, close⟩ := sample_orders live old ready (fun _ => projected _)
    ((half_pos pos).le.trans room) (half_pos pos)
  let h (w : World) p := value (next a p (N p)) (eval w)
  obtain ⟨x, run, test⟩ := scale_samples (h := h) T
    (fun w => ready.mark a (eval w)) (half_pos pos) room
  refine ⟨_, ready.scale run, fun p w hw => ?_, fun p ok => ?_⟩
  · obtain ⟨⟨_, le⟩, good, _⟩ := test p
    obtain ⟨y, mem, near⟩ := close p (x p) (fun v hv => (good v hv).2) w hw
    have safe := (good y mem).1
    unfold h at safe
    rw [mark_scale]
    exact (show -ε ≤ x p * value (next a p (N p)) (eval w) by
      linarith only [safe, (abs_le.mp near).1]).trans
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr le) (start w hw)))
  have kept : N p = L p := trade_fixed cap start ok
  have low (w) (hw : w ∈ T) : 0 ≤ h w p := by
    unfold h
    rw [kept]
    exact ok w (inside w hw)
  rcases (test p).2.2 low with eq | ⟨w, hw, hit⟩
  · exact .inl (by rw [eq, one_smul, kept])
  refine .inr ⟨w, inside w hw, ?_⟩
  rw [mark_scale]
  exact (high.trans_eq hit.symm).trans_le (le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr (test p).1.2) (start w (inside w hw))))

/-- An account has a candidate bid that covers a required payoff
on the rows where it is active. Elsewhere its required payoff is
zero. Allow a small reserve to handle its retirement. -/
def Covers (W : WorldStream World) (eval : World → Φ → ℚ) (n : ℕ)
    (a : Gamble Φ ℚ) (b : (Φ → ℚ) → Gamble Φ ℚ) :=
  ∃ L, Bid Φ L ∧ ∀ p, b p = 0 ∨
    (∀ w ∈ W.atDay n, 0 ≤ value (b p) (eval w) ∧
      value (b p) (eval w) ≤ value (next a p (L p)) (eval w))

theorem Covers.protect {b : (Φ → ℚ) → Gamble Φ ℚ}
    (cover : Covers W eval n a b) (live : (W.atDay n).Nonempty)
    (cap : FiniteUpside (W.atDay n) eval Set.univ)
    (start : Solvent W eval n a) (pos : 0 < ε) (K : ℚ) :
    ∃ M, Bid Φ M ∧
      (∀ p, ∀ w ∈ W.atDay n, 0 ≤ ε + value (next a p (M p)) (eval w)) ∧
      ∀ p, (∀ w ∈ W.atDay n, ε + value (next a p (M p)) (eval w) ≤ K) →
        ∀ w ∈ W.atDay n, value (b p) (eval w) ≤ ε + value (next a p (M p)) (eval w) := by
  obtain ⟨L, bid, good⟩ := cover
  obtain ⟨M, run, floor, exactOn⟩ := safeguard live cap start bid pos K
  have low (p w) (hw : w ∈ W.atDay n) := neg_le_iff_add_nonneg'.mp (floor p w hw)
  refine ⟨M, run, low, fun p control w hw => ?_⟩
  rcases good p with off | on
  · rw [off, Barrier.zero]
    exact low p w hw
  rcases exactOn p (fun v hv => (on v hv).1.trans (on v hv).2) with eq | ⟨v, hv, win⟩
  · rw [eq]
    exact (on w hw).2.trans (le_add_of_nonneg_left pos.le)
  exact (win.not_ge ((le_add_of_nonneg_left pos.le).trans (control v hv))).elim

end Announcement

end Rati.LogicalInduction.Compact
