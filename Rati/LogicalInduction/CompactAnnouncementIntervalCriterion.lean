/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementIntervalTrade

/-!
# Exact classification on a closed interval

For a single unit claim attaining both extreme payoffs, every
winning cash stake wins within two turns. A positive reserve on
an existing portfolio gives the same bound. A distinct pair of
binding endpoints can defeat the one-day test.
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

theorem fixed_price (ok : Fits l l g) (band : Band l l) (left : l < 1) (right : 0 < l)
    (span : ∀ i, Spans (W.atDay i) v) (n) : ¬ Wins W v (menu l l) n g := by
  intro win
  apply win (fun _ b => Fits l l b → False) _ ok
  rintro i b ⟨L, _, sol, hit⟩ old
  have nextOk : Fits l l (next b (pay l) (L (pay l))) := by
    simpa only [Fits, mark, self_financing] using old
  rcases hit (pay l) ⟨le_rfl, le_rfl⟩ with high | late
  · exact nextOk.blocks band left right (span i) (sol _) high
  exact late nextOk

def Defensible (l h : ℚ) (g : Gamble Unit ℚ) :=
  Fits l h g ∧ (l = h ∨ mark g l < 1-l ∨ mark g h < h)

theorem defense (band : Band l h) (span : ∀ i, Spans (W.atDay i) v)
    (room : 0 < mark g 0 ∧ 0 < mark g 1) (ok : Defensible l h g) (n) :
    ¬ Wins W v (menu l h) n g := by
  have left : l < 1 := by
    apply lt_of_le_of_ne (band.le.trans band.right)
    intro eq
    have bad := ok.1.1
    rw [eq, sub_self] at bad
    exact room.2.not_ge bad
  have right : 0 < h := by
    apply lt_of_le_of_ne (band.left.trans band.le)
    intro eq
    have bad := ok.1.2
    rw [← eq] at bad
    exact room.1.not_ge bad
  rcases ok with ⟨fit, eq | strict⟩
  · subst h
    exact fixed_price fit band left right span n
  exact Slack.defend ⟨fit, strict⟩ band left right span n

theorem attack (band : Band l h) (span : ∀ i, Spans (W.atDay i) v)
    (room : 0 < mark g 0 ∧ 0 < mark g 1) (bad : ¬ Defensible l h g) (n) :
    Within W v (menu l h) 2 n g := by
  let c := min (mark g 0) (mark g 1)
  have pos : 0 < c := lt_min room.1 room.2
  have reserve w (hw : w ∈ W.atDay n) : c ≤ value g (v w) := by
    rw [price]
    exact floor ((span n).unit w hw) (min_le_left ..) (min_le_right ..)
  by_cases ok : Fits l h g
  · have miss := not_or.mp fun e => bad ⟨ok, e⟩
    have tight := not_or.mp miss.2
    exact two_turn band (lt_of_le_of_ne band.le miss.1) span pos reserve
      (le_of_not_gt tight.1) (le_of_not_gt tight.2)
  have win := finish (l := l) (h := h) (span n) pos reserve ok
  rw [Within] at win ⊢
  obtain ⟨L, bid, sol, hit⟩ := win
  exact ⟨L, bid, sol, fun p fit =>
    .inl ((hit p fit).resolve_right (fun falsehood => falsehood))⟩

theorem position_iff (band : Band l h) (span : ∀ i, Spans (W.atDay i) v)
    (room : 0 < mark g 0 ∧ 0 < mark g 1) (n) :
    (¬ Wins W v (menu l h) n g) ↔ Defensible l h g :=
  ⟨fun safe => of_not_not fun bad => safe (attack band span room bad n).wins,
    fun ok => defense band span room ok n⟩

theorem two_iff (band : Band l h) (span : ∀ i, Spans (W.atDay i) v)
    (room : 0 < mark g 0 ∧ 0 < mark g 1) (n) :
    Wins W v (menu l h) n g ↔ Within W v (menu l h) 2 n g :=
  ⟨fun win => attack band span room (fun ok => defense band span room ok n win) n,
    Within.wins⟩

theorem cash_iff (band : Band l h) (span : ∀ i, Spans (W.atDay i) v)
    (pos : 0 < c) (n) :
    (¬ Wins W v (menu l h) n (c, 0)) ↔
      c ≤ min (1-l) h ∧ (l = h ∨ c < 1-l ∨ c < h) := by
  have room : 0 < mark (c, 0) 0 ∧ 0 < mark (c, 0) 1 := by simp [cash, pos]
  rw [position_iff band span room, Defensible, Fits, cash, cash, le_min_iff]

theorem one_iff (band : Band l h) (span : Spans (W.atDay n) v) (pos : 0 < c) :
    (¬ Within W v (menu l h) 1 n (c, 0)) ↔ c ≤ min (1-l) h ∧ c < 1 := by
  constructor
  · intro safe
    have fit : Fits l h (c, 0) := of_not_not fun bad => safe (first_trade span pos bad)
    refine ⟨by simpa only [Fits, cash, le_min_iff] using fit, ?_⟩
    by_contra! ge
    obtain ⟨x, hx, zero⟩ := span.zero
    obtain ⟨y, hy, one⟩ := span.one
    let q : Portfolio Unit ℚ := Finsupp.single () 1
    have bound : q ∈ bounded (W.atDay n) v := by
      rw [bounded_iff]
      refine ⟨1, zero_le_one, fun w hw => ?_⟩
      change |Universal.value (v w) (Finsupp.single () 1)| ≤ 1
      rw [Universal.value_single, one_mul,
        abs_of_nonneg (span.unit w hw).1]
      exact (span.unit w hw).2
    have lt : Universal.value (v x) q < Universal.value (v y) q := by
      simp [q, zero, one]
    exact safe ((UnitStake.win bound hx hy lt).more fun _ _ => by simpa using ge)
  rintro ⟨fit, small⟩
  obtain ⟨left, right⟩ := le_min_iff.mp fit
  have room : Fits l h (c, 0) := by simpa only [Fits, cash] using And.intro left right
  exact room.one_day small band (by linarith only [left, pos]) (pos.trans_le right) span

theorem strict_delay (band : Band l h) (span : ∀ i, Spans (W.atDay i) v)
    (pos : 0 < c) (n) :
    (Wins W v (menu l h) n (c, 0) ∧ ¬ Within W v (menu l h) 1 n (c, 0)) ↔
      l < h ∧ c = 1-l ∧ c = h ∧ c < 1 := by
  have win : Wins W v (menu l h) n (c, 0) ↔
      ¬ (c ≤ min (1-l) h ∧ (l = h ∨ c < 1-l ∨ c < h)) := by
    rw [← cash_iff band span pos n, not_not]
  rw [one_iff band (span n) pos, win]
  constructor
  · rintro ⟨bad, le, lt⟩
    have miss := not_or.mp fun e => bad ⟨le, e⟩
    have both := not_or.mp miss.2
    exact ⟨lt_of_le_of_ne band.le miss.1, le_antisymm (le_min_iff.mp le).1 (le_of_not_gt both.1),
      le_antisymm (le_min_iff.mp le).2 (le_of_not_gt both.2), lt⟩
  rintro ⟨openGap, left, right, lt⟩
  exact ⟨fun h => h.2.elim openGap.ne (fun e => e.elim left.ge.not_gt right.ge.not_gt),
    le_min left.le right.le, lt⟩

end Interval

end Announcement

end Rati.LogicalInduction.Compact
