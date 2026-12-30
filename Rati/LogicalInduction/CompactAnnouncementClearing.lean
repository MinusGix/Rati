/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementTranslationCredit

/-!
# Clearing a single announced order

If the market can limit the gain of each announced order to
any positive tolerance, it can defend every stake below one.
The rational approximate fixed point theorem supplies such
quotes throughout the unit cube.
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

variable {A : Set (Φ → ℚ)} {s₀ : Set World}

def box (Φ : Type*) : Set (Φ → ℚ) := {p | ∀ j, 0 ≤ p j ∧ p j ≤ 1}

def Clears (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  ∀ L, Bid Φ L → ∀ ε : ℚ, 0 < ε → ∃ p ∈ A,
    ∀ w ∈ s, Universal.value (eval w) (L p) - Universal.value p (L p) ≤ ε

theorem Clears.nonempty (h : Clears s eval A) : A.Nonempty := by
  obtain ⟨p, hp, _⟩ := h _ (.fixed 0) 1 one_pos
  exact ⟨p, hp⟩

theorem Clears.weaken (h : Clears s eval A) (small : s₀ ⊆ s) {B : Set (Φ → ℚ)}
    (large : A ⊆ B) : Clears s₀ eval B := by
  intro L run ε pos
  obtain ⟨p, hp, low⟩ := h L run ε pos
  exact ⟨p, large hp, fun w hw => low w (small hw)⟩

theorem Clears.defend (clear : ∀ i ≥ n, Clears (W.atDay i) eval (D i))
    (lt : c < 1) (small : ∀ w ∈ W.atDay n, value a (eval w) ≤ c) :
    ¬ Wins W eval D n a := by
  intro win
  apply win (fun i b => n ≤ i → ∀ d : ℚ, d < 1 →
    (∀ w ∈ W.atDay i, value b (eval w) ≤ d) → False) _ le_rfl c lt small
  rintro i b ⟨L, run, _, hit⟩ le d room paid
  let e := (1 - d) / 2
  obtain ⟨p, hp, cost⟩ := clear i le L run e (half_pos (sub_pos.mpr room))
  have bound w (hw : w ∈ W.atDay i) : value (next b p (L p)) (eval w) ≤ d + e := by
    rw [mark_next]
    exact add_le_add (paid w hw) (cost w hw)
  have enough : d + e < 1 := by unfold e; linarith only [room]
  rcases hit _ hp with ⟨w, hw, gt⟩ | later
  · exact gt.not_ge ((bound w hw).trans enough.le)
  exact later (le.trans (Nat.le_succ _)) _ enough fun w hw => bound w (W.anti (Nat.le_succ _) hw)

theorem Clears.credit (clear : ∀ i, Clears (W.atDay i) eval (D i))
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (n) (pos : 0 < c) (lt : c < 1) : Translation.Credit W eval D n c :=
  ⟨fun i => (clear i).nonempty, cap, pos,
    Clears.defend (fun i _ => clear i) lt fun _ _ => by simp⟩

theorem box_clears (unit : ∀ w ∈ s, eval w ∈ box Φ) : Clears s eval (box Φ) := by
  classical
  intro L run ε pos
  obtain ⟨z, rank, eq⟩ := run.compile 0
  have same p : z.toPortfolio (fun _ => p) = L p := eq _
  have supp p (_ : p ∈ box Φ) : (L p).support ⊆ z.dayClaims 0 := by
    rw [← same]
    exact (z.toPortfolio_support_subset _).trans subset_union_left
  have size p (hp : p ∈ box Φ) (j) (_ : j ∈ z.dayClaims 0) : |L p j| ≤ z.l1Bound := by
    rw [← same]
    exact z.abs_toPortfolio_le_l1Bound (fun _ => hp) _
  have lip p q (hp : p ∈ box Φ) (hq : q ∈ box Φ)
      (δ : ℚ) (nn : 0 ≤ δ) (near : ∀ j ∈ z.dayClaims 0, |p j - q j| ≤ δ)
      (j) (_ : j ∈ z.dayClaims 0) : |L p j - L q j| ≤ z.lip * δ := by
    rw [← same, ← same]
    exact z.abs_toPortfolio_sub_le 0 (fun _ => hp) (fun _ => hq) rank
      (fun _ h => (Nat.not_lt_zero _ h).elim) nn near j
  obtain ⟨p, hp, profit⟩ := Existence.exists_marketMaker_day eval (z.dayClaims 0) L
    z.l1Bound z.lip z.lip_nonneg supp size lip ε pos 0
  refine ⟨p, hp, fun w hw => ?_⟩
  simpa only [Universal.profit_value] using profit w (unit w hw)

theorem box_cap (unit : ∀ w ∈ s, eval w ∈ box Φ) : FiniteUpside s eval Set.univ := by
  apply Universal.finiteUpside_of_bounded
  exact fun j => ⟨1, fun w hw => by
    rw [abs_of_nonneg (unit w hw j).1]
    exact (unit w hw j).2⟩

theorem box_credit (unit : ∀ w ∈ W.atDay 0, eval w ∈ box Φ)
    (n) (pos : 0 < c) (lt : c < 1) :
    Translation.Credit W eval (fun _ => box Φ) n c := by
  have all i w (hw : w ∈ W.atDay i) := unit w (W.anti (Nat.zero_le i) hw)
  exact Clears.credit (fun i => box_clears (all i)) (fun i => box_cap (all i)) n pos lt

end Announcement

end Rati.LogicalInduction.Compact
