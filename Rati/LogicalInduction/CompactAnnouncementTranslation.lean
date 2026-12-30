/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementFinite

/-!
# Interpreting a claim as a portfolio with cash

Allow a different interpretation at each date. It must preserve
payoffs on all worlds still live at that date and send allowed
rows to allowed rows. The market can use the new language without
changing the critical stake, provided the translation also works
in reverse.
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

namespace Translation

open Game.Replay (Request)

variable {Ψ : Type*} {v : World → Ψ → ℚ} {E : ℕ → Set (Ψ → ℚ)}
  {R : ℕ → (Φ → ℚ) → Ψ → ℚ} {r : (Φ → ℚ) → Ψ → ℚ}
  {x : (Ψ → ℚ) → ℚ} {L : Request Ψ} {k : ℕ} {u : Gamble Ψ ℚ}

def Affine (r : (Φ → ℚ) → Ψ → ℚ) :=
  ∀ j, ∃ a : Gamble Φ ℚ, ∀ p, value a p = r p j

structure Interprets (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (v : World → Ψ → ℚ) (E : ℕ → Set (Ψ → ℚ))
    (R : ℕ → (Φ → ℚ) → Ψ → ℚ) : Prop where
  affine : ∀ i, Affine (R i)
  live : ∀ i, ∀ w ∈ W.atDay i, R i (eval w) = v w
  fits : ∀ i, ∀ p ∈ D i, R i p ∈ E i

theorem Affine.book (h : Affine r) (q : Portfolio Ψ ℚ) :
    ∃ a : Gamble Φ ℚ, ∀ p, value a p = Universal.value (r p) q := by
  choose legs eq using h
  refine ⟨∑ j ∈ q.support, q j • legs j, fun p => ?_⟩
  simp only [value_sum, value_scale, eq, Universal.value, Finsupp.sum]

theorem Affine.scalar (h : Affine r) (t : Scalar Ψ x) : Scalar Φ (fun p => x (r p)) := by
  induction t with
  | const => exact .const _
  | price j =>
    obtain ⟨a, eq⟩ := h j
    simp only [← eq]
    exact (Scalar.const a.1).add (.cost a.2)
  | add _ _ l s => exact l.add s
  | mul _ _ l s => exact l.mul s
  | max _ _ l s => exact l.max s
  | safeInv _ l => exact l.safeInv

theorem Affine.bid (h : Affine r) (bid : Bid Ψ L) :
    ∃ M, Bid Φ M ∧ ∀ p t,
      Universal.value t (M p) - Universal.value p (M p) =
      Universal.value (r t) (L (r p)) - Universal.value (r p) (L (r p)) := by
  induction bid with
  | fixed q =>
    obtain ⟨a, eq⟩ := h.book q
    refine ⟨_, .fixed a.2, fun p t => ?_⟩
    rw [← eq, ← eq]
    exact (add_sub_add_left_eq_sub (Universal.value t a.2) (Universal.value p a.2) a.1).symm
  | add _ _ l s =>
    obtain ⟨M, run, lm⟩ := l
    obtain ⟨N, ok, sn⟩ := s
    refine ⟨_, run.add ok, fun p t => ?_⟩
    simp only [Universal.value_add, add_sub_add_comm, lm, sn]
  | scale scalar _ ih =>
    obtain ⟨M, run, eq⟩ := ih
    refine ⟨_, run.scale (h.scalar scalar), fun p t => ?_⟩
    simp only [Universal.value_smul, ← mul_sub, eq]

theorem Interprets.cap (h : Interprets W eval D v E R)
    (ok : FiniteUpside (W.atDay n) eval Set.univ) :
    FiniteUpside (W.atDay n) v Set.univ := by
  intro q _ c floor
  obtain ⟨a, eq⟩ := (h.affine n).book q
  have same w (hw : w ∈ W.atDay n) :
      a.1 + Universal.value (eval w) a.2 = Universal.value (v w) q := by
    rw [← h.live n w hw]
    exact eq _
  obtain ⟨K, high⟩ := ok a.2 (Set.mem_univ _) (c - a.1) fun w hw =>
    sub_le_iff_le_add'.mpr ((floor w hw).trans_eq (same w hw).symm)
  exact ⟨a.1 + K, fun w hw => (same w hw).ge.trans (add_le_add_right (high w hw) _)⟩

def Matches (W : WorldStream World) (eval : World → Φ → ℚ) (v : World → Ψ → ℚ)
    (n : ℕ) (u : Gamble Ψ ℚ) (a : Gamble Φ ℚ) :=
  ∀ w ∈ W.atDay n, value a (eval w) = value u (v w)

theorem Interprets.turn (h : Interprets W eval D v E R)
    {X : ℕ → Gamble Ψ ℚ → Prop} {Y : ℕ → Gamble Φ ℚ → Prop}
    (hit : Turn W v E X n u) (match₀ : Matches W eval v n u a)
    (lift : ∀ t b, X (n + 1) t → Matches W eval v (n + 1) t b → Y (n + 1) b) :
    Turn W eval D Y n a := by
  obtain ⟨L, rule, low, win⟩ := hit
  obtain ⟨M, bid, eq⟩ := (h.affine n).bid rule
  have same p : Matches W eval v n (next u (R n p) (L (R n p))) (next a p (M p)) := by
    intro w hw
    rw [mark_next, mark_next, match₀ w hw, eq, h.live n w hw]
  refine ⟨M, bid, fun p w hw => (low _ w hw).trans_eq (same p w hw).symm, fun p hp => ?_⟩
  rcases win _ (h.fits n p hp) with ⟨w, hw, gt⟩ | rest
  · exact .inl ⟨w, hw, gt.trans_eq (same p w hw).symm⟩
  exact .inr (lift _ _ rest fun w hw => same p w (W.anti (Nat.le_succ n) hw))

end Translation

end Announcement

end Rati.LogicalInduction.Compact
