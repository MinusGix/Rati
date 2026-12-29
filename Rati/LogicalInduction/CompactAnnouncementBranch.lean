/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainSolvent

/-!
# Portfolio trees using specified observations

A bit is computed by a scalar expression taking only the values zero
and one on permitted rows. An arbitrary library specifies which bits
may be stored. At a split the trader may choose different exchanges
on the two pieces of today's menu. The only other steps are the
screened portfolio transitions of the chain test.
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

namespace Branch

open Game (capital)
open Game.Replay (Request)
open Chain (Screen Screenable Move)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {A B : Set (Φ → ℚ)} {x y : (Φ → ℚ) → ℚ}
  {H₀ : ℕ → Set ((Φ → ℚ) → ℚ)} {L M : Request Φ} {z u : Strategy Φ} {f : Family Φ}

abbrev Library (Φ : Type*) := ℕ → Set ((Φ → ℚ) → ℚ)

def Bit (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) (i : ℕ) (x : (Φ → ℚ) → ℚ) :=
  x ∈ H₀ i ∧ Scalar Φ x ∧ ∀ p ∈ D i, x p = 0 ∨ x p = 1

def cell (A : Set (Φ → ℚ)) (x : (Φ → ℚ) → ℚ) (b : ℚ) :=
  {p ∈ A | x p = b}

inductive Split (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) (i : ℕ)
    (ok : Set (Φ → ℚ) → Prop) : Set (Φ → ℚ) → Prop where
  | empty {A : Set (Φ → ℚ)} (miss : ¬ A.Nonempty) : Split D H₀ i ok A
  | leaf {A : Set (Φ → ℚ)} (good : ok A) : Split D H₀ i ok A
  | fork {x : (Φ → ℚ) → ℚ} {A : Set (Φ → ℚ)} (test : Bit D H₀ i x)
      (left : Split D H₀ i ok (cell A x 0)) (right : Split D H₀ i ok (cell A x 1)) :
      Split D H₀ i ok A

def Purchase (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) (a b : Gamble Φ ℚ) :=
  ∃ B, Screen s eval A B ∧ ∀ p ∈ B, value b p ≤ value a p

inductive Tree (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) : ℕ → Set (Φ → ℚ) → Gamble Φ ℚ → Prop where
  | empty {i : ℕ} {A : Set (Φ → ℚ)} {a : Gamble Φ ℚ} (miss : ¬ A.Nonempty) : Tree W eval D H₀ i A a
  | last {i : ℕ} {A : Set (Φ → ℚ)} {a b : Gamble Φ ℚ}
      (sol : Solvent W eval i b)
      (cheap : Purchase (W.atDay i) eval A a b) (hit : High W eval i b) :
      Tree W eval D H₀ i A a
  | buy {i : ℕ} {A : Set (Φ → ℚ)} {a b : Gamble Φ ℚ}
      (sol : Solvent W eval i b)
      (cheap : Purchase (W.atDay i) eval A a b)
      (more : Tree W eval D H₀ (i+1) (D (i+1)) b) :
      Tree W eval D H₀ i A a
  | fork {i : ℕ} {A : Set (Φ → ℚ)} {a : Gamble Φ ℚ} {x : (Φ → ℚ) → ℚ}
      (test : Bit D H₀ i x)
      (left : Tree W eval D H₀ i (cell A x 0) a) (right : Tree W eval D H₀ i (cell A x 1) a) :
      Tree W eval D H₀ i A a

/-- A partition may depend on the bid and the requested precision. -/
def Resolves (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) (n : ℕ) :=
  ∀ i ≥ n, ∀ L, Bid Φ L → ∀ ε : ℚ, 0 < ε → Split D H₀ i (fun A =>
    ∃ B, Screen (W.atDay i) eval A B ∧ ∃ p ∈ D i, ∀ r ∈ B, gain L p r ≤ ε) (D i)

def Pieces (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) (n : ℕ) :=
  ∀ i ≥ n, Split D H₀ i (fun A => Screenable (W.atDay i) eval A ∧
    Mixtures.hull A id ⊆ Game.numeric A) (D i)

theorem Split.map {X Y : Set (Φ → ℚ) → Prop} (h : Split D H₀ i X A)
    (sub : A ⊆ D i) (f : ∀ B, B ⊆ D i → B.Nonempty → X B → Y B) : Split D H₀ i Y A := by
  induction h with
  | empty miss => exact .empty miss
  | @leaf B good =>
    by_cases full : B.Nonempty
    · exact .leaf (f B sub full good)
    exact .empty full
  | fork bit _ _ l r =>
    exact .fork bit (l (fun _ hp => sub hp.1)) (r (fun _ hp => sub hp.1))

theorem Pieces.resolves (h : Pieces W eval D H₀ n) : Resolves W eval D H₀ n := by
  intro i le L bid ε pos
  apply (h i le).map (Set.Subset.refl _)
  rintro A sub full ⟨small, mix⟩
  obtain ⟨B, pass, p, hp, bound⟩ := small.answer full mix bid pos
  exact ⟨_, pass, p, sub hp, bound⟩

theorem Resolves.later (ok : Resolves W eval D H₀ n) (le : n ≤ m) : Resolves W eval D H₀ m :=
  fun i late => ok i (le.trans late)

theorem Resolves.tree (ok : Resolves W eval D H₀ n)
    (win : Wins W eval D n a) (pos : 0 < ε) :
    Tree W eval D H₀ n (D n) (a + (ε, 0)) := by
  apply win (fun i g => n ≤ i → ∀ e : ℚ, 0 < e → Tree W eval D H₀ i (D i) (g + (e, 0)))
    _ le_rfl ε pos
  rintro i g ⟨L, bid, low, success⟩ le e ep
  suffices ∀ A, Split D H₀ i (fun A => ∃ B, Screen (W.atDay i) eval A B ∧
      ∃ p ∈ D i, ∀ r ∈ B, gain L p r ≤ e/2) A → Tree W eval D H₀ i A (g + (e, 0)) from
    this (D i) (ok i le L bid _ (half_pos ep))
  intro A split
  induction split with
  | empty miss => exact .empty miss
  | fork bit _ _ l r => exact .fork bit l r
  | @leaf A good =>
    obtain ⟨B, screen, p, hp, cheap⟩ := good
    let b := next g p (L p) + (e/2, 0)
    have mark r : value b r = value (next g p (L p)) r + e/2 := by
      unfold b
      rw [value_add, value_cash]
    have sol : Solvent W eval i b := fun w hw => by
      rw [mark]
      exact add_nonneg (low p w hw) (half_pos ep).le
    have bound : Purchase (W.atDay i) eval A (g + (e, 0)) b := by
      refine ⟨B, screen, fun r fit => ?_⟩
      rw [mark, mark_next, value_add, value_cash]
      have h := cheap r fit
      unfold gain at h
      linarith only [h]
    rcases success p hp with ⟨w, hw, high⟩ | later
    · exact .last sol bound ⟨w, hw, by
        rw [mark]
        exact high.trans (lt_add_of_pos_right _ (half_pos ep))⟩
    exact .buy sol bound (later (le.trans (Nat.le_succ _)) _ (half_pos ep))

end Branch

end Announcement

end Rati.LogicalInduction.Compact
