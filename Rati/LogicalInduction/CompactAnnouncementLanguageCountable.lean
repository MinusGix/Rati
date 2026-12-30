/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementLanguageUniform

/-!
# Countably many coordinates retain a win at the exact stake

Each bid has only countably many possible resulting positions,
even on an uncountable price space. Group branches by that
position. This works at an exact critical stake, including wins
which have no finite horizon.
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

namespace Sublanguage

open Universal (value_congr)
open Game.Replay (Request)

variable {S R U : Set Φ} {F : Finset Φ}
  {x : (Φ → ℚ) → ℚ} {L : Request Φ} {q : Portfolio Φ ℚ}
  {T : Finset World} {B : Finset (Gamble Φ ℚ)} {k l : ℕ}

theorem range_countable {I : Type*} {f : (Φ → ℚ) → I} (read : FiniteInput f) :
    (Set.range f).Countable := by
  classical
  obtain ⟨F, agree⟩ := read
  let g : (F → ℚ) → I := fun q => f (pad (F : Set Φ) q)
  apply (Set.countable_range g).mono
  rintro _ ⟨p, rfl⟩
  exact ⟨row (F : Set Φ) p, agree _ _ fun j hj => pad_row p j hj⟩

def Captures (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (n : ℕ) (a : Gamble Φ ℚ) :=
  ∃ U : Set Φ, U.Countable ∧ ∀ S ⊇ U, Wins W (pay S eval) (menus S D) n (cut S a)

theorem countable_win (win : Wins W eval D n a) : Captures W eval D n a := by
  classical
  apply win (Captures W eval D)
  rintro i b ⟨L, run, low, hit⟩
  choose! U small keeps using (fun t (h : Captures W eval D (i+1) t) => h)
  obtain ⟨F, read⟩ := keep_finite run
  let out p := next b p (L p)
  let T := {t | t ∈ Set.range out ∧ Captures W eval D (i+1) t}
  have count : T.Countable := (range_countable (run.record b)).mono fun _ h => h.1
  let A := (b.2.support : Set Φ) ∪ (F : Set Φ) ∪ ⋃ t ∈ T, U t
  have few : A.Countable := (b.2.support.countable_toSet.union F.countable_toSet).union
    (count.biUnion fun t ht => small t ht.2)
  refine ⟨A, few, fun S sub => ?_⟩
  have ha : (b.2.support : Set Φ) ⊆ S := fun _ hj => sub (.inl (.inl hj))
  have ok := read S fun _ hj => sub (.inl (.inr hj))
  apply Wins.play
  refine ⟨_, bid run S, ok.safe ha low, ?_⟩
  rintro _ ⟨p, fit, rfl⟩
  rcases hit p fit with ⟨w, hw, gt⟩ | nextDay
  · exact .inl ⟨w, hw, gt.trans_eq (ok.mark ha p _).symm⟩
  rw [ok.post_eq]
  have mem : out p ∈ T := ⟨⟨p, rfl⟩, nextDay⟩
  exact .inr (keeps (out p) nextDay S fun _ hj => sub
    (.inr (Set.mem_iUnion₂.mpr ⟨out p, mem, hj⟩)))

end Sublanguage

end Announcement

end Rati.LogicalInduction.Compact
