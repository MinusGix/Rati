/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementLanguage

/-!
# Every finite certificate lives on a finite set of claims

Use the union of the coordinates read or traded at every node,
including every carried position. The certificate survives passage
to any intermediate language containing these claims, at the same
stake and with the same deadline.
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

theorem Keeps.safe (ok : Keeps S L) (ha : (a.2.support : Set Φ) ⊆ S)
    (low : ∀ p, Solvent W eval n (next a p (L p))) (r : S → ℚ) :
    Solvent W (pay S eval) n (next (cut S a) r (order S L r)) := by
  intro w hw
  have eq := ok.mark ha (pad S r) (eval w)
  rw [row_pad] at eq
  exact (low _ w hw).trans_eq eq.symm

theorem Keeps.gate (ok : Keeps S L) (ha : (a.2.support : Set Φ) ⊆ S)
    (hb : (b.2.support : Set Φ) ⊆ S) (p : Φ → ℚ) :
    Gate (pay S eval) T d (next (cut S a) (row S p) (order S L (row S p))) (cut S b) ↔
      Gate eval T d (next a p (L p)) b := by
  simp only [Gate, pay, ok.mark ha, Sublanguage.mark hb]

theorem Keeps.passes (ok : Keeps S L) (ha : (a.2.support : Set Φ) ⊆ S)
    (small : ∀ b ∈ B, (b.2.support : Set Φ) ⊆ S)
    (hit : Passes eval T d B (next a p (L p))) [DecidableEq (Gamble S ℚ)] :
    Passes (pay S eval) T d (B.image (cut S))
      (next (cut S a) (row S p) (order S L (row S p))) := by
  rcases hit with ⟨w, hw, hi⟩ | ⟨b, hb, gate⟩
  · exact .inl ⟨w, hw, hi.trans_eq (ok.mark ha p _).symm⟩
  exact .inr ⟨_, mem_image_of_mem _ hb, (ok.gate ha (small _ hb) p).mpr gate⟩

theorem finite_certificate (h : Certificate W eval D k n a) :
    ∃ F : Finset Φ, a.2.support ⊆ F ∧ ∀ S : Set Φ, ↑F ⊆ S →
      Certificate W (pay S eval) (menus S D) k n (cut S a) := by
  classical
  induction k generalizing n a with
  | zero => exact (show False from h).elim
  | succ k ih =>
    rw [Certificate] at h
    obtain ⟨L, T, d, B, run, low, live, pos, ready, fund, hit⟩ := h
    obtain ⟨F, small⟩ := keep_finite run
    choose! U keep works using fun b hb => ih (ready b hb)
    refine ⟨a.2.support ∪ (F ∪ B.biUnion U), subset_union_left, fun S sub => ?_⟩
    have ha : (a.2.support : Set Φ) ⊆ S := fun _ hj => sub (mem_union_left _ hj)
    have ok : Keeps S L :=
      small S fun _ hj => sub (mem_union_right _ (mem_union_left _ hj))
    have inc (b) (hb : b ∈ B) : (U b : Set Φ) ⊆ S := fun j hj =>
      sub (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨b, hb, hj⟩)))
    have inside (b) (hb : b ∈ B) : (b.2.support : Set Φ) ⊆ S :=
      fun _ hj => inc b hb (keep b hb hj)
    rw [Certificate]
    refine ⟨_, T, d, B.image (cut S), bid run S, ok.safe ha low, live, pos, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
      exact works b hb S (inc _ hb)
    · intro q v hv gate w hw
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
      have pass := ok.gate (eval := eval) (T := T) (d := d) ha (inside b hb) (pad S q)
      have eq := ok.mark ha (pad S q) (eval w)
      rw [row_pad] at pass eq
      rw [pay, mark (inside b hb), eq]
      exact fund _ b hb (pass.mp gate) w hw
    rintro _ ⟨p, hp, rfl⟩
    exact ok.passes ha inside (hit p hp)

end Sublanguage

end Announcement

end Rati.LogicalInduction.Compact
