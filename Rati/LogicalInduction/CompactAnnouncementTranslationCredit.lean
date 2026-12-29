/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementTranslation
import Rati.LogicalInduction.CompactAnnouncementCriterion
import Rati.LogicalInduction.CompactAnnouncementWait

/-!
# Transporting capital through a change of language

Translating a bid preserves its gains exactly on all live worlds.
Every defense therefore transfers at the same cash stake even
when the recipes for the new claims change over time.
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

theorem Interprets.wins (h : Interprets W eval D v E R)
    (win : Wins W v E n u) (same : Matches W eval v n u a) : Wins W eval D n a := by
  apply win (fun i t => ∀ b, Matches W eval v i t b → Wins W eval D i b) _ a same
  intro i t hit b copy
  exact Wins.play (h.turn hit copy fun _ _ go eq => go _ eq)

theorem Interprets.within (h : Interprets W eval D v E R)
    (win : Within W v E k n u) (same : Matches W eval v n u a) : Within W eval D k n a := by
  induction k generalizing n u a with
  | zero => exact (show False from win).elim
  | succ k ih =>
    rw [Within] at win ⊢
    exact h.turn win same fun _ _ go eq => ih go eq

def Credit (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) (c : ℚ) :=
  (∀ i, (D i).Nonempty) ∧ (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧
    0 < c ∧ ¬ Wins W eval D n (c, 0)

theorem joint_credit_iff : Panel.Joint W eval D ↔ ∃ n c, Credit W eval D n c := by
  rw [joint_iff]
  exact ⟨fun ⟨ok, cap, n, c, pos, safe⟩ => ⟨n, c, ok, cap, pos, safe⟩,
    fun ⟨n, c, ok, cap, pos, safe⟩ => ⟨ok, cap, n, c, pos, safe⟩⟩

theorem Interprets.credit (h : Interprets W eval D v E R) (ok : Credit W eval D n c) :
    Credit W v E n c := by
  obtain ⟨full, cap, pos, safe⟩ := ok
  refine ⟨fun i => ?_, fun i => h.cap (cap i), pos, fun win =>
    safe (h.wins win fun _ _ => rfl)⟩
  obtain ⟨p, fit⟩ := full i
  exact ⟨R i p, h.fits i p fit⟩

theorem Interprets.joint (h : Interprets W eval D v E R) (ok : Panel.Joint W eval D) :
    Panel.Joint W v E := by
  obtain ⟨n, c, safe⟩ := joint_credit_iff.mp ok
  exact joint_credit_iff.mpr ⟨n, c, h.credit safe⟩

theorem Credit.later (ok : Credit W eval D n c) (le : n ≤ m) :
    Credit W eval D m c :=
  ⟨ok.1, ok.2.1, ok.2.2.1, start_later ok.2.2.2 ok.2.2.1 le⟩

theorem Credit.less (ok : Credit W eval D n c) (pos : 0 < d) (le : d ≤ c) :
    Credit W eval D n d :=
  ⟨ok.1, ok.2.1, pos, fun hit =>
    ok.2.2.2 (hit.more fun _ _ => by simpa using le)⟩

end Translation

end Announcement

end Rati.LogicalInduction.Compact
