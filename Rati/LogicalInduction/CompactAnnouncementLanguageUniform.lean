/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementLanguageCertificate
import Rati.LogicalInduction.CompactAnnouncementTranslationCredit

/-!
# Exactly what must be uniform on finite languages

The starting day and positive stake must work simultaneously
for every finite set of claims. The defending quote may depend
on the language and on the horizon. Passing all these tests
suffices on a language of any cardinality.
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

open Translation (Affine Interprets Credit joint_credit_iff)

theorem affine {Ψ : Type*} (f : Ψ → Φ) : Affine (fun p => p ∘ f) := by
  intro j
  refine ⟨(0, Finsupp.single (f j) 1), fun p => ?_⟩
  change 0 + Universal.value p (Finsupp.single (f j) 1) = p (f j)
  simp

theorem interpret (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (S : Set Φ) :
    Interprets W eval D (pay S eval) (menus S D) (fun _ => row S) :=
  ⟨fun _ => affine Subtype.val, fun _ _ _ => rfl,
    fun _ _ hp => Set.mem_image_of_mem _ hp⟩

theorem down (inc : S ⊆ R) (ok : Credit W (pay R eval) (menus R D) n c) :
    Credit W (pay S eval) (menus S D) n c := by
  let f : S → R := fun j => ⟨j.val, inc j.property⟩
  have h : Interprets W (pay R eval) (menus R D) (pay S eval) (menus S D)
      (fun _ p => p ∘ f) := by
    refine ⟨fun _ => affine f, fun _ _ _ => rfl, ?_⟩
    rintro _ _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  exact h.credit ok

def UniformCredit (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) (c : ℚ) :=
  ∀ F : Finset Φ, Credit W (pay (F : Set Φ) eval) (menus (F : Set Φ) D) n c

theorem finite_of_credit (ok : Credit W eval D n c) : UniformCredit W eval D n c :=
  fun _ => (interpret W eval D _).credit ok

theorem UniformCredit.transfer (ok : UniformCredit W eval D n c)
    (pos : 0 < d) (lt : d < c) : Credit W eval D n d := by
  have full (i) : (D i).Nonempty := by
    obtain ⟨_, p, hp, _⟩ := (ok ∅).1 i
    exact ⟨p, hp⟩
  have cap i : FiniteUpside (W.atDay i) eval Set.univ :=
    local_cap fun F => (ok F).2.1 i
  refine ⟨full, cap, pos, fun win => ?_⟩
  obtain ⟨k, test⟩ := finite_cash cap win lt
  obtain ⟨F, _, small⟩ := finite_certificate test
  have hit := small (F : Set Φ) (Set.Subset.refl _)
  rw [cut_cash] at hit
  exact (ok F).2.2.2 hit.within.wins

theorem finite_iff : Panel.Joint W eval D ↔ ∃ n c, UniformCredit W eval D n c := by
  rw [joint_credit_iff]
  constructor
  · rintro ⟨n, c, h⟩
    exact ⟨n, c, finite_of_credit h⟩
  rintro ⟨n, c, h⟩
  have pos := (h ∅).2.2.1
  exact ⟨n, c/2, h.transfer (half_pos pos) (half_lt_self pos)⟩

/-- The most local test uses a finite claim language and a finite horizon. -/
theorem local_iff : Panel.Joint W eval D ↔ (∀ i, (D i).Nonempty) ∧
    (∀ F : Finset Φ, ∀ i, FiniteUpside (W.atDay i) (pay (F : Set Φ) eval) Set.univ) ∧
    ∃ n c, 0 < c ∧ ∀ (F : Finset Φ) k,
      ¬ Within W (pay (F : Set Φ) eval) (menus (F : Set Φ) D) k n (c, 0) := by
  constructor
  · intro h
    obtain ⟨n, c, ok⟩ := joint_credit_iff.mp h
    have small := finite_of_credit ok
    exact ⟨ok.1, fun F => (small F).2.1, n, c, ok.2.2.1, fun F _ hit =>
      (small F).2.2.2 hit.wins⟩
  rintro ⟨full, cap, n, c, pos, safe⟩
  refine joint_iff.mpr (viable_iff_certificate.mpr
    ⟨full, fun i => local_cap fun F => cap F i, n, c, pos, fun k win => ?_⟩)
  obtain ⟨F, _, small⟩ := finite_certificate win
  have hit := small (F : Set Φ) (Set.Subset.refl _)
  rw [cut_cash] at hit
  exact safe F _ hit.within

end Sublanguage

end Announcement

end Rati.LogicalInduction.Compact
