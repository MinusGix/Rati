/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementWait
import Rati.LogicalInduction.CompactAnnouncementTranscript

/-!
# Restriction to a sublanguage

Keep the projections of entire permitted rows. Padding a restricted
row with zeros outside the language supplies a rational input to an
order expression. Only coordinates actually used by the order and
its mark need to be retained.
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

def row (S : Set Φ) (p : Φ → ℚ) : S → ℚ := fun j => p j.val

def pay (S : Set Φ) (eval : World → Φ → ℚ) (w : World) := row S (eval w)

def menus (S : Set Φ) (D : ℕ → Set (Φ → ℚ)) (i : ℕ) : Set (S → ℚ) := row S '' D i

noncomputable def pad (S : Set Φ) (p : S → ℚ) : Φ → ℚ := by
  classical
  exact fun j => if h : j ∈ S then p ⟨j, h⟩ else 0

theorem row_pad (p : S → ℚ) : row S (pad S p) = p := by
  funext j
  simp [row, pad, j.property]

theorem pad_row (p : Φ → ℚ) (j : Φ) (hj : j ∈ S) : pad S (row S p) j = p j := by
  simp [row, pad, hj]

noncomputable def trim (S : Set Φ) (q : Portfolio Φ ℚ) : Portfolio S ℚ :=
  Finsupp.subtypeDomain (· ∈ S) q

noncomputable def cut (S : Set Φ) (a : Gamble Φ ℚ) : Gamble S ℚ := (a.1, trim S a.2)

theorem trim_add (S : Set Φ) (q v : Portfolio Φ ℚ) :
    trim S (q+v) = trim S q + trim S v := Finsupp.subtypeDomain_add

theorem trim_smul (S : Set Φ) (c : ℚ) (q : Portfolio Φ ℚ) :
    trim S (c • q) = c • trim S q := by ext; rfl

theorem cost (small : (q.support : Set Φ) ⊆ S) (p : Φ → ℚ) :
    Universal.value (row S p) (trim S q) = Universal.value p q :=
  Finsupp.sum_subtypeDomain_index (p := (· ∈ S)) (h := fun j r => r * p j)
    (fun _ h => small h)

theorem mark (small : (a.2.support : Set Φ) ⊆ S) (p : Φ → ℚ) :
    value (cut S a) (row S p) = value a p := congrArg (a.1 + ·) (cost small p)

theorem cut_cash (S : Set Φ) (c : ℚ) : cut S (c, 0) = (c, 0) := by
  simp [cut, trim]

theorem local_cap (cap : ∀ F : Finset Φ,
    FiniteUpside s (pay (F : Set Φ) eval) Set.univ) :
    FiniteUpside s eval Set.univ := by
  intro q _ b low
  let F : Set Φ := q.support
  have eq (w : World) : Universal.value (pay F eval w) (trim F q) = Universal.value (eval w) q :=
    cost (Set.Subset.refl _) _
  obtain ⟨C, ok⟩ := cap q.support (trim F q) (Set.mem_univ _) b
    fun w hw => (low w hw).trans_eq (eq w).symm
  exact ⟨C, fun w hw => (eq w).ge.trans (ok w hw)⟩

theorem scalar (h : Scalar Φ x) (S : Set Φ) : Scalar S (fun p => x (pad S p)) := by
  induction h with
  | const => exact .const _
  | price i =>
    by_cases hi : i ∈ S
    · simpa only [pad, dite_eq_left hi] using (Scalar.price (Φ := S) ⟨i, hi⟩)
    simpa only [pad, dite_eq_right hi] using (Scalar.const (Φ := S) 0)
  | add _ _ l r => exact l.add r
  | max _ _ l r => exact l.max r
  | mul _ _ l r => exact l.mul r
  | safeInv _ r => exact r.safeInv

noncomputable def order (S : Set Φ) (L : Request Φ) : Request S :=
  fun p => trim S (L (pad S p))

theorem bid (h : Bid Φ L) (S : Set Φ) : Bid S (order S L) := by
  unfold order
  induction h with
  | fixed => exact .fixed _
  | add _ _ l r =>
    simp only [trim_add]
    exact l.add r
  | scale x _ t =>
    simp only [trim_smul]
    exact t.scale (scalar x S)

/-- Both the quantities and their support matter. -/
def Keeps (S : Set Φ) (L : Request Φ) :=
  (∀ p, ((L p).support : Set Φ) ⊆ S) ∧ ∀ p, L (pad S (row S p)) = L p

theorem keep_finite (ok : Bid Φ L) :
    ∃ F : Finset Φ, ∀ S : Set Φ, ↑F ⊆ S → Keeps S L := by
  classical
  obtain ⟨F, low⟩ := ok.finite
  obtain ⟨G, read⟩ := ok.input
  refine ⟨F ∪ G, fun S large => ⟨fun p _ hj => ?_, fun p => ?_⟩⟩
  · exact large (mem_union_left _ (low p hj))
  exact read _ _ (fun j hj => pad_row p j (large (mem_union_right _ hj)))

theorem Keeps.post (ok : Keeps S L) (ha : (a.2.support : Set Φ) ⊆ S) (p : Φ → ℚ) :
    ((next a p (L p)).2.support : Set Φ) ⊆ S := by
  classical
  intro j hj
  change j ∈ (a.2 + L p).support at hj
  exact (mem_union.mp (Finsupp.support_add hj)).elim (fun h => ha h) (fun h => ok.1 p h)

theorem Keeps.post_eq (ok : Keeps S L) (a : Gamble Φ ℚ) (p : Φ → ℚ) :
    Announcement.next (cut S a) (row S p) (order S L (row S p)) =
      cut S (Announcement.next a p (L p)) := by
  simp only [order, ok.2 p, Announcement.next, cut, trade, Prod.fst_add, Prod.snd_add,
    trim_add, cost (ok.1 p), Prod.mk_add_mk]

theorem Keeps.mark (ok : Keeps S L) (ha : (a.2.support : Set Φ) ⊆ S) (p r : Φ → ℚ) :
    value (Announcement.next (cut S a) (row S p) (order S L (row S p))) (row S r) =
      value (Announcement.next a p (L p)) r := by
  rw [ok.post_eq, Sublanguage.mark (ok.post ha p)]

end Sublanguage

end Announcement

end Rati.LogicalInduction.Compact
