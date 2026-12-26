/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPieceCut

/-!
# Separating the blind choices from the synchronization requirement

Without synchronization, each observation class admits its own blind
response blocks. The periods on independent pieces convert intersections
to greatest common divisors. This will let us detect a lost clock factor
by removing a single block at a time.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X A O : Type} (E : EditAction X A) (sense : X → O) (D : Set X)

/-- Use one word on each class without requiring a common finishing time. -/
def untimed : Set (D → X) :=
  {f | ∀ x, ∃ w, E.CellMatch sense D f x w}

/-- The independently replaceable pieces before synchronizing the clocks. -/
def localBlock (x : D) := block (E.untimed sense D) x

theorem blindCut_iff (B : Set D) :
    E.BlindCut sense D B ↔ Cut (E.untimed sense D) B := by
  constructor
  · intro cut f hf g hg x
    obtain ⟨u, l⟩ := hf x
    obtain ⟨v, r⟩ := hg x
    exact cut _ _ _ _ _ l r
  · intro cut x f g u v l r
    have live (w : List A) : (fun z : D => E.execute w z.val) ∈ E.untimed sense D :=
      fun _ => ⟨w, fun _ _ => rfl⟩
    obtain ⟨w, hit⟩ := cut _ (live u) _ (live v) x
    refine ⟨w, fun z hz => (hit z hz).trans ?_⟩
    by_cases mem : z ∈ B <;> simp [mem, l z hz, r z hz]

theorem blindCut_cohort (x : D) : E.BlindCut sense D (E.cohort sense D x) := by
  intro y f g u v l r
  by_cases same : E.indist sense x.val y.val
  · exact ⟨u, fun z hz => by rw [l z hz, splice_inside (show z ∈ E.cohort sense D x from
      (E.indist sense).trans same hz)]⟩
  · refine ⟨v, fun z hz => ?_⟩
    have out : z ∉ E.cohort sense D x := fun hz' =>
      same ((E.indist sense).trans hz' ((E.indist sense).symm hz))
    rw [r z hz, splice_outside out]

theorem localBlock_sub (x : D) : E.localBlock sense D x ⊆ E.cohort sense D x :=
  fun _ hz => (((E.blindCut_iff ..).mp (E.blindCut_cohort sense D x)).together hz).mp
    ((E.indist sense).refl x.val)

theorem blindCut_localBlock [Finite X] (x : D) : E.BlindCut sense D (E.localBlock sense D x) :=
  (E.blindCut_iff ..).mpr (cut_block (finiteCharacter_of_finite _) x)

variable {E sense D} {B : Set D} {x y : D}

theorem BlindCut.compl (cut : E.BlindCut sense D B) : E.BlindCut sense D Bᶜ :=
  (E.blindCut_iff ..).mpr ((E.blindCut_iff ..).mp cut).compl

theorem BlindCut.together (cut : E.BlindCut sense D B) (path : y ∈ E.localBlock sense D x) :
    x ∈ B ↔ y ∈ B := ((E.blindCut_iff ..).mp cut).together path

theorem piece_iff (z : D) :
    z.val ∈ E.piece sense D B x ↔ z ∈ E.cohort sense D x ∧ z ∈ B := by
  constructor
  · rintro ⟨y, hy, e⟩
    exact (Subtype.ext e : y = z) ▸ hy
  · exact fun hz => ⟨z, hz, rfl⟩

theorem piece_mono {U : Set D} (sub : B ⊆ U) :
    E.piece sense D B x ⊆ E.piece sense D U x := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, ⟨hz.1, sub hz.2⟩, rfl⟩

theorem piece_eq (same : E.indist sense x.val y.val) :
    E.piece sense D B x = E.piece sense D B y := by
  have eq : E.cohort sense D x = E.cohort sense D y := by
    ext z
    exact ⟨(E.indist sense).trans ((E.indist sense).symm same), (E.indist sense).trans same⟩
  rw [piece, piece, eq]

theorem piece_all (all : E.cohort sense D x ⊆ B) :
    E.piece sense D B x = E.cell sense D x.val := by
  refine Set.Subset.antisymm (E.piece_sub ..) ?_
  rintro z ⟨hz, same⟩
  exact ⟨⟨z, hz⟩, ⟨same, all (show (⟨z, hz⟩ : D) ∈ E.cohort sense D x from same)⟩, rfl⟩

variable [Nonempty A] (h : E.Restorable D)
include h

theorem Restorable.blind_coprime (cut : E.BlindCut sense D B) (x : D) :
    (E.piecePeriod sense D B x).Coprime (E.piecePeriod sense D Bᶜ x) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨w, mix⟩ := cut x (fun z => E.execute [a] z.val) (fun z => z.val) [a] []
    (fun _ _ => rfl) (fun _ _ => rfl)
  have one := h.piece_congruent (x := x) (sense := sense) (B := B) (u := [a]) (v := w)
    (fun z hz hb => by rw [mix z hz, splice_inside hb])
  have two := h.piece_congruent (x := x) (sense := sense) (B := Bᶜ) (u := w) (v := [])
    (fun z hz hb => by rw [mix z hz, splice_outside hb]; rfl)
  exact Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp
    ((one.of_dvd (Nat.gcd_dvd_left ..)).trans (two.of_dvd (Nat.gcd_dvd_right ..))))

/-- On independent pieces intersection of domains takes the gcd of
their periods. Splice a loop on the intersection with the identity. -/
theorem Restorable.piecePeriod_inter (cut : E.BlindCut sense D B) (U : Set D) (x : D) :
    E.piecePeriod sense D (B ∩ U) x =
      Nat.gcd (E.piecePeriod sense D B x) (E.piecePeriod sense D U x) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((h.piece sense B x).period_dvd (piece_mono Set.inter_subset_left))
      ((h.piece sense U x).period_dvd (piece_mono Set.inter_subset_right))
  · apply ((h.piece sense (B ∩ U) x).dvd_period_iff _).mpr
    rintro _ ⟨u, rfl, neu⟩
    obtain ⟨w, mix⟩ := cut x (fun z => E.execute u z.val) (fun z => z.val) u []
      (fun _ _ => rfl) (fun _ _ => rfl)
    have one := h.piece_congruent (x := x) (sense := sense) (B := B) (u := u) (v := w)
      (fun z hz hb => by rw [mix z hz, splice_inside hb])
    have two := h.piece_congruent (x := x) (sense := sense) (B := U) (u := w) (v := [])
      (fun z hz hu => by
        rw [mix z hz]
        by_cases hb : z ∈ B
        · rw [splice_inside hb]
          exact neu _ ⟨z, ⟨hz, hb, hu⟩, rfl⟩
        · rw [splice_outside hb]
          rfl)
    exact Nat.modEq_zero_iff_dvd.mp
      ((one.of_dvd (Nat.gcd_dvd_left ..)).trans (two.of_dvd (Nat.gcd_dvd_right ..)))

end Rati.Physics.EditAction
