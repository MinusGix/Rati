/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlClockLoss

/-!
# The exact edges contributed by synchronization

No clock factor shared between two classes may be lost by deleting
opposite blocks of the proposed cut. Combine this with the local blind
tests to characterize every independent cut.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X A O : Type} {E : EditAction X A} {sense : X → O} {D : Set X} {B : Set D}
  {x y : D} [Nonempty A] [Finite X] (h : E.Restorable D)
include h

private theorem no_link (cut : Cut (E.results sense D) B) (hx : x ∈ B) (hy : y ∉ B) :
    ¬ E.timeLink sense D x y := by
  rintro ⟨ne, lost⟩
  have blind := blindCut_of_cut cut
  have subL : Bᶜ ⊆ (E.localBlock sense D x)ᶜ :=
    fun _ out mem => out ((blind.together mem).mp hx)
  have subR : B ⊆ (E.localBlock sense D y)ᶜ :=
    fun _ inside mem => hy ((blind.together mem).mpr inside)
  have l : E.piecePeriod sense D Bᶜ x ∣ E.residualPeriod sense D x :=
    (h.piece sense _ x).period_dvd (piece_mono subL)
  have r : E.piecePeriod sense D B y ∣ E.residualPeriod sense D y :=
    (h.piece sense _ y).period_dvd (piece_mono subR)
  apply lost
  rw [h.clockCut cut x y ne]
  exact Nat.lcm_dvd (((Nat.gcd_dvd_right ..).trans r).trans (Nat.dvd_lcm_right ..))
    (((Nat.gcd_dvd_left ..).trans l).trans (Nat.dvd_lcm_left ..))

private theorem opposite (cut : E.BlindCut sense D B)
    (closed : ∀ i j, E.timeLink sense D i j → (i ∈ B ↔ j ∈ B))
    (ne : ¬ E.indist sense x.val y.val) :
    Nat.gcd (E.pace sense D x) (E.pace sense D y) ∣
      Nat.lcm (E.piecePeriod sense D Bᶜ x) (E.piecePeriod sense D B y) := by
  apply h.remove_blocks cut (h.piece sense B y).period_spec.1 (Nat.gcd_dvd_left ..)
  intro i hi
  rw [Nat.lcm_comm]
  have pos := (h.piece sense (E.localBlock sense D i)ᶜ x).period_spec.1
  have step := h.remove_blocks (x := y) cut.compl
    (k := E.piecePeriod sense D (E.localBlock sense D i)ᶜ x) pos
    (Nat.gcd_dvd_right (E.pace sense D x) (E.pace sense D y))
  rw [compl_compl] at step
  apply step
  intro j hj
  by_cases l : E.indist sense x.val i.val
  · by_cases r : E.indist sense y.val j.val
    · rw [residual_eq l, residual_eq r, pace_eq l, pace_eq r, Nat.lcm_comm]
      by_contra lost
      have diff : ¬ E.indist sense i.val j.val := fun same =>
        ne ((E.indist sense).trans ((E.indist sense).trans l same) ((E.indist sense).symm r))
      exact hj ((closed i j ⟨diff, lost⟩).mp hi)
    · rw [residual_full r]
      exact (Nat.gcd_dvd_right ..).trans (Nat.dvd_lcm_left ..)
  · rw [residual_full l]
    exact (Nat.gcd_dvd_left ..).trans (Nat.dvd_lcm_right ..)

omit h [Nonempty A] [Finite X] in
private theorem crossing {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ab : a.Coprime b) (cd : c.Coprime d) :
    Nat.gcd (Nat.lcm b c) (Nat.lcm a d) =
      Nat.lcm (Nat.gcd a c) (Nat.gcd b d) := by
  rw [clock_distribute hb hc (Nat.lcm_pos ha hd), Nat.gcd_comm b, Nat.gcd_comm c,
    clock_distribute ha hd hb, clock_distribute ha hd hc,
    ab.gcd_eq_one, cd.symm.gcd_eq_one, Nat.lcm_one_right,
    Nat.lcm_eq_right (one_dvd _), Nat.gcd_comm d, Nat.lcm_comm]

private theorem clocks_of_links (cut : E.BlindCut sense D B)
    (closed : ∀ i j, E.timeLink sense D i j → (i ∈ B ↔ j ∈ B)) :
    E.ClockCut sense D B := by
  intro x y ne
  have l := opposite h cut closed ne
  have r := opposite h cut.compl (fun i j link => not_congr (closed i j link)) ne
  rw [compl_compl] at r
  apply Nat.dvd_antisymm
  · have eq := crossing (a := E.piecePeriod sense D B x) (b := E.piecePeriod sense D Bᶜ x)
      (c := E.piecePeriod sense D B y) (d := E.piecePeriod sense D Bᶜ y)
      (h.piece sense B x).period_spec.1 (h.piece sense Bᶜ x).period_spec.1
      (h.piece sense B y).period_spec.1 (h.piece sense Bᶜ y).period_spec.1
      (h.blind_coprime cut x) (h.blind_coprime cut y)
    rw [← eq]
    exact Nat.dvd_gcd l r
  · have part (U : Set D) :
        Nat.gcd (E.piecePeriod sense D U x) (E.piecePeriod sense D U y) ∣
          Nat.gcd (E.pace sense D x) (E.pace sense D y) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (h.piecePeriod_dvd sense U x))
        ((Nat.gcd_dvd_right ..).trans (h.piecePeriod_dvd sense U y))
    exact Nat.lcm_dvd (part _) (part _)

/-- A division works iff it respects both kinds of edges. -/
theorem Restorable.cut_iff_links (sense : X → O) (B : Set D) :
    Cut (E.results sense D) B ↔ E.BlindCut sense D B ∧
      ∀ i j, E.timeLink sense D i j → (i ∈ B ↔ j ∈ B) := by
  constructor
  · intro cut
    refine ⟨blindCut_of_cut cut, fun i j link => ?_⟩
    exact ⟨fun hi => by_contra fun hj => no_link h cut hi hj link,
      fun hj => by_contra fun hi => no_link h cut.compl hi (not_not.mpr hj) link⟩
  · rintro ⟨blind, closed⟩
    exact (h.cut_iff_pieces sense B).mpr ⟨blind, clocks_of_links h blind closed⟩


/-- First find each class's blind blocks. Then join only those blocks
that lose the same shared clock factor when omitted. -/
theorem Restorable.block_iff_links (sense : X → O) (i j : D) :
    j ∈ block (E.results sense D) i ↔ Relation.EqvGen
      (fun x y => y ∈ E.localBlock sense D x ∨ E.timeLink sense D x y) i j := by
  rw [block_iff (finiteCharacter_of_finite _)]
  let link := fun x y => y ∈ E.localBlock sense D x ∨ E.timeLink sense D x y
  constructor
  · intro together
    let B := {x | Relation.EqvGen link i x}
    have same (x y) (edge : link x y) : x ∈ B ↔ y ∈ B :=
      ⟨fun p => .trans _ _ _ p (.rel _ _ edge), fun p => .trans _ _ _ p (.symm _ _ (.rel _ _ edge))⟩
    have blind : E.BlindCut sense D B := by
      rw [blindCut_iff, cut_iff (finiteCharacter_of_finite _)]
      exact fun x hx y path => (same x y (.inl path)).mp hx
    have cut := (h.cut_iff_links sense B).mpr ⟨blind, fun x y e => same x y (.inr e)⟩
    exact (together B cut).mp (.refl i)
  · intro path B cut
    obtain ⟨blind, time⟩ := (h.cut_iff_links sense B).mp cut
    induction path with
    | rel x y edge => exact edge.elim blind.together (time x y)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ l r => exact l.trans r

end Rati.Physics.EditAction
