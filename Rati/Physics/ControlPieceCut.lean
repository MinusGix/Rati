/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPieceClock

/-!
# All independent cuts from single-class tests and clocks

Given local splices, take any implementing words. The period equation
makes their phases compatible. Use the Chinese remainder theorem and
the diagnostic construction to realize the requested combination.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X A O : Type} {E : EditAction X A} {sense : X → O} {D : Set X}
  {B : Set D} [Nonempty A] [Finite X] (h : E.Restorable D)
include h

/-- A complete test for arbitrary independent cuts. Each observation
class contributes one blind response table. For each pair of different
classes compare only the periods of the full classes and their pieces. -/
theorem Restorable.cut_iff_pieces (sense : X → O) (B : Set D) :
    Cut (E.results sense D) B ↔ E.BlindCut sense D B ∧ E.ClockCut sense D B := by
  refine ⟨fun cut => ⟨blindCut_of_cut cut, h.clockCut cut⟩, ?_⟩
  rintro ⟨blind, clocks⟩ f hf g hg
  obtain ⟨m, l⟩ := (h.results_iff sense f).mp hf
  obtain ⟨n, r⟩ := (h.results_iff sense g).mp hg
  choose u left hitL using l
  choose v right hitR using r
  choose w ok using fun x => blind x f g (u x) (v x) (hitL x) (hitR x)
  have lphase (x) : (w x).length ≡ m [MOD E.piecePeriod sense D B x] := by
    apply Nat.ModEq.trans _ ((left x).of_dvd (h.piecePeriod_dvd sense B x))
    exact h.piece_congruent fun z hz mem => by rw [ok x z hz, splice_inside mem, hitL x z hz]
  have rphase (x) : (w x).length ≡ n [MOD E.piecePeriod sense D Bᶜ x] := by
    apply Nat.ModEq.trans _ ((right x).of_dvd (h.piecePeriod_dvd sense Bᶜ x))
    exact h.piece_congruent fun z hz mem => by rw [ok x z hz, splice_outside mem, hitR x z hz]
  have same (x y) :
      (w x).length ≡ (w y).length [MOD Nat.gcd (E.pace sense D x) (E.pace sense D y)] := by
    by_cases eq : E.indist sense x.val y.val
    · exact (h.phase_unique (ok x) ((ok y).trans ((E.indist sense).symm eq))).of_dvd
        (Nat.gcd_dvd_left ..)
    · rw [clocks x y eq]
      exact Nat.mod_lcm
        (((lphase x).of_dvd (Nat.gcd_dvd_left ..)).trans
          ((lphase y).of_dvd (Nat.gcd_dvd_right ..)).symm)
        (((rphase x).of_dvd (Nat.gcd_dvd_left ..)).trans
          ((rphase y).of_dvd (Nat.gcd_dvd_right ..)).symm)
  obtain ⟨k, eq⟩ := common_clock (E.pace sense D) (fun x => (w x).length)
    (fun x => (h.cell sense x.val).period_spec.1) same
  exact (h.results_iff sense _).mpr ⟨k, fun x => ⟨_, (eq x).symm, ok x⟩⟩

end Rati.Physics.EditAction
