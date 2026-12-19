/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPiece

/-!
# Which clocks must survive a cut?

The period on an entire observation class can contain information
invisible on both of its parts. Whenever a second class shares this
clock, an independent cut must retain every shared prime power on the
same side of the cut in the two classes.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X A O : Type} (E : EditAction X A) (sense : X → O) (D : Set X)

/-- In each pair of distinct classes, every shared clock factor must
still be present on a common side of the cut. -/
def ClockCut (B : Set D) : Prop :=
  ∀ x y : D, ¬ E.indist sense x.val y.val →
    Nat.gcd (E.pace sense D x) (E.pace sense D y) =
      Nat.lcm (Nat.gcd (E.piecePeriod sense D B x) (E.piecePeriod sense D B y))
        (Nat.gcd (E.piecePeriod sense D Bᶜ x) (E.piecePeriod sense D Bᶜ y))

variable {E sense D} {B : Set D} {x y : D}

private theorem same_other (ne : ¬ E.indist sense x.val y.val)
    (u v : List A) (len : u.length = v.length) :
    E.PairFits sense D
      (splice (E.cohort sense D x) (fun z => E.execute u z.val) (fun z => E.execute v z.val))
      x y := by
  refine ⟨u, v, len, fun z hz => by rw [splice_inside hz], fun z hz => ?_⟩
  have out : z ∉ E.cohort sense D x :=
    fun mem => ne ((E.indist sense).trans mem ((E.indist sense).symm hz))
  rw [splice_outside out]

variable [Nonempty A] [Finite X] (h : E.Restorable D)
include h

/-- Run two words of equal length on one class, each neutral on its
own side. Leave the second class the same in both experiments. The splice
fixes the first class, so the duration must vanish on the shared clock. -/
private theorem shared_dvd_duration (cut : Cut (E.results sense D) B)
    (ne : ¬ E.indist sense x.val y.val) {n : ℕ}
    (left : E.Neutral (E.piece sense D B x) n)
    (right : E.Neutral (E.piece sense D Bᶜ x) n) :
    Nat.gcd (E.pace sense D x) (E.pace sense D y) ∣ n := by
  obtain ⟨u, rfl, l⟩ := left
  obtain ⟨v, len, r⟩ := right
  have mix := (h.cut_pairs_iff sense B).mp cut x y _ _
    (same_other ne u u rfl) (same_other ne v u len)
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.symm
  apply h.compatible_times (u := []) (v := u) mix
  · intro z hz
    by_cases mem : z ∈ B
    · rw [splice_inside mem, splice_inside hz]
      exact (l _ ⟨z, ⟨hz, mem⟩, rfl⟩).symm
    · rw [splice_outside mem, splice_inside hz]
      exact (r _ ⟨z, ⟨hz, mem⟩, rfl⟩).symm
  · intro z hz
    have out : z ∉ E.cohort sense D x :=
      fun mem => ne ((E.indist sense).trans mem ((E.indist sense).symm hz))
    by_cases mem : z ∈ B <;> simp [mem, out]

private theorem shared_dvd_product (cut : Cut (E.results sense D) B)
    (ne : ¬ E.indist sense x.val y.val) :
    Nat.gcd (E.pace sense D x) (E.pace sense D y) ∣
      E.piecePeriod sense D B x * E.piecePeriod sense D Bᶜ x := by
  let q := Nat.gcd (E.pace sense D x) (E.pace sense D y)
  have each (m n) (l : E.Neutral (E.piece sense D B x) m)
      (r : E.Neutral (E.piece sense D Bᶜ x) n) : q ∣ m * n :=
    shared_dvd_duration h cut ne (by rw [Nat.mul_comm]; exact l.multiple n) (r.multiple m)
  have first (m) (l : E.Neutral (E.piece sense D B x) m) :
      q ∣ m * E.piecePeriod sense D Bᶜ x := by
    obtain ⟨u, v, a, b, e⟩ := (h.piece sense Bᶜ x).period_spec.2
    rw [piecePeriod, show E.period (E.piece sense D Bᶜ x) = v - u by omega, Nat.mul_sub]
    exact Nat.dvd_sub (each _ _ l b) (each _ _ l a)
  obtain ⟨u, v, a, b, e⟩ := (h.piece sense B x).period_spec.2
  rw [piecePeriod, show E.period (E.piece sense D B x) = v - u by omega, Nat.sub_mul]
  exact Nat.dvd_sub (first _ b) (first _ a)

omit h [Nonempty A] [Finite X] in
private theorem allocate {q a b c d : ℕ} (ab : a.Coprime b) (ad : a.Coprime d)
    (cb : c.Coprime b) (left : q ∣ a * b) (right : q ∣ c * d) :
    q ∣ Nat.lcm (Nat.gcd a c) (Nat.gcd b d) := by
  have s : Nat.gcd q a ∣ c :=
    (ad.of_dvd_left (Nat.gcd_dvd_right ..)).dvd_of_dvd_mul_right
      ((Nat.gcd_dvd_left ..).trans right)
  have t : Nat.gcd q b ∣ d :=
    (cb.symm.of_dvd_left (Nat.gcd_dvd_right ..)).dvd_of_dvd_mul_left
      ((Nat.gcd_dvd_left ..).trans right)
  have disjoint := ab.of_dvd (Nat.gcd_dvd_left a c) (Nat.gcd_dvd_left b d)
  rw [disjoint.lcm_eq_mul]
  exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime ab).mpr left) ▸
    Nat.mul_dvd_mul (Nat.dvd_gcd (Nat.gcd_dvd_right ..) s) (Nat.dvd_gcd (Nat.gcd_dvd_right ..) t)

theorem Restorable.clockCut (cut : Cut (E.results sense D) B) : E.ClockCut sense D B := by
  intro x y ne
  have rev : ¬ E.indist sense y.val x.val := fun eq => ne ((E.indist sense).symm eq)
  have other := shared_dvd_product h cut rev
  rw [Nat.gcd_comm] at other
  apply Nat.dvd_antisymm
  · exact allocate (h.piece_coprime cut x x) (h.piece_coprime cut x y)
      (h.piece_coprime cut y x) (shared_dvd_product h cut ne) other
  · have part (U : Set D) :
        Nat.gcd (E.piecePeriod sense D U x) (E.piecePeriod sense D U y) ∣
          Nat.gcd (E.pace sense D x) (E.pace sense D y) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (h.piecePeriod_dvd sense U x))
        ((Nat.gcd_dvd_right ..).trans (h.piecePeriod_dvd sense U y))
    exact Nat.lcm_dvd (part _) (part _)

end Rati.Physics.EditAction
