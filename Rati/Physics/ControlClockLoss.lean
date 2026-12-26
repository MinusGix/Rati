/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlUntimed

/-!
# Detecting shared clocks by single block deletions

Within each class, remove one local block at a time and measure the
period that remains. This avoids computing periods for all unions of
blocks, let alone enumerating all pairs of synchronized interventions.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X A O : Type} (E : EditAction X A) (sense : X → O) (D : Set X)

/-- The period remaining when a single local block is omitted. -/
noncomputable def residualPeriod (x : D) :=
  E.piecePeriod sense D (E.localBlock sense D x)ᶜ x

/-- Two different observation classes lose a common prime power of
their clocks on deletion of the respective blocks. -/
def timeLink (x y : D) : Prop :=
  ¬ E.indist sense x.val y.val ∧
    ¬ Nat.gcd (E.pace sense D x) (E.pace sense D y) ∣
      Nat.lcm (E.residualPeriod sense D x) (E.residualPeriod sense D y)

private theorem shared_lcm {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    Nat.gcd (Nat.lcm a k) (Nat.lcm b k) = Nat.lcm (Nat.gcd a b) k := by
  rw [clock_distribute ha hk (Nat.lcm_pos hb hk),
    Nat.gcd_eq_left (Nat.dvd_lcm_right b k), Nat.gcd_comm a, clock_distribute hb hk ha,
    Nat.lcm_assoc, Nat.lcm_eq_right (Nat.gcd_dvd_left k a), Nat.gcd_comm b a]

variable {E sense D} {B : Set D} {x y : D} {q k : ℕ}

theorem residual_eq (same : E.indist sense x.val y.val) :
    E.piecePeriod sense D (E.localBlock sense D y)ᶜ x = E.residualPeriod sense D y := by
  unfold piecePeriod residualPeriod
  rw [piece_eq same]
  rfl

theorem residual_full (ne : ¬ E.indist sense x.val y.val) :
    E.piecePeriod sense D (E.localBlock sense D y)ᶜ x = E.pace sense D x := by
  have all : E.cohort sense D x ⊆ (E.localBlock sense D y)ᶜ :=
    fun _ hx hy => ne ((E.indist sense).trans hx
      ((E.indist sense).symm (E.localBlock_sub sense D _ hy)))
  rw [piecePeriod, piece_all all]
  rfl

theorem pace_eq (same : E.indist sense x.val y.val) :
    E.pace sense D x = E.pace sense D y := by
  have p (z : D) : E.piece sense D Set.univ z = E.cell sense D z.val :=
    piece_all (Set.subset_univ _)
  rw [pace, pace, cellPeriod, cellPeriod, ← p x, ← p y, piece_eq same]

variable [Finite X] [Nonempty A] (h : E.Restorable D)
include h

/-- To test a loss of clock factors by removing any union of local
blocks, it suffices to test the deletion of each block separately. -/
theorem Restorable.remove_blocks (cut : E.BlindCut sense D B) (hk : 0 < k)
    (div : q ∣ E.pace sense D x)
    (each : ∀ z ∈ B, q ∣ Nat.lcm (E.piecePeriod sense D (E.localBlock sense D z)ᶜ x) k) :
    q ∣ Nat.lcm (E.piecePeriod sense D Bᶜ x) k := by
  classical
  let keep (S : Set D) := {y | ∀ z ∈ S, y ∉ E.localBlock sense D z}
  have full : keep B = Bᶜ := by
    ext y
    exact ⟨fun fixed mem => fixed y mem ((blocks _).refl y),
      fun out z hz inZ => out ((cut.together inZ).mp hz)⟩
  rw [← full]
  suffices ∀ S : Finset D, ↑S ⊆ B → q ∣ Nat.lcm (E.piecePeriod sense D (keep ↑S) x) k by
    simpa using this B.toFinite.toFinset (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have all : E.cohort sense D x ⊆ keep (↑(∅ : Finset D)) := by simp [keep]
    rw [piecePeriod, piece_all all]
    exact div.trans (Nat.dvd_lcm_left ..)
  | @insert z s _ ih =>
    intro sub
    have eq : keep (↑(insert z s)) = (E.localBlock sense D z)ᶜ ∩ keep ↑s := by
      ext
      simp only [keep, Set.mem_ofPred_eq, Finset.coe_insert,
          Set.forall_mem_insert, Set.mem_inter_iff, Set.mem_compl_iff]
    rw [eq, h.piecePeriod_inter (E.blindCut_localBlock sense D z).compl, piecePeriod, piecePeriod,
      ← shared_lcm (h.piece sense (E.localBlock sense D z)ᶜ x).period_spec.1
        (h.piece sense (keep ↑s) x).period_spec.1 hk]
    exact Nat.dvd_gcd (each z (sub (Finset.mem_insert_self ..)))
      (ih fun _ hz => sub (Finset.mem_insert_of_mem hz))

end Rati.Physics.EditAction
