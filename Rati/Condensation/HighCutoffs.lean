/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DenseCutoff
import Rati.Condensation.SignedIntersection

/-!
# Either all pairs persist or exact finite cutoffs are unbounded

The arithmetic distinction is whether the number field common to
the finite stages already equals the field of permanent values.
Nontrivial bits also require a simultaneous open interval.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ}

theorem signed_stable (b : sourceField σ = algebraicField σ) (l : 1 ≤ r) :
    signedRing σ r = sourceRing σ ⊓ (sourceField σ).toSubring := by
  refine le_antisymm (fun x a => ⟨Signed.mem a,?_⟩) (fun _ a => signed_of_field a.1 a.2 _)
  rw [b]
  exact algebraicField_mem (Signed.mem a) (Signed.algebraic a l)

theorem strict_stage_iff (l : 1 ≤ r) :
    (∃ t, r ≤ t ∧ signedRing σ (t + 1) < signedRing σ t) ↔
      sourceField σ ≠ algebraicField σ := by
  constructor
  · rintro ⟨t,h,b⟩ e
    rw [signed_stable e (by omega : 1 ≤ t+1),signed_stable e (l.trans h)] at b
    exact lt_irrefl _ b
  intro h
  by_contra! v
  have g (s : ℕ) : signedRing σ r ≤ signedRing σ (r+s) := by
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      have e := signedRing_anti σ (Nat.le_succ (r+s))
      apply ih.trans
      by_contra z
      exact v (r+s) (Nat.le_add_right _ _) (lt_of_le_not_ge e z)
  apply h
  refine le_antisymm (sourceField_le σ) ?_
  rw [← signed_field σ l]
  apply Subfield.closure_le.mpr
  intro x b
  exact field_of_signed fun s => Signed.mono (g s b) (Nat.le_add_left _ _)

theorem high_cutoffs_iff (m : Mixed σ) :
    (∀ k : ℕ, ∃ t : ℕ, k < t ∧ (cutoffBits σ t).Nonempty) ↔
      (eligible σ).Nonempty ∧ sourceField σ ≠ algebraicField σ := by
  constructor
  · intro h
    obtain ⟨_|r,l,a⟩ := h 1
    · omega
    obtain ⟨b,t⟩ := (cutoffBits_nonempty_iff m (by omega : 1 ≤ r)).mp a
    exact ⟨b,(strict_stage_iff (r := 1) le_rfl).mp ⟨r,by omega,t⟩⟩
  rintro ⟨b,h⟩ k
  obtain ⟨t,w,e⟩ := (strict_stage_iff (by omega : 1 ≤ k+1)).mpr h
  exact ⟨t+1,by omega,(cutoffBits_nonempty_iff m (by omega)).mpr ⟨b,e⟩⟩

theorem high_cutoffs_of_one (m : Mixed σ) (l : 1 ≤ r) (a : (cutoffBits σ (r + 1)).Nonempty)
    (k : ℕ) :
    ∃ t : ℕ, k < t ∧ ∀ V : Set ℝ, IsOpen V → (V ∩ Ioo (0 : ℝ) 1).Nonempty →
      (V ∩ cutoffBits σ t).Nonempty := by
  obtain ⟨b,h⟩ := (cutoffBits_nonempty_iff m l).mp a
  have g := (strict_stage_iff l).mp ⟨r,le_rfl,h⟩
  obtain ⟨t,w,e⟩ := (strict_stage_iff (by omega : 1 ≤ k+1)).mpr g
  exact ⟨t+1,by omega,fun _ => dense_of_strict m b (by omega) e⟩

end Rati.Condensation.TwoReader.Experiment
