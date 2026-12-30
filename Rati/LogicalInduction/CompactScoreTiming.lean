/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreMixture

/-!
# Choosing a mixture before or after the history

Every acceptable history admits its own strictly positive weighting.
A single choice made before the history can work exactly when the
scores have a finite basis. Otherwise each fixed weighting rejects
some acceptable binary history.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {f g x : ℕ → R} {w : ℕ → ℕ → R} {i j k m n : ℕ}
variable {a : ℕ → R}

theorem Basis.mixture (h : Weights w) (yes : Basis w) :
    ∃ a, Positive a ∧ ∀ x, UnitRange x → (Pass (blend a w) x ↔ PassAll w x) := by
  obtain ⟨k, cover⟩ := yes
  obtain ⟨a, p, cap⟩ := coefficients h (h.nonneg k) cover
  refine ⟨a, p, fun x unit => ⟨p.covers h unit, fun ok => ?_⟩⟩
  obtain ⟨_, B, bound⟩ := (pool_iff h unit (k := k)).mpr fun i _ => ok i
  exact ⟨fun _ => mul_nonneg (p.valid h _).1 (unit _).1, B + 1,
    fun n => (cap x unit n).trans (add_le_add (bound _) le_rfl)⟩

/-- A mixture tuned to a particular history can keep its entire
cumulative cost below one whenever all individual scores pass. -/
theorem after (h : Weights w) (unit : UnitRange x) :
    PassAll w x ↔ ∃ a, Positive a ∧ ∀ n, ∑ t ∈ range n, blend a w t * x t ≤ 1 := by
  constructor
  · intro ok
    let y (i t) := w i t * x t
    have ww : Weights y := fun i t => ⟨mul_nonneg (h i t).1 (unit t).1,
      (mul_le_of_le_one_right (h i t).1 (unit t).2).trans (h i t).2⟩
    have control (i) : Controls (fun _ => 0) (y i) := by
      refine ⟨0, le_rfl, ?_⟩
      simpa only [zero_mul, sub_zero, fun t => max_eq_right (ww i t).1] using
        (show FiniteCost (y i) from ok i)
    obtain ⟨a, p, cap⟩ := coefficients ww (fun _ => le_rfl) control
    refine ⟨a, p, fun n => ?_⟩
    have le := cap (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) n
    simpa only [blend, y, sum_mul, mul_assoc, mul_one, zero_mul, sum_const_zero, zero_add] using le
  rintro ⟨a, p, cap⟩
  exact p.covers h unit ⟨fun _ => mul_nonneg (p.valid h _).1 (unit _).1, 1, cap⟩

variable [Archimedean R]

theorem gap (h : Weights w) (no : ¬ Basis w) (p : Positive a) :
    ∃ u, PassAll w (mask R u) ∧ ¬ Pass (blend a w) (mask R u) := by
  by_contra! good
  apply no
  apply (basis_iff h).mpr
  have eq : accepts w = {u | Pass (blend a w) (mask R u)} :=
    Set.ext fun u => ⟨good u, p.covers h (mask_unit _)⟩
  rw [eq]
  exact fsigma (p.valid h)

theorem before (h : Weights w) :
    (∃ a, Positive a ∧ ∀ x, UnitRange x → (Pass (blend a w) x ↔ PassAll w x)) ↔ Basis w := by
  refine ⟨?_, Basis.mixture h⟩
  rintro ⟨a, p, law⟩
  by_contra no
  obtain ⟨u, all, miss⟩ := gap h no p
  exact miss ((law _ (mask_unit _)).mpr all)

end Score

end Rati.LogicalInduction.Compact
