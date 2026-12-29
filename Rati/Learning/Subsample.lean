/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SampleMap

/-!
# Selecting any fixed subpanel preserves the law of independent draws

The selection can have gaps and can reorder people. Injectivity
ensures that no observation is counted twice.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Function

variable {E : Type*} [Fintype E] (p : ProbDist E ℝ) {L N : ℕ}

/-- An injective selection of positions gives another independent sample. -/
theorem iid_select [DecidableEq E] (g : Fin L ↪ Fin N) :
    (p.iid N).map (fun w => w ∘ g) = p.iid L := by
  classical
  ext y
  let f (j : Fin N) (x : E) := ∏ i, if g i = j then (if x = y i then (1 : ℝ) else 0) else 1
  have h (w : Fin N → E) :
      ∏ j, f j (w j) = if w ∘ g = y then 1 else 0 := by
    unfold f
    rw [Finset.prod_comm]
    simp only [Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte]
    split
    · next e => exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun e i)
    next e =>
      obtain ⟨i, hi⟩ := Function.ne_iff.mp e
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have w (j : Fin N) : p.expect (f j) = ∏ i, if g i = j then p (y i) else 1 := by
    by_cases e : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := e
      simp [f, expect, g.injective.eq_iff]
    push Not at e
    simp [f, e, expect_const]
  have k := p.iid_factor N f
  simp_rw [h, w] at k
  rw [Finset.prod_comm] at k
  rw [map_apply, iid_apply]
  simpa only [expect, Finset.prod_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_ite, mul_zero, mul_one] using k

theorem iid_select_chance (g : Fin L ↪ Fin N) (Q : (Fin L → E) → Prop) :
    (p.iid L).chance Q = (p.iid N).chance fun w => Q (w ∘ g) := by
  classical
  rw [← iid_select p g, chance, expect_map]
  rfl

end Rati.Learning.ProbDist
