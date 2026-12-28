/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.EmpiricalFrequency

/-!
# Mapping every observation before taking a decision

A statistic computed independently on every draw can be treated as
the observed alphabet. No surjectivity or support condition is needed.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Function

variable {E F : Type*} [Fintype E] [Fintype F] [DecidableEq F]
  (p : ProbDist E ℝ) (f : E → F) (n : ℕ)

/-- Mapping the sample coordinate by coordinate commutes with forming
independent copies. -/
theorem iid_map :
    (p.iid n).map (fun w => f ∘ w) = (p.map f).iid n := by
  classical
  ext y
  let g (i : Fin n) (e : E) : ℝ := if f e = y i then 1 else 0
  have h (w : Fin n → E) : (∏ i, g i (w i)) = if f ∘ w = y then 1 else 0 := by
    split
    · rename_i he
      exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun he i)
    rename_i he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have he := p.iid_factor n g
  rw [map_apply,iid_apply]
  simp_rw [h] at he
  simpa only [expect, g, map_apply, mul_ite, mul_one, mul_zero] using he

theorem iid_map_chance (Q : (Fin n → F) → Prop) :
    ((p.map f).iid n).chance Q = (p.iid n).chance (fun w => Q (f ∘ w)) := by
  classical
  rw [← iid_map, chance, expect_map]
  rfl

end Rati.Learning.ProbDist
