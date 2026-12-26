/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryException
import Rati.Condensation.ParityBinaryMessages

/-!
# Which cells can be separated on a marked row?

Above the common binary crossing each heavy mask face weighs more
conditionally than the marked intersection, even on disagreement.
Only the two light faces can be exceptional, and at most one of them.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority.Diagonal

variable {n : Noise} {μ : Law Bool} {S : Type} [Fintype S] {i j : Report}
    {T : Channel n Report Report S} {g : World Bool Bool → S}

theorem mask_compl (μ : Law Bool) {u v : Bool} (e : u ≠ v) : μ.p u = 1 - μ.p v := by
  have h := μ.p.sum_eq_one
  rw [Fintype.sum_bool] at h
  cases u <;> cases v <;> first | exact (e rfl).elim | linarith only [h]

theorem bias_lt_noise (high : crossing.p ≤ n.p) : bias n < n.p := by
  linarith only [(Anchor.ceiling high).trans Anchor.range.2,Anchor.narrow.1,high]

namespace Channel.Tight

variable (high : crossing.p ≤ n.p) (l : T.x = Axis.ofMask μ) (r : T.y = Axis.ofMask μ)

include high l r in
theorem coincident (t : T.Tight (bias n / 2) i j) : i = j := by
  have a := t.aligned high
  rw [l,r] at a
  refine Prod.ext a ?_
  have u := t.left.weight
  have v := t.right.weight
  rw [axis_atom l] at u
  rw [axis_atom (T' := T.swap) r] at v
  by_contra ne
  linarith only [mask_compl μ ne,u,v,bias_lt_noise high,n.small]

variable (t : T.Tight (bias n / 2) i i)
include t

include l in
theorem face : μ.p i.2 = bias n := by
  have a := t.left.weight
  rw [axis_atom l] at a
  linarith only [a]

include high r in
theorem heavier {v : Report} (e : v.2 ≠ i.2) :
    T.grid.cond i i < T.grid.cond i v := by
  have a : T.swap.x.marginal.p v = (1 - bias n) / 2 := by
    rw [axis_atom r,mask_compl μ e,t.flip.face r]
  have b : T.grid.cond i i ≤ bias n / 2 * (1 + corr n) :=
    mul_le_mul t.right.weight.le (T.grid.ratio_mem _).2 (T.grid.ratio_pos _).le
      (half_pos (bias_mem n).1).le
  have c : (1 - bias n) / 2 * (1 - corr n) ≤ T.grid.cond i v := by
    rw [← a]
    exact mul_le_mul_of_nonneg_left (T.grid.ratio_mem _).1 (T.swap.x.marginal.p.nonneg _)
  exact lt_of_le_of_lt b (lt_of_lt_of_le (by unfold corr; linarith only [bias_lt_noise high]) c)

omit t [Fintype S] in
private theorem isolate {f : Report → S} {a : S} {k : Report} (ne : f k ≠ a)
    (eq : ∀ v, v ≠ k → f v = a) (v w : Report) :
    f v = f w ↔ decide (v = k) = decide (w = k) := by
  by_cases u : v = k <;> by_cases b : w = k <;> simp [u,b,eq,ne,Ne.symm ne]

include high r
variable (d : T.Reads g) (cap : T.cost ≤ value n)
include d cap

theorem uncut {a : Report} (ha : a.2 ≠ i.2) (ne : g (i, i) ≠ g (i, a))
    {v : Report} (e : v ≠ i) : g (i, v) = g (i, a) :=
  d.alone (t.line_entropy high cap) (t.heavier high r ha) ne e

theorem row : ∃ m : Mode, ∀ v w, g (i, v) = g (i, w) ↔ probe i m v = probe i m w := by
  let a : Report := (i.1,!i.2)
  have ha : a.2 ≠ i.2 := by simp [a]
  by_cases ne : g (i, i) = g (i, a)
  · have eq (v : Report) (h : v ≠ mate i) : g (i, v) = g (i, a) := by
      by_cases e : v = i
      · rwa [e]
      have b : v.2 ≠ i.2 := by
        intro c
        have k : v.1 ≠ i.1 := fun z => e (Prod.ext z c)
        exact h (Prod.ext (by simpa [mate] using Bool.eq_not_of_ne k) c)
      exact d.same (t.line_entropy high cap) (t.heavier high r b) (t.heavier high r ha)
    by_cases z : g (i, mate i) = g (i, a)
    · have all (v : Report) : g (i, v) = g (i, a) := by
        by_cases e : v = mate i
        · rwa [e]
        exact eq v e
      exact ⟨.priority,fun v w => iff_of_true ((all v).trans (all w).symm) rfl⟩
    exact ⟨.opposite,isolate (f := fun v => g (i,v)) z eq⟩
  exact ⟨.both,isolate (f := fun v => g (i,v)) ne
    (fun _ => t.uncut high r d cap ha ne)⟩

end Channel.Tight

end Rati.Condensation.NoisyParity.Masks.Binary
