/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryDirection

/-!
# A sharp entropy cap on a deterministic line

If the conditional entropy is at most the entropy of isolating one
cell, every heavier cell has the same label. If the reference cell
itself differs from that label, it is the entire exception.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

namespace Reads

variable {g : I × J → S} (r : T.Reads g)
    (cap : entropy (T.line i) ≤ binEntropy (T.grid.cond i j))
include r cap

theorem large {v : J} (a : T.grid.cond i j < T.grid.cond i v) :
    1 - T.grid.cond i j ≤ T.line i (g (i,v)) := by
  have p := (T.grid.cond i).nonneg j
  have b := T.at_cell i v (g (i,v))
  rw [r _,mul_one] at b
  have d := a.trans_le b
  rcases le_total (T.line i (g (i,v))) (2⁻¹) with l|l
  · exact ((binEntropy_strictMonoOn ⟨p,d.le.trans l⟩ ⟨p.trans d.le,l⟩ d).not_ge
      ((binary_le _ _).trans cap)).elim
  by_contra! h
  have c : T.grid.cond i j < 1 - T.line i (g (i,v)) := by linarith only [h]
  have k : 1 - T.line i (g (i,v)) ≤ 2⁻¹ := by linarith only [l]
  exact (binEntropy_strictMonoOn ⟨p,c.le.trans k⟩ ⟨p.trans c.le,k⟩ c).not_ge
    ((freq_le _ _).trans cap)

theorem same {v w : J} (a : T.grid.cond i j < T.grid.cond i v)
    (b : T.grid.cond i j < T.grid.cond i w) : g (i, v) = g (i, w) := by
  by_contra h
  have c := T.at_cell i w (g (i,w))
  rw [r _,mul_one] at c
  linarith only [b,c,r.large cap a,pair_le (T.line i) h]

theorem alone {v : J} (a : T.grid.cond i j < T.grid.cond i v)
    (e : g (i, j) ≠ g (i, v)) {w : J} (b : w ≠ j) : g (i, w) = g (i, v) := by
  classical
  let k := g (i,v)
  let miss (u : J) := 1 - T.law (i,u) k
  let hit (u : J) : ℝ := if u = j then 1 else 0
  have le (u : J) : hit u ≤ miss u := by
    by_cases h : u = j
    · subst u
      simp [hit,miss,k,r.absent e]
    simpa [hit,miss,h] using (unit (T.law (i,u)) k).2
  have m : (T.grid.cond i).expect miss ≤ (T.grid.cond i).expect hit := by
    have p : (T.grid.cond i).expect hit = T.grid.cond i j := by
      simp [hit,ProbDist.expect]
    rw [p,show miss = fun u => 1 - T.law (i,u) k from rfl,ProbDist.expect_sub,
      ProbDist.expect_const]
    change 1 - T.line i (g (i,v)) ≤ _
    linarith only [r.large cap a]
  have p : 0 < T.grid.cond i w := mul_pos (T.y.marginal.pos w) (T.grid.ratio_pos _)
  have d := expect_tight _ le m p
  by_contra h
  simp [hit,b,miss,k,r.absent h] at d

end Reads

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
