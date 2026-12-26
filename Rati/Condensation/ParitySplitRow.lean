/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySplitEntropy
import Rati.Condensation.ParityCollisionRow

/-!
# Singleton bounds including split collisions

The unconditional entropy of a flag pays for its spread. The leftover
collision variance controls label changes on the intersection. Only
hidden flags enter the final error term.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace Labeling

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] (T : Labeling n I J S)

open Priority

variable (h : High n) (hy : Near n T.E.swap.size)
include h hy

private theorem split_row (i : I) :
    binEntropy (T.E.chance i) - T.E.majority i * (1-T.fraction i) *
        (T.E.swap.size * unitCost n T.E.swap.size) +
      T.E.majority i * (T.fraction i * (1-T.fraction i)) * (0.6*T.E.swap.size) -
      T.E.majority i * (2*T.E.swap.spread) -
      lossFactor T.E.swap.size * (T.E.cond i).expect (fun j => T.E.hidden (i,j)) ≤
    (T.cond i).H (T.label i) := by
  rcases lt_or_ge (T.E.freq i) (1/2) with off | on
  · rw [show T.E.majority i = 0 from ite_eq_right off.not_ge]
    simpa only [zero_mul,sub_zero,add_zero] using
      (T.E.unflagged_cost h ⟨T.posY,(hy.small h).trans (by norm_num)⟩ i off).trans
        (T.row_binary i)
  have p : T.E.chance i ≤ 1/2 :=
    (T.E.chance_le i).trans (by linarith only [hy.small h])
  obtain ⟨a,b,c,d⟩ := T.part_bounds i p
  have e := (split_chord h (hy.unit h) (T.fraction_mem i) (T.E.chance_mem i)
    a b c T.E.swap.spread_nonneg (T.E.chance_edge i)).trans d
  rw [markCost_eq] at e
  simp only [RareEvent.hidden,show T.E.majority i = 1 from ite_eq_left on,one_mul,sub_self,
    mul_zero,zero_mul,ProbDist.expect_const,sub_zero]
  rw [unitCost,mul_div_cancel₀ _ T.posY.ne']
  linarith only [e]

/-- The loss terms for the two readers use disjoint erasures. -/
theorem split_singleton [Finite S] (hx : Near n T.E.size) :
    side n.p (2*T.E.swap.size) -
        (T.E.size*T.E.swap.size-T.charged)*unitCost n T.E.swap.size +
        0.6*T.variation - lossFactor T.E.swap.size * T.E.hiddenMass ≤
      T.law.given T.s Prod.fst := by
  rw [T.given_eq]
  have e := T.x.marginal.p.expect_mono (T.split_row h hy)
  have first := T.marked_mean (fun i => 1 - T.fraction i)
  rw [ProbDist.expect_sub,ProbDist.expect_const] at first
  have second := T.marked_mean (fun i => T.fraction i * (1-T.fraction i))
  have err := T.E.hidden_mean
  have l := T.E.spread_lower ⟨T.posY,(hy.small h).trans (by norm_num)⟩
  rw [show T.E.x = T.x from rfl] at l err
  simp only [ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const_mul,
    ProbDist.expect_mul_const] at e
  rw [← first,← second,err] at e
  have pay := mul_le_mul_of_nonneg_right (hx.relative h) T.E.swap.spread_nonneg
  have eq : T.x.marginal.p.expect T.E.majority = T.E.size := rfl
  rw [eq] at e
  unfold charged variation
  linarith only [l,e,pay]

end Labeling
end Rati.Condensation.NoisyParity.Masks.Weak
