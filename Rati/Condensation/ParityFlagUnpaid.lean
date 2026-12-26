/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagAllocation
import Rati.Condensation.ParityFlagReserve
import Rati.Condensation.ParityCollisionJoint

/-!
# Joint entropy charge for missed agreements

The two large conditional masses multiply under the product reference
measure. Only nonsilent agreements with two such masses have to be
paid for from the rare-label contribution.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

namespace Marked

open Cells

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] {θ c : ℝ}
    (F : Marked n I J S θ c)

def uncovered (i : I) (j : J) :=
  open scoped Classical in
  if F.hit i j then F.neither i j else 0
def unpaid := F.box F.uncovered

theorem unpaid_mem : F.unpaid ∈ Icc (0 : ℝ) F.missed := by
  constructor
  · apply F.box_nonneg
    intro i j
    unfold uncovered
    split
    · exact (F.neither_mem i j).1
    exact le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_pos F.left F.right).le
  apply F.restrict.expect_mono
  intro i
  apply F.swap.restrict.expect_mono
  intro j
  unfold uncovered
  split
  · exact le_rfl
  exact (F.neither_mem i j).1

theorem unpaid_bound : F.unpaid ∈ Icc (0 : ℝ) (F.x * F.y) := by
  refine ⟨F.unpaid_mem.1,F.unpaid_mem.2.trans ?_⟩
  apply mul_le_of_le_one_right (mul_pos F.left F.right).le
  refine (F.restrict.expect_mono (g := fun _ => 1) ?_).trans_eq (F.restrict.expect_const 1)
  intro i
  exact (F.swap.restrict.expect_mono (fun j => (F.neither_mem i j).2)).trans_eq
    (F.swap.restrict.expect_const 1)

def weight (w : I × J) := F.T.x.marginal.p w.1 * F.T.y.marginal.p w.2 *
    mark F.E θ w.1 * mark F.E.swap θ w.2

theorem box_sum (f : I → J → ℝ) : F.box f = ∑ w : I × J, F.weight w * f w.1 w.2 := by
  have a : F.x ≠ 0 := F.left.ne'
  have b : F.y ≠ 0 := F.right.ne'
  rw [Fintype.sum_prod_type,box,ProbDist.expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ProbDist.expect,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change F.x * F.y * (F.T.x.marginal.p i * mark F.E θ i / F.x *
    (F.T.y.marginal.p j * mark F.E.swap θ j / F.y * f i j)) = _
  unfold weight
  dsimp only
  field_simp

def lift (f : I → J → ℝ) (w : I × J) :=
  mark F.E θ w.1 * mark F.E.swap θ w.2 * (f w.1 w.2 / F.E.ratio w)

theorem lift_box (f : I → J → ℝ) : F.E.P.expect (F.lift f) = F.box f := by
  rw [ProbDist.expect,F.box_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [RareEvent.P_eq,lift,weight]
  have r := F.E.ratio_pos w
  rw [show F.T.x = F.E.x from rfl,show F.T.y = F.E.y from rfl]
  field_simp

variable {D K : ℝ}

private theorem cell_defect [Fintype S] (hc : 0 ≤ c)
    (small : K * F.E.mass ≤ c * c) (pos : 0 < K)
    (fee : D ≤ K / 2 - 0.6932 * (1 + corr n)) (w : I × J) :
    F.T.defect F.T.z w + D * (F.weight w * F.uncovered w.1 w.2) ≤ ∑ l, F.T.defect l w := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F.T.z)]
  apply add_le_add_right
  have un := Finset.sum_nonneg (s := Finset.univ.erase F.T.z) (fun l _ => F.T.defect_nn l w)
  by_cases e : F.hit w.1 w.2
  · rw [uncovered,ite_eq_left e,neither]
    rcases F.asks_binary w.1 w.2 with a|a
    · rcases F.swap.asks_binary w.2 w.1 with b|b
      · have ra : c < F.T.prob w.1 (F.T.s w) := lt_of_not_ge fun le =>
          zero_ne_one (a.symm.trans ((F.asks_one _ _).mpr ⟨e,le⟩))
        have rb : c < F.T.swap.prob w.2 (F.T.s w) := lt_of_not_ge fun le =>
          zero_ne_one (b.symm.trans ((F.swap.asks_one _ _).mpr ⟨(F.swap_hit _ _).mpr e,le⟩))
        have other : F.T.s w ≠ F.T.z := by
          intro eq
          have k : F.E.d w = 1 := e.1
          simp [E,Labeling.E,RareEvent.away,eq] at k
        have h := (F.T.large_defect hc w other ra rb small pos fee).trans
          (Finset.single_le_sum (f := fun l => F.T.defect l w)
            (fun l _ => F.T.defect_nn l w) (Finset.mem_erase.mpr ⟨other,Finset.mem_univ _⟩))
        simp only [weight,a,b,mark,sub_zero,mul_one]
        split_ifs <;> simp only [mul_one,mul_zero,← mul_assoc] <;> first | exact h | exact un
      simpa [b] using un
    simpa [a] using un
  simpa [uncovered,e] using un

theorem joint [Finite S] (hc : 0 < c) (hm : 0 < F.E.mass)
    {ζ d : ℝ} (hz : 0 < ζ) (e : d = c * c / (2 * ζ ^ 2)) :
    contribution F.E.retained +
      (2 * ζ * d - 0.6932 * (2 * (1 - n.p)) - d * F.E.mass) * F.unpaid ≤
      information n + F.T.law.given F.T.s Prod.fst + F.T.law.given F.T.s Prod.snd -
      F.T.law.H F.T.s := by
  let := Fintype.ofFinite S
  have h : 2 * ζ * d - 0.6932 * (2 * (1 - n.p)) - d * F.E.mass ≤
      c * c / F.E.mass / 2 - 0.6932 * (1 + corr n) := by
    unfold corr
    linarith only [miss_tangent hm hz e]
  have a := Finset.sum_le_sum (s := Finset.univ) (fun w _ => F.cell_defect hc.le
    (div_mul_cancel₀ (c*c) hm.ne').le (div_pos (mul_pos hc hc) hm) h w)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← F.box_sum,
    Labeling.defect_sum,Finset.sum_comm] at a
  simp_rw [Labeling.defect_sum] at a
  rw [E,Labeling.E,RareEvent.away_retained]
  exact a.trans_eq (Cells.joint F.T.s n F.T.x F.T.y)

end Marked

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
