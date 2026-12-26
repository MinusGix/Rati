/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryShape

/-!
# Five bounds for the marked intersection
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

/-- Five upper bounds for the price of a cell where both lines are
marked. A balanced pair splits the product mass evenly between bits. -/
inductive Meeting
  | free | even | same | different | thin

def Meeting.cap {R : Type} [LinearOrder R] [Field R] (m : Meeting) (u v : R) : R :=
  match m with
  | .free => max u v
  | .even => (u + v) / 2
  | .same => v
  | .different => u
  | .thin => 7 / 10 * v

theorem Meeting.nonneg (m : Meeting) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ m.cap u v := by
  cases m <;> simp only [cap] <;> positivity

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

def Fits (m : Meeting) : Prop :=
  ∀ {K u v : ℝ} {A B : Side}, 0 ≤ u → 0 ≤ v →
    2 * n.p * (K + log (2 * n.p) + A.off + B.off) ≤ u →
    2 * (1 - n.p) * (K + log (2 * (1 - n.p)) + A.on + B.on) ≤ v →
    T.P.expect (T.overlap (1/2) K A B) ≤ T.width (1/2) * T.swap.width (1/2) * m.cap u v

variable {T} {x y : ℝ} {i : I} {j : J}

theorem free (T : Channel n I J S) : T.Fits .free := by
  intro K u v A B a b c d
  refine T.bound _ _ _ _ _ fun i j _ _ => ?_
  refine (mul_le_mul_of_nonneg_left ?_ (T.d_mem (i,j)).1).trans
    (mul_le_of_le_one_left (Meeting.nonneg _ a b) (T.d_mem _).2)
  by_cases e : T.x.bit i = T.y.bit j
  · exact (T.match_bill e).trans_le (d.trans (le_max_right _ _))
  exact (T.miss_bill e).trans_le (c.trans (le_max_left _ _))

theorem balanced (h : T.swap.Double y) : T.Fits .even := by
  intro K u v A B a b c d
  rw [overlap_eq,width,h.width,← ProbDist.expect_mul_const,← ProbDist.expect_mul_const]
  apply T.x.marginal.p.expect_mono
  intro i
  let f (k : Bool) := if T.x.bit i = k then v else u
  have price (j : J) : T.d (i,j) * T.billAt K A B (i,j) ≤ f (T.y.bit j) := by
    unfold f
    split
    · rename_i e
      exact (mul_le_mul_of_nonneg_left ((T.match_bill e).trans_le d) (T.d_mem (i,j)).1).trans
        (mul_le_of_le_one_left b (T.d_mem _).2)
    rename_i e
    exact (mul_le_mul_of_nonneg_left ((T.miss_bill e).trans_le c) (T.d_mem (i,j)).1).trans
      (mul_le_of_le_one_left a (T.d_mem _).2)
  have k := T.y.marginal.p.expect_mono fun j => mul_le_mul_of_nonneg_left (price j)
    (mul_nonneg (T.mark_mem (1/2) i).1 (T.swap.mark_mem (1/2) j).1)
  apply k.trans_eq
  simp only [mul_assoc]
  rw [ProbDist.expect_const_mul,show T.y = T.swap.x from rfl,h f]
  unfold Meeting.cap f
  cases T.x.bit i <;> simp only [↓reduceIte,Bool.false_eq_true,Bool.true_eq_false] <;> ring

theorem Single.same (l : T.Single x i) (r : T.swap.Single y j) (e : T.x.bit i = T.y.bit j) :
    T.Fits .same := by
  intro K u v A B _ b _ d
  refine T.bound _ _ _ _ _ fun i' j' a c => ?_
  rw [(l.only _).mp a,(r.only _).mp c,T.match_bill e]
  exact (mul_le_mul_of_nonneg_left d (T.d_mem _).1).trans (mul_le_of_le_one_left b (T.d_mem _).2)

theorem Single.different (l : T.Single x i) (r : T.swap.Single y j)
    (e : T.x.bit i ≠ T.y.bit j) : T.Fits .different := by
  intro K u v A B a _ c _
  refine T.bound _ _ _ _ _ fun i' j' s t => ?_
  rw [(l.only _).mp s,(r.only _).mp t,T.miss_bill e]
  exact (mul_le_mul_of_nonneg_left c (T.d_mem _).1).trans (mul_le_of_le_one_left a (T.d_mem _).2)

theorem Single.thin (l : T.Single x i) (r : T.swap.Single y j) (e : T.x.bit i = T.y.bit j)
    (s : T.d (i, j) ≤ 0.7) : T.Fits .thin := by
  intro K u v A B _ b _ d
  refine T.bound _ _ _ _ _ fun i' j' a c => ?_
  rw [(l.only _).mp a,(r.only _).mp c,T.match_bill e]
  exact (mul_le_mul_of_nonneg_left d (T.d_mem _).1).trans
    (mul_le_mul_of_nonneg_right (show T.d (i,j) ≤ 7/10 by linarith only [s]) b)

theorem Single.corner (l : T.Single x i) (r : T.swap.Single x j)
    (e : T.x.bit i = T.y.bit j) : T.Corner x (2 * (1 - n.p)) i j :=
  ⟨l.weight,r.weight,by simp [RareEvent.ratio,grid,cell,e]; ring⟩

theorem Single.opposite (l : T.Single x i) (r : T.swap.Single x j)
    (e : T.x.bit i ≠ T.y.bit j) : T.Corner x (2 * n.p) i j :=
  ⟨l.weight,r.weight,by simp [RareEvent.ratio,grid,cell,e]; ring⟩

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
