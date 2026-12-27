/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalWitness

/-!
# Two explicit tasks witness the opposite-opening lower bounds
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

open Rati.Math

/-- With z = 0 only the two agreements pay. With z = 1-q the
prior on the three relevant states is geometric. Row normalization
is unnecessary since both score and spread scale by the same factor. -/
def test (q z : ℝ) : Reward :=
  let t := 1-q
  four (four 0 (t*t) (t*t) (t*t-t*z))
       (four 0 0 0 z)
       (four 0 0 0 0)
       (four 1 0 0 0)

theorem test_advantage (q z u v : ℝ) :
    advantage q u v (test q z) =
      (1-q)^2*(1-(1-q)^2) + q*v*z - q*u*(1-q)*z := by
  simp only [advantage,sum_four,table,four,test,base]
  ring

variable {q z : ℝ} (h : Small q) (p : z ∈ Icc (0 : ℝ) (1 - q))

include h p

theorem test_stable : Stable q true (test q z) := by
  have a := tail_pos h
  rintro ⟨x,y⟩
  cases x <;> cases y <;>
    simp only [test,four,base,↓reduceIte] <;> refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [p.2,a,mul_nonneg a.le a.le]

theorem test_spread (b o : Bool) :
    Channel.spread (reward b o (test q z)) ≤ 1+z+(1-q)^2 := by
  let w := four ((1-q)^2) z 0 (1 : ℝ)
  have v : ∀ i j, test q z i j ∈ Icc (0 : ℝ) (w i) := by
    have a := tail_pos h
    rintro ⟨x,y⟩ ⟨i,j⟩
    cases x <;> cases y <;> cases i <;> cases j <;>
      simp only [test,w,four,mem_Icc] <;> constructor <;>
      linarith only [sq_nonneg (1-q),p.1,mul_nonneg a.le p.1,mul_le_mul_of_nonneg_left p.2 a.le]
  rw [Channel.spread,sum_states b o]
  simp only [reward,involution]
  refine (Finset.sum_le_sum (g := w) (fun i _ => ?_)).trans_eq ?_
  · exact (sub_le_self _ (le_finMin_iff.mpr fun j => (v i j).1)).trans
      (finMax_le_iff.mpr fun j => (v i j).2)
  simp only [sum_four,w,four]
  ring

variable {μ : Law Bool} {r : Bool} {m k : Mode} (e : μ.p r = q)

include e

theorem test_le (b o : Bool) (a : m ≠ .full) (l : k ≠ .full) :
    (1-q)^2*(1-(1-q)^2) + q*differ q k*z - q*agree q k*(1-q)*z ≤
      (view μ r (!b,o,m)).deficiency (view μ r (b,o,k)) * (1+z+(1-q)^2) := by
  have u := (Channel.best_simulation (view μ r (!b,o,m)) (view μ r (b,o,k))).1
  have v := u.optimum_le (reward b o (test q z))
  rw [← test_advantage]
  exact (witness e h (test_stable h p) b o a (by simp [strong,Mode.covers]) l).trans
    ((sub_le_iff_le_add'.mpr v).trans (mul_le_mul_of_nonneg_left (test_spread h p b o)
      Channel.deficiency_nonneg))

omit p in
theorem lower (b o : Bool) (a : m ≠ .full) (l : k ≠ .full) (d : agree q k = 0) :
    gap q (differ q k) ≤ (view μ r (!b,o,m)).deficiency (view μ r (b,o,k)) := by
  have t := tail_pos h
  have i := test_le h (show (0 : ℝ) ∈ Icc 0 (1-q) from ⟨le_rfl,t.le⟩) e b o a l
  have j := test_le h (show 1-q ∈ Icc (0 : ℝ) (1-q) from ⟨t.le,le_rfl⟩) e b o a l
  rw [d] at j
  simp only [gap,two,three,max_le_iff,div_le_iff₀ (by positivity : 0 < 1+(1-q)^2),
    div_le_iff₀ (by positivity : 0 < 1+(1-q)+(1-q)^2)]
  constructor <;> linarith only [i,j]

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
