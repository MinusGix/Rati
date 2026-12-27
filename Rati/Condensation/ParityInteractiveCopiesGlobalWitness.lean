/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalUpper
import Rati.Learning.Gains

/-!
# When a constant decision is optimal for the opposite plan
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

open Rati.Math

abbrev Reward := Quad → Quad → ℝ
abbrev base : Quad := (false,false)

/-- Relative coordinates start at the target's marked bit. -/
def reward (b o : Bool) (P : Reward) (x : Quad) := P (state b o x)

def advantage (q u v : ℝ) (P : Reward) :=
  ∑ i, ((∑ j, table q u v i j * P i j) - P i base)

/-- The baseline action is optimal even on the four outputs of
the opposite opening followed by a perfect hit answer. -/
def Stable (q : ℝ) (P : Reward) :=
  let t := 1-q
  ∀ j, P (true,false) j ≤ P (true,false) base ∧
    P (true,true) j ≤ P (true,true) base ∧
    P (false,true) j + t * P (true,true) j ≤
      P (false,true) base + t * P (true,true) base ∧
    P (false,false) j + t * P (false,true) j + t * P (true,false) j + t*t * P (true,true) j ≤
      P (false,false) base + t * P (false,true) base + t * P (true,false) base +
        t*t * P (true,true) base

variable {μ : Law Bool} {r b o : Bool} {k m : Mode} {q : ℝ}
  (e : μ.p r = q) (h : Small q) {P : Reward} (f : Stable q P)

include e

theorem relative (b o : Bool) (k : Mode) (a : k ≠ .full) (P : Reward) :
    (Dialogue.signal μ μ (short r (b,o,k))).score (reward b o P) - ∑ i, P i base =
      advantage q (agree q k) (differ q k) P := by
  rw [Channel.score,sum_states b o,advantage,Finset.sum_sub_distrib]
  simp only [ProbDist.expect,rows μ b o r a,reward,involution,e]

include h f

theorem stable_column (b o : Bool) (i j : Quad) :
    let K := Dialogue.signal μ μ (short r (!b,o,.bit))
    (∑ x, K x i * reward b o P x j) ≤ ∑ x, K x i * reward b o P x base := by
  have g := f j
  have l (x : Quad) :
      Dialogue.signal μ μ (short r (!b,o,.bit)) (state b o x) i =
      table q 0 1 (!x.1,!x.2) i := by
    rw [complement b o x,rows μ _ _ r (by decide),e]
    rfl
  dsimp only
  conv_lhs => rw [sum_states b o]
  conv_rhs => rw [sum_states b o]
  simp only [reward,involution,l]
  obtain ⟨x,y⟩ := i
  cases x <;> cases y <;> simp only [sum_four,table,four,Bool.not_true,Bool.not_false]
  · linarith only [g.2.2.2]
  · linarith only [mul_le_mul_of_nonneg_left g.2.2.1 h.1.le]
  · linarith only [mul_le_mul_of_nonneg_left g.2.1 h.1.le]
  linarith only [mul_le_mul_of_nonneg_left g.1 h.1.le]

theorem stable_value (b o : Bool) :
    (Dialogue.signal μ μ (short r (!b,o,.bit))).optimum (reward b o P) ≤ ∑ x, P x base := by
  rw [Channel.optimum_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    finMax_le_iff.mpr (stable_column e h f b o i))).trans_eq ?_
  rw [Finset.sum_comm]
  have v : (∑ x, reward b o P x base) = ∑ x, P x base := (sum_states b o (fun x => P x base)).symm
  simpa only [← Finset.sum_mul,ProbDist.sum_eq_one,one_mul] using v

theorem witness (b o : Bool) (a : m ≠ .full) (l : k ≠ .full) :
    advantage q (agree q k) (differ q k) P ≤
      (view μ r (b,o,k)).optimum (reward b o P) -
      (view μ r (!b,o,m)).optimum (reward b o P) := by
  rw [← relative e b o k l]
  refine sub_le_sub ?_ ?_
  · exact (Channel.payoff_le_optimum (K := Dialogue.signal μ μ (short r (b,o,k)))
      (reward b o P) _root_.id).trans ((shorten μ r _).optimum_le _)
  exact (((expand μ r (!b,o,.bit) (by simp)).trans (top e h (!b) o m a)).optimum_le _).trans
    (stable_value e h f b o)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
