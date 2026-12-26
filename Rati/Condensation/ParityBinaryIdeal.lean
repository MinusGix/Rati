/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryObservation
import Rati.Condensation.ParityBinaryShape

/-!
# The rectangle determined by the marked lines

Complete each marked line and keep the other cells silent. The joint
charge of the resulting rectangle is bounded by the ordered joint
cost from below, even when the two bits marked are different.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

/-- The two marked sets have the same mass x. -/
structure Square (T : Channel n I J S) (x : ℝ) : Prop where
  left : T.size = x
  right : T.swap.size = x
  range : x ∈ Icc (0.011:ℝ) 0.08

/-- In a pure marked set the conditional probability of meeting the
opposite marks is fixed on each parity class. -/
def Pure (T : Channel n I J S) (x : ℝ) (f : Bool) :=
  T.Flat (1/2) f ∧ ∀ i j, T.swap.tag j = 1 →
    T.chance i = x * scale f (T.grid.ratio (i,j))

theorem Single.pure (r : T.swap.Single x j) : T.Pure x false := by
  refine ⟨by simp [Flat],?_⟩
  intro i k hk
  have eq : k = j := by
    by_contra d
    rw [tag,mark,ite_eq_right (d ∘ (r.only k).mp)] at hk
    exact zero_ne_one hk
  subst k
  apply Eq.trans _ (r.sum (fun a => T.grid.ratio (i,a)))
  simp only [chance,ProbDist.expect,RareEvent.cond_eq,grid,swap,tag]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem Double.pure (r : T.swap.Double (x / 2)) : T.Pure x true := by
  refine ⟨Double.flat r,fun i _ _ => ?_⟩
  rw [chance,Double.flat r rfl,r.width]
  simp [scale]
  ring

namespace Square

variable (e : T.Square x)
include e

theorem flip : T.swap.Square x := ⟨e.right,e.left,e.range⟩

theorem pos : 0 < x := by linarith only [e.range.1]

theorem tag (a : I) : T.kept.majority a = T.tag a :=
  T.tag_eq_of_small (by rw [e.right]; linarith only [e.range.2]) a

theorem other (b : J) : T.kept.swap.majority b = T.swap.tag b := by
  rw [← T.kept_swap]
  exact e.flip.tag b

theorem rows : T.kept.size = x :=
  (congrArg T.x.marginal.p.expect (funext e.tag)).trans e.left

theorem cols : T.kept.swap.size = x :=
  (congrArg T.y.marginal.p.expect (funext e.other)).trans e.right

theorem complete : T.kept.ideal = T.kept := by
  have a : T.kept.union = T.kept.d := by
    funext w
    rw [RareEvent.union,e.tag,e.other]
    rfl
  simp only [RareEvent.ideal,a]

theorem joint : Priority.joint n.p (2*x) (2*x) ≤ Cells.contribution T.kept.retained := by
  have h : x < 1/2 := by linarith only [e.range.2]
  have p := T.kept.ideal_joint (e.rows.trans_lt h) (e.cols.trans_lt h)
  rwa [e.rows,e.cols,e.complete] at p

theorem singleton : side n.p (2*x) ≤
    T.x.marginal.p.expect (fun i => binEntropy (T.chance i)) := by
  have h := T.kept.chance_entropy (by rw [e.cols]; linarith only [e.range.2])
  have d (a : I) : T.kept.chance a = T.chance a :=
    congrArg (T.grid.cond a).expect (funext e.other)
  simp only [d,e.cols] at h
  exact h

theorem mass : T.kept.mass ∈ Icc (2*x - (2*(1-n.p))*x*x) (2*x) := by
  have a := T.kept.ideal_small
  have b := T.kept.ideal_lower
  rw [e.complete,e.rows,e.cols] at a b
  unfold corr at b
  constructor <;> linarith only [a,b]

theorem silent : 0 < 1 - T.kept.mass := by linarith only [e.mass.2,e.range.2]

end Square

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
