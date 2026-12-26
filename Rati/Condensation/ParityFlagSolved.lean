/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPinTest

/-!
# Assembling local certificates into an unrestricted converse

A rectangle is solved if any cheap table at these widths has a
priority partition in one of the two reader orders. A separating price
rules out the whole rectangle. A contact test in both orders also
handles equality.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

open Priority RareEvent Cells

variable {n : Noise} {θ c x y p q u v w : ℝ}

/-- What a rectangle must certify. There is no cardinality constraint. -/
def Solved (n : Noise) (θ x y : ℝ) : Prop :=
  θ ∈ Icc (1 / 2 : ℝ) (1 - n.p) →
  ∀ {I J S : Type} [Fintype I] [Fintype J] [Finite S]
    (X : Axis I) (Y : Axis J) (s : I × J → S) (z : S),
    Axis.cost n X Y s ≤ pinScore n →
    let E := away n X Y s z
    E.mass ≤ 0.31 → width E θ = x → width E.swap θ = y →
    LocalTable s ∨ LocalTable (s ∘ Prod.swap)

theorem Solved.flip (h : Solved n θ x y) : Solved n θ y x := by
  intro ht I J S _ _ _ X Y s z cheap E sm l r
  exact (h ht Y X _ z ((Axis.cost_swap n Y X s).trans_le cheap)
    (E.mass_swap.trans_le sm) r l).symm

theorem Separated.solved (h : Separated n.p θ (pinScore n) (information n) x y) :
    Solved n θ x y := by
  intro ht I J S _ _ _ X Y s z cheap E sm l r
  subst x y
  have a := (joint_le n X Y s z).trans cheap
  rw [Axis.cost,max_le_iff,max_le_iff] at cheap
  exact False.elim (h.exclude E ⟨n.small.le.trans ht.1,ht.2⟩ sm
    ((singleton_le n X Y s z).trans cheap.1.1)
    ((swap_singleton_le n X Y s z).trans cheap.1.2) a)

theorem width_size {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)
    (ht : 1 / 2 ≤ θ) : width E θ ≤ E.size := by
  apply ProbDist.expect_mono
  intro i
  unfold mark majority
  split
  next h => rw [ite_eq_left (ht.trans h)]
  split <;> norm_num

/-- An inner rectangle only requires checking the cheaper orientation.
Both tests use the same cutoff c to define that order. -/
theorem solved_of_contact (hx : x ∈ Ioc (0 : ℝ) (1 / 4)) (hy : y ∈ Ioc (0 : ℝ) (1 / 4))
    (a : Interval.Supported n θ c x y) (b : Interval.Supported n θ c y x) :
    Solved n θ x y := by
  intro ht I J S _ _ _ X Y s z cheap E sm l r
  subst x y
  let T : Labeling n I J S := ⟨X,Y,s,z,hx.1.trans_le (width_size E ht.1),
    hy.1.trans_le (width_size E.swap ht.1)⟩
  let F : Marked n I J S θ c := ⟨T,hx.1,hy.1⟩
  rcases le_total F.billed F.swap.billed with lr|rl
  · obtain ⟨_,_,_,_,_,stat,h⟩ := a
    exact Or.inl (h.result F stat hx.2 hy.2 sm lr cheap)
  obtain ⟨_,_,_,_,_,stat,h⟩ := b
  exact Or.inr (h.result F.swap stat hy.2 hx.2 (E.mass_swap.trans_le sm) rl
    ((Axis.cost_swap n Y X s).trans_le cheap))

def SolvedBox (p q θ x y u v : ℝ) :=
  ∀ n : Noise, n.p ∈ Icc p q → ∀ a ∈ Icc x y, ∀ b ∈ Icc u v, Solved n θ a b

theorem Region.cover (h : Region p q θ x y u v) : SolvedBox p q θ x y u v :=
  fun n hn i l j r => (h n hn i l j r).solved

theorem SolvedBox.flip (h : SolvedBox p q θ x y u v) : SolvedBox p q θ u v x y :=
  fun n hn i l j r => (h n hn j r i l).flip

theorem SolvedBox.join_left (left : SolvedBox p q θ x w u v) (right : SolvedBox p q θ w y u v) :
    SolvedBox p q θ x y u v := by
  intro n hn a ha
  rcases le_total a w with lo|hi
  · exact left n hn a ⟨ha.1,lo⟩
  exact right n hn a ⟨hi,ha.2⟩

theorem SolvedBox.join_right (left : SolvedBox p q θ x y u w) (right : SolvedBox p q θ x y w v) :
    SolvedBox p q θ x y u v := (left.flip.join_left right.flip).flip

theorem SolvedBox.join_square (ll : SolvedBox p q θ x w x w) (rl : SolvedBox p q θ w y x w)
    (rr : SolvedBox p q θ w y w y) : SolvedBox p q θ x y x y :=
  (ll.join_right rl.flip).join_left (rl.join_right rr)

theorem SolvedBox.flags (box : SolvedBox p q θ 0 (1 / 2) 0 (1 / 2))
    (hn : n.p ∈ Icc p q) (hi : n.p ≤ 0.30) (ht : θ ∈ Icc (1 / 2 : ℝ) (1 - n.p)) :
    FlagsOnFour n := by
  intro I J _ _ X Y s _ _ cheap freq
  obtain ⟨z,pos,f⟩ := freq
  let E := away n X Y s z
  have small : E.mass ≤ 0.31 := (away_mass n X Y s z).trans_le
    (GainWindow.table hi cheap pos f).1.le
  have a := cheap
  rw [Axis.cost,max_le_iff,max_le_iff] at a
  have l := (singleton_le n X Y s z).trans a.1.1
  have r := (swap_singleton_le n X Y s z).trans a.1.2
  exact box n hn _ (width_bound E ht.1 small l) _
    (width_bound E.swap ht.1 (E.mass_swap.trans_le small) r) ht X Y s z cheap small rfl rfl

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
