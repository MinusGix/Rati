/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueTests
import Rati.Condensation.ParityDialogueBinding

/-!
# Characterizing all exchanges at tight budgets
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

open Parallel (width miss charge popular small_label miss_charge width_nonneg exact_charge
  orientation)

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J) (f : I → A) (g : A → J → B) [Finite A] [Finite B]
  {t : ℝ × ℝ × ℝ}

/-- A tight exchange always has one frequent first label and a
frequent reply conditional on that label. -/
theorem frequent (h : Binding n t) (c : tableCosts n x y (talk f g) ≤ t) :
    ∃ a, width x (miss f a) < 1 ∧ ∃ b, width y (miss (g a) b) ≤ 1 := by
  have d : charge n x y f < binEntropy n.p :=
    ((second_cost n x y f g).symm.trans_le c.2.1).trans_lt h.cheap
  obtain ⟨a,k⟩ := popular n x y d.le
  have l := small_label n x y a k d
  have cap := h.cap ⟨width_nonneg x _,l.le⟩ ((miss_charge n x y f a l.le).trans
    ((second_cost n x y f g).symm.trans_le c.2.1)) ((Cells.joint_nonneg _ n x y).trans c.2.2)
  obtain ⟨b,r⟩ := reply_popular n x y f g a l (c.1.trans cap)
  exact ⟨a,l,b,by rw [Parallel.miss_mass]; linarith only [r]⟩

/-- Characterization at a tight budget. In particular all unused
branches are constant, even though the alphabets were arbitrary. -/
theorem exact_iff (h : Binding n t) :
    tableCosts n x y (talk f g) ≤ t ↔
      ∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1,
        prices n q r ≤ t ∧ Ordered x y (talk f g) q r := by
  constructor
  swap
  · rintro ⟨q,_,r,_,c,d⟩
    exact (d.costs n x y).trans_le c
  intro c
  obtain ⟨a,l,b,k⟩ := frequent n x y f g h c
  let u := miss f a
  let v := miss (g a) b
  have i : width x u ∈ Icc (0 : ℝ) 1 := ⟨width_nonneg _ _,l.le⟩
  have j : width y v ∈ Icc (0 : ℝ) 1 := ⟨width_nonneg _ _,k⟩
  have m : prices n (width x u) (width y v) ≤ t :=
    ⟨(focus_cost n x y f g a b l.le k).trans c.1,
      (miss_charge n x y f a l.le).trans ((second_cost n x y f g).symm.trans_le c.2.1),
      (focus_joint n x y f g a b l.le k).trans c.2.2⟩
  refine ⟨_,i,_,j,m,?_⟩
  obtain ⟨s,d,z⟩ := h.spent i j m
  have e := rigid n x y l.le k (focused f g a b) (c.1.trans_eq s.symm) (c.2.1.trans_eq d.symm)
  have w := (tableCosts_congr n x y e).symm.trans_le c
  have L := (exact_charge n x y (f := f) (a := a) rfl l.le
    ((second_cost n x y f g).symm.trans_le (c.2.1.trans_eq d.symm))).1
  have R := reply_pure n x y l k (w.1.trans_eq s.symm)
  rcases j.2.eq_or_lt with eq|lt
  · rw [eq] at R ⊢
    exact ordered_one x y L R e
  exact ⟨u,v,orientation n x y ⟨i.1,l⟩ ⟨j.1,lt⟩ L R
    ((silent_bound n x y).trans (w.2.2.trans_eq (z lt).symm)),e⟩

theorem frontier_iff {q r : ℝ} (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1)
    (h : side n.p q < binEntropy n.p)
    (k : Priority.left n.p q r < Priority.left n.p q 1 ∨ r = 1) :
    tableCosts n x y (talk f g) ≤ prices n q r ↔ Ordered x y (talk f g) q r := by
  refine ⟨fun c => ?_,fun d => (d.costs n x y).le⟩
  obtain ⟨u,i,v,j,l,w⟩ := (exact_iff n x y f g (frontier_binding n a b h k)).mp c
  obtain ⟨rfl,rfl⟩ := frontier_forces n a b h k i j l
  exact w

end Rati.Condensation.NoisyParity.Masks.Dialogue
