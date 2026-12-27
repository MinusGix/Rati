/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueRigid

/-!
# Equality in the conditional prices determines the local tests
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local Parallel TwoReader

variable {I J S : Type} [Fintype I] [Fintype J] (n : Noise) (x : Axis I) (y : Axis J)
  {s : I × J → S} {u : I → Bool} {v : J → Bool} {q r : ℝ}

abbrev Ordered (x : Axis I) (y : Axis J) (s : I × J → S) (q r : ℝ) :=
  Marked x y s q r

theorem Ordered.costs (h : Ordered x y s q r) : tableCosts n x y s = prices n q r := by
  obtain ⟨u,v,a,e⟩ := h
  exact (tableCosts_congr n x y e).trans (aligned_costs n x y a)

/-- At full rate either orientation reveals the bit. Complementing
the reply renames the two branches on a miss. -/
theorem ordered_one (l : Pure x u q) (k : Pure y v 1)
    (e : ∀ w z, s w = s z ↔ flags u v w = flags u v z) : Ordered x y s q 1 := by
  have a := fun w z => (e w z).trans (complement u v w z)
  rcases l with ⟨i,j⟩|⟨i,j⟩ <;> rcases k with ⟨b,c⟩|⟨b,c⟩
  · exact ⟨u,v,.inl ⟨i,j,b,c⟩,e⟩
  · exact ⟨u,_,.inl ⟨i,j,by rw [rate_compl,c,sub_self],by rw [rate_compl,b,sub_zero]⟩,a⟩
  · exact ⟨u,_,.inr ⟨i,j,by rw [rate_compl,c,sub_self],by rw [rate_compl,b,sub_zero]⟩,a⟩
  exact ⟨u,v,.inr ⟨i,j,b,c⟩,e⟩

theorem reply_pure (l : width x u < 1) (k : width y v ≤ 1)
    (h : (tableCosts n x y (flags u v)).1 ≤ Priority.left n.p (width x u) (width y v)) :
    Pure y v (width y v) := by
  rcases (rate_mem y v false).1.eq_or_lt with a|a
  · exact Or.inl ⟨a.symm,by rw [width,← a,zero_add]⟩
  rcases (rate_mem y v true).1.eq_or_lt with b|b
  · exact Or.inr ⟨b.symm,by rw [width,← b,add_zero]⟩
  simp only [tableCosts,Local.given_left] at h
  exact (h.not_gt (follow_strict n (rate_mem _ _ _).1 (rate_mem _ _ _).1 l a b k)).elim

theorem silent_bound :
    rect n.p (1-rate x u false) (1-rate x u true) (1-rate y v false) (1-rate y v true) ≤
      (tableCosts n x y (flags u v)).2.2 := by
  simp only [tableCosts,Local.given_left,Local.given_right,Local.H_eq,← residual_eq,Local.residual]
  exact le_add_of_nonneg_left (add_nonneg
    (rect_nonneg n (rate_mem _ _ _).1 (rate_mem _ _ _).1 zero_le_one zero_le_one)
    (rect_nonneg n (sub_nonneg.mpr (rate_mem _ _ _).2) (sub_nonneg.mpr (rate_mem _ _ _).2)
      (rate_mem _ _ _).1 (rate_mem _ _ _).1))

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}

/-- The canonical priority announcement is an ordered test, on
the original source with these very events. -/
theorem priority_ordered {l : U → Bool} {k : V → Bool} (hl : μ.mass l true = q)
    (hk : ν.mass k true = r) :
    Ordered (Axis.ofMask μ) (Axis.ofMask ν) (priority l k) q r := by
  let f := fun i : Bool × U => i.1 && l i.2
  let g := fun j : Bool × V => j.1 && k j.2
  refine ⟨f,g,Or.inl ?_,?_⟩
  · simp [rate_ofMask,onBit,f,g,hl,hk]
    simp [Law.mass]
  simp [flags,priority,Local.reply,Masks.reply,flag,f,g,Bool.and_assoc]

end Rati.Condensation.NoisyParity.Masks.Dialogue
