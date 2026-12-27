/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.RewardTrim
import Rati.Learning.TwoStateThreeActions

/-!
# Comparing any two observations of a common intermediate bit

The original state may be arbitrarily large. One family of
effective weights on the bit works for all subsequent channels,
even when the number of actions is fixed in advance.
-/

noncomputable section
namespace Rati.Learning.Channel.Intermediate
open Set Rati.Math

variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]
    (C : Channel X Bool ℝ) (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ)
    {W : Set (X → ℝ)} {ε : ℝ}

/-- Equality at every prescribed action alphabet, including
binary decisions. No regularity assumptions on W are needed. -/
theorem actions (A : Type) [Fintype A] [Nonempty A] (W : Set (X → ℝ)) (r : ℝ) :
    (∃ u ∈ tests (A := A) W, r = (L.comp C).optimum u - (K.comp C).optimum u) ↔
      ∃ v ∈ tests (A := A) (weights C W), r = L.optimum v - K.optimum v := by
  constructor
  · rintro ⟨u,b,rfl⟩
    obtain ⟨v,f,_,h⟩ := trim C b
    exact ⟨v,f,by rw [h,h,add_sub_add_left_eq_sub]⟩
  rintro ⟨v,f,rfl⟩
  obtain ⟨u,b,d,h⟩ := lift C f
  have e (i a) : reduce C u i a = d i + 1 * v i a := by rw [one_mul,h]
  exact ⟨u,b,by rw [optimum_comp,optimum_comp,row_affine L _ zero_le_one e,
    row_affine K _ zero_le_one e,add_sub_add_left_eq_sub,one_mul,one_mul]⟩

theorem bound (A : Type) [Fintype A] [Nonempty A] (W : Set (X → ℝ)) :
    (∀ u ∈ tests (A := A) W, (L.comp C).optimum u ≤ (K.comp C).optimum u + ε) ↔
      ∀ v ∈ tests (A := A) (weights C W), L.optimum v ≤ K.optimum v + ε := by
  constructor
  · intro h v g
    obtain ⟨u,b,e⟩ := (actions C K L A W _).mpr ⟨v,g,rfl⟩
    exact sub_le_iff_le_add'.mp (e.trans_le (sub_le_iff_le_add'.mpr (h u b)))
  intro h u b
  obtain ⟨v,g,e⟩ := (actions C K L A W _).mp ⟨u,b,rfl⟩
  exact sub_le_iff_le_add'.mp (e.trans_le (sub_le_iff_le_add'.mpr (h v g)))

private theorem mem {K : Channel X Y ℝ} {L : Channel X Z ℝ} {r : ℝ} :
    r ∈ K.gainsOn L W ↔ ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D),
      ∃ u ∈ tests (A := D) W, r = L.optimum u - K.optimum u := by
  rw [gainsOn,mem_iUnion₂]
  constructor
  · rintro ⟨w,b,D,f,h,v,g,rfl⟩
    exact ⟨D,f,h,v,⟨w,b,g⟩,rfl⟩
  rintro ⟨D,f,h,v,⟨w,b,g⟩,rfl⟩
  exact ⟨w,b,mem_gains _ _ g⟩

theorem gains (W : Set (X → ℝ)) :
    (K.comp C).gainsOn (L.comp C) W = K.gainsOn L (weights C W) := by
  ext r
  rw [mem,mem]
  exact exists_congr fun D => exists_congr fun _ => exists_congr fun _ => actions C K L D W r

variable [Nonempty Z] (c : Convex ℝ W) (p : ∀ w ∈ W, ∀ x, 0 ≤ w x)
include c p

/-- The same minimum error. The optimizing simulators on the two
sides are allowed to differ. -/
theorem simulation :
    (K.comp C).SimulatesOn (L.comp C) W ε ↔ K.SimulatesOn L (weights C W) ε := by
  rw [gainsOn_iff c p,gains,gainsOn_iff (convex C c) (nonneg C)]

/-- Three actions suffice independently of the numbers of original
states and final observations. -/
theorem three_iff :
    (K.comp C).SimulatesOn (L.comp C) W ε ↔ ∀ u ∈ tests (A := Option Bool) W,
      (L.comp C).optimum u ≤ (K.comp C).optimum u + ε := by
  rw [simulation C K L c p,bound,TwoState.three_iff K L (convex C c) (nonneg C)]

theorem sharp_three (k : IsCompact W) (e : W.Nonempty) :
    ∃ u ∈ tests (A := Option Bool) W,
      IsGreatest ((K.comp C).gainsOn (L.comp C) W)
        ((L.comp C).optimum u - (K.comp C).optimum u) := by
  obtain ⟨v,g,_,h⟩ := TwoState.sharp_three K L (convex C c) (nonneg C) (compact C p k)
    ⟨_,zero_mem C p e⟩
  obtain ⟨u,b,t⟩ := (actions C K L (Option Bool) W _).mpr ⟨v,g,rfl⟩
  exact ⟨u,b,by rw [← t,gains]; exact h⟩

end Rati.Learning.Channel.Intermediate
