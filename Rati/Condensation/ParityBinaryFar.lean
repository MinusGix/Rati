/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinarySingles

/-!
# Why announcing only on agreements cannot save
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    {T : Channel n I J S} {x : ℝ} {i : I} {j : J}

theorem Single.holes (l : T.Single x i) (s : T.line i T.z ≤ 0.06) :
    T.Pays ⟨0,0.06,1,0,0,5⟩ 0 := by
  apply l.charge
  norm_num
  exact ⟨(T.line i).nonneg _,by linarith only [s]⟩

theorem Single.many (l : T.Single x i) (s : 0.06 ≤ T.line i T.z) :
    T.Pays ⟨0.06,0.5,1,0,0,5⟩ 0 := by
  apply l.charge
  norm_num
  constructor <;> linarith only [s,l.quiet]

/-- When x is at least 0.08, the only surviving shape before accounting
for the split of the labels has many silent cells on both marked lines. -/
abbrev Far (x : ℝ) := x ∈ Icc ((0.08 : ℚ) : ℝ) (0.11 : ℚ)

/-- These exclusions suffice even when the two marked lines only
announce on agreements. The budget can vary across the interval. -/
structure FarChecks (n : Noise) (t : ℝ) : Prop where
  density : 2 * (1 - n.p) ∈ Icc (1.6 : ℝ) 1.68
  farOpposite : RulesOut n t Cases.farOppositeCase 0.08 0.11
  uneven : RulesOut n t Cases.unevenCase 0.08 0.11
  manyHoles : RulesOut n t Cases.manyHolesCase 0.08 0.11
  fewHoles : RulesOut n t Cases.fewHolesCase 0.08 0.11
  farMass : RulesOut n t Cases.farMassCase 0.08 0.11
  extra : RulesOut n t Cases.extraCase 0.08 0.11
  sparse : RulesOut n t Cases.sparseCase 0.08 0.11
  charge : RulesOut n t Cases.chargeCase 0.08 0.11

theorem at_gate (h : Span n) : FarChecks n n.target := by
  refine ⟨?_,Cases.farOpposite h,Cases.uneven h,Cases.manyHoles h,Cases.fewHoles h,
    Cases.farMass h,Cases.extra h,Cases.sparse h,Cases.charge h⟩
  norm_num [Span,Bound.low,Bound.high] at h
  constructor <;> linarith

variable {t : ℝ} (w : T.Under t) (h : FarChecks n t) (hx : Far x)
    (l : T.Single x i) (r : T.swap.Single x j)
include w h hx l r

private theorem some_holes : 0.12 < T.line i T.z := by
  by_contra! low
  have m : T.Pays ⟨0,0.12,1,0,0,5⟩ 0 := by
    apply l.charge
    norm_num
    exact ⟨(T.line i).nonneg _,by linarith only [low]⟩
  rcases le_total 0.06 (T.swap.line j T.z) with a|a
  · exact l.reject r h.uneven w hx T.free m (r.many a)
  rcases le_total 0.06 (T.line i T.z) with b|b
  · have g : T.swap.Pays ⟨0,0.12,1,0,0,5⟩ 0 := by
      apply r.charge
      rw [show T.swap.z = T.z from rfl]
      norm_num
      exact ⟨(T.swap.line j).nonneg _,by linarith only [a]⟩
    exact r.reject l h.uneven w.flip hx T.swap.free g (l.many b)
  exact l.reject r h.fewHoles w hx T.free (l.holes b) (r.holes a)

private theorem silence_limits : T.line i T.z ∈ Icc (0.12 : ℝ) 0.18 := by
  refine ⟨(some_holes w h hx l r).le,?_⟩
  by_contra! big
  refine l.reject r h.manyHoles w hx T.free (l.charge ?_) T.swap.plain
  norm_num
  constructor <;> linarith only [l.quiet,big]

private theorem binary_cost : T.Pays ⟨0.12,0.18,1,0,0,5⟩ 0 := by
  have z := silence_limits w h hx l r
  apply l.charge
  norm_num at z ⊢
  exact z

private theorem entropy_limit :
    entropy (T.swap.line j) < binEntropy (T.swap.line j T.z) + 0.08 := by
  by_contra! e
  refine l.reject r h.extra w hx T.free (binary_cost w h hx l r) (b := 0) ?_
  intro k big
  rw [(r.only k).mp big]
  have z := silence_limits w.flip h hx r l
  refine ⟨?_,?_⟩
  · norm_num at z ⊢
    exact z
  intro a ha
  have b := mul_le_mul_of_nonneg_left e ha.1
  change a * (((1:ℚ):ℝ) * _ + ((0.08:ℚ):ℝ)) + ((0:ℚ):ℝ) ≤ _ + 0
  rw [show T.swap.z = T.z from rfl]
  norm_num at b ⊢
  exact b

theorem Under.no_far : False := by
  have eq : T.x.bit i = T.y.bit j := by
    by_contra d
    exact l.reject r h.farOpposite w hx (l.different r d) T.plain T.swap.plain
  have left := binary_cost w h hx l r
  have right := binary_cost w.flip h hx r l
  have m : T.mass ≤ 0.155 := by
    by_contra! high
    exact l.reject r h.farMass w hx T.free left right (crowded := fun _ => high.le)
  have a := (silence_limits w h hx l r).2
  have b := (silence_limits w.flip h hx r l).2
  have d := h.density
  have p : 0.075 ≤ x := by norm_num [Far] at hx; linarith
  rcases (l.corner r eq).split p d m a b with u|v|small|charge
  · exact (entropy_limit w.flip h hx r l).not_ge u
  · exact (entropy_limit w h hx l r).not_ge v
  · exact l.reject r h.sparse w hx (l.thin r eq small) left right
  refine l.reject r h.charge w hx T.free left (b := 0.04) ?_
    (by linarith only [charge])
  intro k big
  rw [(r.only k).mp big]
  have z := right j r.active
  refine ⟨z.1,?_⟩
  intro c hc
  have y := z.2 c hc
  norm_num at y ⊢
  exact y

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
