/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryLocation

/-!
# Checking the width and shape exclusions for a noise interval

The search supplies the common bias at the endpoints and two sorts
of certificates. Rectangles apply before determining which coin face
can be marked. Once that is known the widths share a single variable.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Check Priority.Diagonal

namespace Chart

inductive Wide where
  | direct (all : Bound.Tree)
  | split (opposite uneven many few mass extra sparse charge : Bound.Tree)

def Wide.valid (s : Slice) : Wide → Bool
  | .direct all => all.valid s Cases.tinyCase 0.08 0.11
  | .split o u m f w e p c =>
    decide (0.16 ≤ s.p ∧ s.q ≤ 0.2) &&
    o.valid s Cases.farOppositeCase 0.08 0.11 &&
    u.valid s Cases.unevenCase 0.08 0.11 &&
    m.valid s Cases.manyHolesCase 0.08 0.11 &&
    f.valid s Cases.fewHolesCase 0.08 0.11 &&
    w.valid s Cases.farMassCase 0.08 0.11 &&
    e.valid s Cases.extraCase 0.08 0.11 &&
    p.valid s Cases.sparseCase 0.08 0.11 &&
    c.valid s Cases.chargeCase 0.08 0.11

variable {s : Slice} {n : Noise}

theorem Wide.sound (v : Bound.Covers s n (value n)) (w : Wide) (ok : w.valid s) :
    RulesOut n (value n) Cases.tinyCase 0.08 0.11 ∨ Channel.FarChecks n (value n) := by
  cases w with
  | direct a => exact Or.inl (a.excludesAt ok v)
  | split o u m f w e p c =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,i⟩,j⟩,k⟩,l⟩,g⟩,h⟩,y⟩,z⟩ := ok
    refine Or.inr ⟨?_,o.excludesAt i v,u.excludesAt j v,m.excludesAt k v,f.excludesAt l v,
      w.excludesAt g v,e.excludesAt h v,p.excludesAt y v,c.excludesAt z v⟩
    have lo : (0.16:ℝ) ≤ s.p := by
      simpa using (Rat.cast_le (K := ℝ)).mpr a
    have hi : (s.q:ℝ) ≤ 0.2 := by
      simpa using (Rat.cast_le (K := ℝ)).mpr b
    constructor <;> linarith only [lo,hi,v.range.1,v.range.2]

structure Data where
  empty : Grid
  outer : Grid
  wide : Grid
  mixed : Bound.Tree
  small : Bound.Tree
  large : Bound.Tree
  tiny : Bound.Tree
  holes : Bound.Tree
  mass : Bound.Tree
  far : Wide

def Data.valid (d : Data) (s : Slice) (x y : ℚ) : Bool :=
  (decide (s.p ∈ Ioo (0 : ℚ) 1 ∧ s.q ∈ Ioo (0 : ℚ) 1 ∧ s.θ ∈ Ico (0 : ℚ) 1) &&
    (Move.mk x y x y).test s.p s.q s.t s.u s.a s.b) &&
  (decide (1/2 ≤ s.θ ∧ s.θ ≤ 0.54 ∧ s.q ≤ 0.3) &&
    d.empty.check s 0 0 0 0.5 &&
    d.outer.check s 0.11 0.5 0.11 0.5 &&
    d.wide.check s 0 0.11 0.39 0.5) &&
  (d.mixed.valid s Cases.asymmetricCase 0 0.11 &&
    d.small.valid s Cases.balancedCase 0 0.0055 &&
    d.large.valid s Cases.balancedCase 0.04 0.11 &&
    d.tiny.valid s Cases.tinyCase 0 0.011 &&
    d.holes.valid s Cases.gapCase 0.011 0.08 &&
    d.mass.valid s Cases.nearMassCase 0.011 0.08 &&
    d.far.valid s)

theorem Data.sound (d : Data) (s : Slice) (x y : ℚ) (ok : d.valid s x y) : Covered s.p s.q := by
  intro n hn
  obtain ⟨⟨b,u⟩,h⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  have hs := diagonal_slice (s := s) (x := x) (y := y) b
  have v := Bound.covers hs hn
  simp only [Bool.and_eq_true,decide_eq_true_eq] at u h
  obtain ⟨⟨⟨⟨a,c,f⟩,g⟩,j⟩,k⟩ := u
  obtain ⟨⟨⟨⟨⟨⟨i,l⟩,m⟩,r⟩,t⟩,w⟩,e⟩ := h
  refine ⟨⟨s.θ,?_⟩,d.mixed.excludesAt i v,d.small.excludesAt l v,d.large.excludesAt m v,
    d.tiny.excludesAt r v,d.holes.excludesAt t v,d.mass.excludesAt w v,d.far.sound v e⟩
  have hi : (s.θ:ℝ) ≤ 0.54 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr c
  have top : (s.q:ℝ) ≤ 0.3 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr f
  refine ⟨⟨?_,hi⟩,by linarith only [hn.2,hi,top],?_,?_,?_⟩
  · simpa using (Rat.cast_le (K := ℝ)).mpr a
  · simpa only [Rat.cast_zero, Rat.cast_ofScientific] using d.empty.sound hs g n hn
  · simpa only [Rat.cast_ofScientific] using d.outer.sound hs j n hn
  simpa only [Rat.cast_zero, Rat.cast_ofScientific] using (d.wide.sound hs k).flip n hn

end Chart

end Rati.Condensation.NoisyParity.Masks.Binary
