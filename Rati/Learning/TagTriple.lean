/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TagAverages

/-!
# Matching two moments with three public tags

Write each reliability as 1 minus d times a shortfall. In the
first instrument the shortfall is either zero or one. In the
second both possible shortfalls are strictly positive and have
the same first and second moments as the first. Splitting one
tag makes the frequencies of all three tags agree.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Tags
open Set Real Filter Topology ProbDist Rati.Math

namespace Triple

variable {w b : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1)

def weight (w : ℝ) := (1-w)/(1+3*w)

include hw in
theorem weight_pos : 0 < weight w := by
  have := hw.1
  exact div_pos (sub_pos.mpr hw.2) (by positivity)

def law (hw : w ∈ Ioo (0 : ℝ) 1) : ProbDist (Fin 3) ℝ where
  prob i := if i = 0 then w else if i = 1 then weight w else 1-w-weight w
  nonneg i := by
    have h₀ := hw.1
    have h₁ := weight_pos hw
    have e : weight w * (1+3*w) = 1-w := div_mul_cancel₀ _ (by positivity)
    split
    · exact h₀.le
    split
    · exact h₁.le
    linarith only [e,mul_pos h₁ h₀]
  sum_eq_one := by norm_num [Fin.sum_univ_succ]

theorem average (g : Fin 3 → ℝ) :
    (law hw).expect g = w*g 0 + (weight w*g 1 + (1-w-weight w)*g 2) := by
  simp [expect,law,Fin.sum_univ_succ]

def exactTag (d : ℝ) (i : Fin 3) := if i = 0 then 1 else 1-d

def noisyTag (w d : ℝ) (i : Fin 3) :=
  if i = 1 then 1-d*(1+w) else 1-d*(1-w)/2

theorem moments (d : ℝ) :
    (law hw).expect (exactTag d) = (law hw).expect (noisyTag w d) ∧
    (law hw).expect (fun i => exactTag d i ^ 2) =
      (law hw).expect (fun i => noisyTag w d i ^ 2) := by
  have h₀ := hw.1
  have h : 0 < 1+3*w := by positivity
  constructor <;> rw [average,average] <;> norm_num [exactTag,noisyTag,weight] <;>
    field_simp <;> ring

theorem choose (hb : b < 1) :
    ∃ u v : Fin 3 → ℝ,
      (∀ i, u i ∈ Icc b 1) ∧ (∀ i, v i ∈ Ico b 1) ∧ endpoint (law hw) u = w ∧
      (law hw).expect u = (law hw).expect v ∧
      (law hw).expect (fun i => u i ^ 2) = (law hw).expect (fun i => v i ^ 2) := by
  let d := (1-b)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hb)
  have e : 2*d = 1-b := by unfold d; ring
  refine ⟨exactTag d,noisyTag w d,fun i => ?_,fun i => ?_,?_,moments hw d⟩
  · unfold exactTag
    split
    · exact ⟨hb.le,le_rfl⟩
    exact ⟨by linarith,by linarith⟩
  · have h₀ := mul_pos hd hw.1
    have h₁ := mul_lt_mul_of_pos_left hw.2 hd
    unfold noisyTag
    split <;> constructor <;> linarith
  have he : 1-d ≠ 1 := by linarith
  rw [endpoint,average]
  norm_num [exactTag,he]

end Triple

end Rati.Learning.SampleConversion.BinarySource.Tags
