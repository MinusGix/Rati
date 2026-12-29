/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryFraction

/-!
# The exact fraction of triangular discrimination retained

Take two source populations and process their hidden bits with
the same measurement channel. The entire change in their
triangular discrimination is determined by the midpoint bias.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist
open Channel.BinaryMixture Rati.Math.Triangular

variable {A Θ : Type*} [Fintype A] (K : Channel Bool A ℝ) (U : Channel Θ Bool ℝ)
  {s t u v m : ℝ}

theorem term_at_mean (hu : 0 ≤ u) (hv : 0 ≤ v) (hm : m ∈ Ioo (0 : ℝ) 1)
    (he : s + t = 2 * m) :
    (2*m*(1-m)) * term ((1-s)*u+s*v) ((1-t)*u+t*v) =
      (s-t)^2 * ((1-m)*v + m*u - u*v / ((1-m)*u+m*v)) := by
  have hp : 0 < 1-m := sub_pos.mpr hm.2
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · have h₁ : u = 0 := by linarith
    have h₂ : v = 0 := by linarith
    simp [h₁,h₂,term]
  have hd : 0 < (1-m)*u+m*v := by
    rcases hu.eq_or_lt with hl | hl
    · rw [← hl, mul_zero,zero_add]
      exact mul_pos hm.1 (by linarith)
    exact add_pos_of_pos_of_nonneg (mul_pos hp hl) (mul_nonneg hm.1.le hv)
  rw [term,show (1-s)*u+s*v+((1-t)*u+t*v) = 2*((1-m)*u+m*v) by
    linarith only [congrArg (fun a => a*u) he,congrArg (fun a => a*v) he],
    show (1-s)*u+s*v-((1-t)*u+t*v) = (s-t)*(v-u) by ring]
  field_simp
  ring

theorem normalize (x y : Θ) (hm : m ∈ Ioo (0 : ℝ) 1)
    (he : U x true + U y true = 2 * m) :
    (2*m*(1-m)) * (K.comp U x).triangular (K.comp U y) =
      (U x true - U y true)^2 * fraction K m := by
  have hi (i : A) := term_at_mean ((K false).nonneg i) ((K true).nonneg i) hm he
  change (∀ i, 2*m*(1-m) * term (row K (U x true) i) (row K (U y true) i) =
    (U x true-U y true)^2 * ((1-m)*K true i + m*K false i -
      K false i*K true i / row K m i)) at hi
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => hi i
  simp only [row_at,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    sum_eq_one,mul_one,sub_add_cancel] at hs
  exact hs

theorem normalized_input (x y : Θ) (hm : m ∈ Ioo (0 : ℝ) 1)
    (he : U x true + U y true = 2 * m) :
    (2*m*(1-m)) * (U x).triangular (U y) = (U x true - U y true)^2 := by
  have h := normalize Channel.id U x y hm he
  have hh : fraction (Channel.id (Θ:=Bool) (R:=ℝ)) m = 1 := by
    simp [fraction,Channel.id]
  rwa [Channel.id_comp,hh,mul_one] at h

theorem middle {x y : Θ} (hn : U x true ≠ U y true) :
    (U x true + U y true) / 2 ∈ Ioo (0 : ℝ) 1 := by
  have hx := (U x).nonneg true
  have hy := (U y).nonneg true
  have hx' := (U x).le_one true
  have hy' := (U y).le_one true
  rcases hn.lt_or_gt with h | h <;> constructor <;> linarith

theorem same_rows {x y : Θ} (he : U x true = U y true) : U x = U y := by
  ext b
  cases b <;> simp [complement,he]

theorem discrimination (x y : Θ) :
    (K.comp U x).triangular (K.comp U y) =
      (U x).triangular (U y) * fraction K ((U x true+U y true)/2) := by
  by_cases h : U x true = U y true
  · have hh : K.comp U x = K.comp U y := by simp [Channel.comp, same_rows U h]
    rw [hh,same_rows U h]
    simp [triangular,term_self]
  have hm := middle U h
  have he := mul_div_cancel₀ (U x true + U y true) (by norm_num : (2:ℝ) ≠ 0)
  apply mul_left_cancel₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hm.1)
    (sub_pos.mpr hm.2)).ne'
  rw [normalize K U _ _ hm he.symm,← mul_assoc,normalized_input U _ _ hm he.symm]

theorem raw_pos {x y : Θ} (hne : U x true ≠ U y true) : 0 < (U x).triangular (U y) := by
  by_contra! hh
  exact hne (by rw [same_of_comparison (L:=U) (x:=x) (y:=y) hh])

end Rati.Learning.SampleConversion.BinarySource
