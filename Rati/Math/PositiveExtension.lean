/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Rati.Math.QuadraticExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted pairs characterize positive bounded extensions

Compare positive multiples of any two rows of a convex set.
The largest gain from choosing a subset of coordinates bounds
the label difference exactly when one bounded nonnegative
linear score represents all labels.
-/

@[expose] public section
noncomputable section
namespace Rati.Math.PositiveExtension
open Set Real

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}

def rays (s : Set E) := {u | ∃ a : ℝ, 0 ≤ a ∧ ∃ x ∈ s, u = a • x}

theorem convex_rays (h : Convex ℝ s) : Convex ℝ (rays s) := by
  rintro _ ⟨a,ha,x,hx,rfl⟩ _ ⟨b,hb,y,hy,rfl⟩ u v hu hv _
  rw [smul_smul,smul_smul]
  have hc := mul_nonneg hu ha
  have hd := mul_nonneg hv hb
  rcases (add_nonneg hc hd).eq_or_lt with he|hp
  · exact ⟨0,le_rfl,x,hx,by rw [show u*a=0 by linarith, show v*b=0 by linarith,
      zero_smul,zero_smul,add_zero]⟩
  have hh : u*a/(u*a+v*b) + v*b/(u*a+v*b) = 1 := by rw [← add_div,div_self hp.ne']
  refine ⟨_,hp.le,_,h hx hy (div_nonneg hc hp.le) (div_nonneg hd hp.le) hh,?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

variable {I : Type*} [Fintype I] {r : ℝ} {T : Set ((I → ℝ) × ℝ)}

def gain (x : I → ℝ) := ∑ i, max (x i) 0

theorem gain_add (x y : I → ℝ) : gain (x+y) ≤ gain x + gain y := by
  simp only [gain,Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => max_le
    (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

theorem gain_scale {a : ℝ} (ha : 0 < a) (x : I → ℝ) :
    gain (a • x) = a * gain x := by
  simp only [gain,Pi.smul_apply, smul_eq_mul,Finset.mul_sum,mul_max_of_nonneg _ _ ha.le,
    mul_zero]

theorem gain_test (x f : I → ℝ) (hf : ∀ i, f i ∈ Icc (0 : ℝ) r) :
    ∑ i, x i * f i ≤ r * gain x := by
  rw [gain,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm (x i)]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (hf i).1).trans
    (mul_le_mul_of_nonneg_right (hf i).2 (le_max_right _ _))

theorem positive (hr : 0 ≤ r) (ht : Convex ℝ T) (hn : T.Nonempty)
    (hd : ∀ x ∈ T, ∀ y ∈ T, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * x.2 - b * y.2 ≤ r * gain (a • x.1 - b • y.1)) :
    ∃ f : I → ℝ, (∀ i, f i ∈ Icc (0 : ℝ) r) ∧ ∀ x ∈ T, ∑ i, x.1 i * f i = x.2 := by
  classical
  obtain ⟨x₀,hx₀⟩ := hn
  have hz : 0 ∈ rays T := ⟨0,le_rfl,x₀,hx₀,(zero_smul _ _).symm⟩
  obtain ⟨g,hg,hb⟩ := QuadraticExtension.dominated (convex_rays ht) ⟨0,hz⟩
    (fun u => r * gain u) (by simp [gain])
    (fun a h u => by rw [gain_scale h,mul_left_comm])
    (fun x y => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (gain_add _ _) hr)
    (by
      rintro _ ⟨a,ha,x,hx,rfl⟩ _ ⟨b,hb,y,hy,rfl⟩
      exact hd x hx y hy a b ha hb)
  obtain ⟨f,hf⟩ := QuadraticExtension.coefficients g
  refine ⟨f,fun i => ?_,fun x hx => ?_⟩
  · have ht' (a : ℝ) : a * f i ≤ r * max a 0 := by
      have he : gain (Pi.single i a) = max a 0 := by
        rw [gain,Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        simp
      simpa [he,hf,Pi.single_apply] using hb (Pi.single i a)
    exact ⟨by simpa using ht' (-1),by simpa using ht' 1⟩
  have he := hg x ⟨1,zero_le_one,x,hx,(one_smul _ _).symm⟩ _ hz
  simpa [hf] using he

end Rati.Math.PositiveExtension
