/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Real.Sqrt

/-! # Adding asymptotic rates for nonnegative quantities

All nonnegativity conditions are eventual and the functions may
have zeros. The constants need only be uniform along the filter.
-/

@[expose] public section
namespace Rati.Math
open Asymptotics Filter

variable {X : Type*} {l : Filter X} {f g u v : X → ℝ} {a b : ℝ}

theorem bigO_nonneg_iff (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l, 0 ≤ g i) :
    f =O[l] g ↔ ∃ C : ℝ, ∀ᶠ i in l, f i ≤ C * g i := by
  rw [isBigO_iff]
  apply exists_congr
  intro C
  exact eventually_congr ((hf.and hg).mono fun i h => by
    rw [Real.norm_of_nonneg h.1, Real.norm_of_nonneg h.2])

theorem theta_bounds (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l, 0 ≤ g i)
    (h : ∀ᶠ i in l, f i ≤ a * g i ∧ g i ≤ b * f i) : f =Θ[l] g :=
  ⟨(bigO_nonneg_iff hf hg).mpr ⟨a, h.mono fun _ hi => hi.1⟩,
    (bigO_nonneg_iff hg hf).mpr ⟨b, h.mono fun _ hi => hi.2⟩⟩

theorem bigO_add_nonneg (h : f =O[l] g) (h' : u =O[l] v)
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l, 0 ≤ g i)
    (hu : ∀ᶠ i in l, 0 ≤ u i) (hv : ∀ᶠ i in l, 0 ≤ v i) :
    (fun i => f i + u i) =O[l] (fun i => g i + v i) := by
  obtain ⟨a, ha⟩ := (bigO_nonneg_iff hf hg).mp h
  obtain ⟨b, hb⟩ := (bigO_nonneg_iff hu hv).mp h'
  refine (bigO_nonneg_iff ((hf.and hu).mono fun _ h => add_nonneg h.1 h.2)
    ((hg.and hv).mono fun _ h => add_nonneg h.1 h.2)).mpr ⟨max a b, ?_⟩
  filter_upwards [ha, hb, hg, hv] with i hi hi' hgi hvi
  rw [mul_add]
  exact add_le_add (hi.trans (mul_le_mul_of_nonneg_right (le_max_left a b) hgi))
    (hi'.trans (mul_le_mul_of_nonneg_right (le_max_right a b) hvi))

theorem theta_add_nonneg (h : f =Θ[l] g) (h' : u =Θ[l] v)
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l, 0 ≤ g i)
    (hu : ∀ᶠ i in l, 0 ≤ u i) (hv : ∀ᶠ i in l, 0 ≤ v i) :
    (fun i => f i + u i) =Θ[l] (fun i => g i + v i) :=
  ⟨bigO_add_nonneg h.1 h'.1 hf hg hu hv, bigO_add_nonneg h.2 h'.2 hg hf hv hu⟩

end Rati.Math
