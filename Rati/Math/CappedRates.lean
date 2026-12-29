/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.NonnegativeRates

/-! # Taking the smaller of two nonnegative rates

The rates may vanish or cross at arbitrary indices. Capping at
a positive constant preserves convergence to zero.
-/

noncomputable section
namespace Rati.Math
open Filter Asymptotics
open scoped Topology

variable {X : Type*} {l : Filter X} {f g u v : X → ℝ} {a b : ℝ}

theorem bigO_min_nonneg (h : f =O[l] g) (h' : u =O[l] v)
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l, 0 ≤ g i)
    (hu : ∀ᶠ i in l, 0 ≤ u i) (hv : ∀ᶠ i in l, 0 ≤ v i) :
    (fun i => min (f i) (u i)) =O[l] fun i => min (g i) (v i) := by
  obtain ⟨a, ha⟩ := (bigO_nonneg_iff hf hg).mp h
  obtain ⟨b, hb⟩ := (bigO_nonneg_iff hu hv).mp h'
  refine (bigO_nonneg_iff ((hf.and hu).mono fun _ h => le_min h.1 h.2)
    ((hg.and hv).mono fun _ h => le_min h.1 h.2)).mpr ⟨max 0 (max a b), ?_⟩
  filter_upwards [ha, hb, hg, hv] with i hi hi' hgi hvi
  rw [mul_min_of_nonneg _ _ (le_max_left _ _)]
  exact min_le_min (hi.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hgi))
    (hi'.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hvi))

theorem theta_min_nonneg (h : f =Θ[l] g) (h' : u =Θ[l] v)
    (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l, 0 ≤ g i)
    (hu : ∀ᶠ i in l, 0 ≤ u i) (hv : ∀ᶠ i in l, 0 ≤ v i) :
    (fun i => min (f i) (u i)) =Θ[l] fun i => min (g i) (v i) :=
  ⟨bigO_min_nonneg h.1 h'.1 hf hg hu hv, bigO_min_nonneg h.2 h'.2 hg hf hv hu⟩

theorem tendsto_min_zero_iff (ha : 0 < a) :
    Tendsto (fun i => min a (f i)) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    refine h.congr' ?_
    filter_upwards [h.eventually (gt_mem_nhds ha)] with i hi
    exact min_eq_right ((min_lt_iff.mp hi).resolve_left (lt_irrefl a)).le
  intro h
  simpa only [min_eq_right ha.le] using (tendsto_const_nhds (x := a)).min h

theorem tendsto_sum_zero_iff (hf : ∀ᶠ i in l, 0 ≤ f i) (hg : ∀ᶠ i in l, 0 ≤ g i) :
    Tendsto (fun i => f i + g i) l (𝓝 0) ↔ Tendsto f l (𝓝 0) ∧ Tendsto g l (𝓝 0) := by
  constructor
  · intro h
    exact ⟨squeeze_zero' hf (hg.mono fun _ hi => le_add_of_nonneg_right hi) h,
      squeeze_zero' hg (hf.mono fun _ hi => le_add_of_nonneg_left hi) h⟩
  rintro ⟨h, h'⟩
  simpa only [add_zero] using h.add h'

end Rati.Math
