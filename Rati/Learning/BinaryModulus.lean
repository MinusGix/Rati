/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelMixture

/-! # A modulus for a choice between two actions

The signed payoff gap determines the better action. Compare
close truths that disagree about its sign. Use the smaller
stake since it bounds the price of choosing a single action
for both truths.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
variable [TopologicalSpace W] {M : Mixtures W}
variable [CompactSpace W] [Nonempty W] {t r a b : ℝ}

def stake (g : W → ℝ) (x y : W) := max 0 (min (g x) (-g y))

def opposition (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (g : W → ℝ) :=
  sSup {s | ∃ x y, separation N p x y ≤ 1 ∧ s = stake g x y}

theorem opposition_greatest (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    IsGreatest {s | ∃ x y, separation N p x y ≤ 1 ∧ s = stake g x y}
      (opposition N p g) := by
  let f := fun z : W × W => stake g z.1 z.2
  have hc : Continuous f :=
    continuous_const.max ((hg.comp continuous_fst).min (hg.comp continuous_snd).neg)
  obtain ⟨x⟩ := ‹Nonempty W›
  obtain ⟨z, hz, hm⟩ := (hp.close_pairs N).isCompact.exists_isMaxOn
    ⟨(x, x), show separation N p x x ≤ 1 by rw [separation_self]; exact zero_le_one⟩
    hc.continuousOn
  have he : IsGreatest {s | ∃ x y, separation N p x y ≤ 1 ∧ s = stake g x y} (f z) := by
    refine ⟨⟨z.1, z.2, hz, rfl⟩, ?_⟩
    rintro _ ⟨u, v, h, rfl⟩
    exact hm (show (u, v) ∈ {q : W × W | separation N p q.1 q.2 ≤ 1} from h)
  rwa [opposition, he.csSup_eq]

theorem opposition_attained (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    ∃ x y, separation N p x y ≤ 1 ∧ opposition N p g = stake g x y :=
  (opposition_greatest N hp hg).1

theorem opposition_nonneg (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    0 ≤ opposition N p g := by
  obtain ⟨x, y, _, h⟩ := opposition_attained N hp hg
  rw [h]
  exact le_max_left _ _

theorem stake_le_opposition (hp : ContinuousLaws p) (hg : Continuous g)
    (h : separation N p x y ≤ 1) : stake g x y ≤ opposition N p g :=
  (opposition_greatest N hp hg).2 ⟨x,y,h,rfl⟩

theorem opposition_le_modulus (N : I → ℕ) (hp : ContinuousLaws p) (hg : Continuous g) :
    2 * opposition N p g ≤ modulus N p g := by
  obtain ⟨x, y, hh, h⟩ := opposition_attained N hp hg
  rw [h, stake, mul_max_of_nonneg _ _ zero_le_two]
  refine max_le (by simpa only [mul_zero] using modulus_nonneg N hp hg) ?_
  linarith only [(le_abs_self _).trans (modulus_bound hp hg hh),
    min_le_left (g x) (-g y), min_le_right (g x) (-g y)]

/-- If the gap ranges from -a to b, retaining a fraction t of
each truth allows centering a maximizing pair around the tie
whenever t ≤ min(a,b)/(a+b) for positive a,b. -/
theorem center_pair (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (hl : g x = -a) (hu : g y = b)
    (hb : ∀ z, g z ∈ Icc (-a) b) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht₁ : t * b ≤ (1 - t) * a) (ht₂ : t * a ≤ (1 - t) * b) :
    ∃ v w, separation N p v w ≤ 1 ∧
      g v = t * modulus N p g / 2 ∧ g w = -(t * modulus N p g / 2) := by
  obtain ⟨u, v, h, he⟩ := modulus_attained N hp hg
  let f (s : ℝ) := (1 - t) * g (M.mix x y s) + t * ((g u + g v) / 2)
  have hc : Continuous f :=
    (continuous_const.mul (hg.comp (M.line x y))).add continuous_const
  have hz : (0 : ℝ) ∈ Icc (f 0) (f 1) := by
    simp only [f, M.left, M.right, hl, hu, mem_Icc]
    constructor
    · linarith only [ht₁, mul_le_mul_of_nonneg_left (hb u).2 ht.1,
        mul_le_mul_of_nonneg_left (hb v).2 ht.1]
    linarith only [ht₂, mul_le_mul_of_nonneg_left (hb u).1 ht.1,
      mul_le_mul_of_nonneg_left (hb v).1 ht.1]
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hz
  unfold f at hs
  refine ⟨_, _, (ha.background N u v (M.mix x y s) ht).trans ?_, ?_, ?_⟩
  · exact (mul_le_of_le_one_left (separation_nonneg _ _ _ _) ht.2).trans h
  · rw [hm _ _ _ ht, he]
    linarith only [hs]
  rw [hm _ _ _ ht, he]
  linarith only [hs]

theorem modulus_le_opposition (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (hl : g x = -a) (hu : g y = b)
    (hb : ∀ z, g z ∈ Icc (-a) b) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht₁ : t * b ≤ (1 - t) * a) (ht₂ : t * a ≤ (1 - t) * b) :
    t * modulus N p g ≤ 2 * opposition N p g := by
  obtain ⟨v, w, h, hv, hw⟩ := center_pair N hp ha hg hm hl hu hb ht ht₁ ht₂
  have hh := stake_le_opposition hp hg h
  rw [stake, hv, hw, neg_neg, min_self] at hh
  linarith only [(le_max_right _ _).trans hh]

end Rati.Learning.Experiments.Panels
