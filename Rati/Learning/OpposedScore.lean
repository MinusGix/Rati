/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OpposedGaps
import Rati.Learning.PanelEstimator

/-! # One threshold separates the two sets of costly mistakes

The same bounded table applies to both signs of the payoff gap.
Only require a margin for truths where a mistake costs at least r.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
variable [TopologicalSpace W] {M : Mixtures W}
variable [CompactSpace W] [Nonempty W] {t r a b : ℝ}

omit [Nonempty W] in
theorem opposed_score_of_bound (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (ht : 0 ≤ t)
    (h : ∀ v w, r ≤ g v → g w ≤ -r → g v - g w ≤ t * separation N p v w)
    (hx : r ≤ g x) (hy : g y ≤ -r) :
    ∃ s : (Σ i, Y i) → ℝ, ∃ c : ℝ, (∀ j, s j ∈ Icc (-1 : ℝ) 1) ∧
      (∀ x, r ≤ g x → g x + t * quadratic s (counts N p x) ≤
        c + 2*t * linear s (counts N p x)) ∧
      (∀ y, g y ≤ -r → c + 2*t * linear s (counts N p y) ≤
        g y - t * quadratic s (counts N p y)) := by
  let T := range fun w => (counts N p w, g w)
  let U := T ∩ {z | r ≤ z.2}
  let V := T ∩ {z | z.2 ≤ -r}
  have hc : IsCompact T := isCompact_range ((hp.counts_continuous N).prodMk hg)
  have hk : Convex ℝ T := ha.convex_counts N hm
  have hn : ∀ z ∈ T, ∀ j, 0 ≤ z.1 j := by
    rintro _ ⟨w, rfl⟩
    exact counts_nonneg N p w
  have h₁ : IsCompact U := hc.inter_right (isClosed_le continuous_const continuous_snd)
  have h₂ : IsCompact V := hc.inter_right (isClosed_le continuous_snd continuous_const)
  have hl : IsLinearMap ℝ (Prod.snd : (((Σ i, Y i) → ℝ) × ℝ) → ℝ) :=
    (LinearMap.snd ℝ _ ℝ).isLinear
  have hu : Convex ℝ U := hk.inter (convex_halfSpace_ge hl _)
  have hv : Convex ℝ V := hk.inter (convex_halfSpace_le hl _)
  have hxu : U.Nonempty := ⟨_, ⟨x, rfl⟩, hx⟩
  have hyv : V.Nonempty := ⟨_, ⟨y, rfl⟩, hy⟩
  have hh : ∀ z ∈ U, ∀ w ∈ V, z.2 - w.2 ≤ t * distance z.1 w.1 := by
    rintro _ ⟨⟨v, rfl⟩, hb⟩ _ ⟨⟨w, rfl⟩, ha'⟩
    change r ≤ g v at hb
    change g w ≤ -r at ha'
    exact h v w hb ha'
  obtain ⟨s, c, hs, hu', hv'⟩ := threshold_score h₁ hu hxu (fun z hz => hn z hz.1)
    h₂ hv hyv (fun z hz => hn z hz.1) ht hh
  exact ⟨s, c, hs, fun v h => hu' (counts N p v, g v) ⟨⟨v, rfl⟩, h⟩,
    fun v h => hv' (counts N p v, g v) ⟨⟨v, rfl⟩, h⟩⟩

theorem opposed_score (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) (hr : opposition N p g < r)
    (hx : r ≤ g x) (hy : g y ≤ -r) :
    ∃ s : (Σ i, Y i) → ℝ, ∃ c : ℝ, (∀ j, s j ∈ Icc (-1 : ℝ) 1) ∧
      (∀ x, r ≤ g x → g x + 2*r * quadratic s (counts N p x) ≤
        c + 2*(2*r) * linear s (counts N p x)) ∧
      (∀ y, g y ≤ -r → c + 2*(2*r) * linear s (counts N p y) ≤
        g y - 2*r * quadratic s (counts N p y)) := by
  have hr' : 0 < r := (opposition_nonneg N hp hg).trans_lt hr
  exact opposed_score_of_bound N hp ha hg hm (by positivity : 0 ≤ 2*r)
    (fun _ _ => opposed_separation N hp ha hg hm hr) hx hy

end Rati.Learning.Experiments.Panels
