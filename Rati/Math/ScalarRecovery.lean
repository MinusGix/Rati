/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Recovering a scalar from imprecise observations

For a compact convex set of feasible pairs (observation, target),
an affine estimator is as good as any function for uniform absolute
error, even with a bounded observation error.
-/

public section
namespace Rati.Math.ScalarRecovery

open Set Metric
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (E × ℝ)} {ε r : ℝ}

/-- Translate the set vertically by twice the tolerance. A separating
hyperplane, normalized by its vertical component, gives the report. -/
theorem affine_of_fibers (hc : Convex ℝ s) (hk : IsCompact s) (hε : 0 < ε)
    (h : ∀ x a b, (x, a) ∈ s → (x, b) ∈ s → |a - b| < 2 * ε) :
    ∃ L : E →L[ℝ] ℝ, ∃ c : ℝ, ∀ x a, (x, a) ∈ s → |L x + c - a| < ε := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨⟨x₀, a₀⟩, h₀⟩
  · exact ⟨0, 0, fun _ _ h => h.elim⟩
  let z : E × ℝ := (0, 2 * ε)
  have hd : Disjoint s (s + {z}) := by
    refine disjoint_left.mpr ?_
    rintro _ ha ⟨⟨x, b⟩, hb, _, rfl, rfl⟩
    have hh : (x, b + 2 * ε) ∈ s := by simpa [z] using ha
    linarith [(abs_lt.mp (h _ _ _ hh hb)).2]
  obtain ⟨φ, u, v, hlo, huv, hhi⟩ :=
    geometric_hahn_banach_compact_closed hc hk (hc.add (convex_singleton _))
      (hk.add isCompact_singleton).isClosed hd
  let d := φ (0, 1)
  have shift : φ z = 2 * ε * d := by
    rw [show z = (2 * ε) • ((0, 1) : E × ℝ) by simp [z, Prod.smul_mk], map_smul]
    rfl
  have gap (x : E) (a : ℝ) (ha : (x, a) ∈ s) := by
    have hh := hhi ((x, a) + z) (mem_add.mpr ⟨_, ha, z, rfl, rfl⟩)
    rw [map_add, shift] at hh
    exact huv.trans hh
  have hd' : 0 < d := by
    have : 0 < 2 * ε * d := by linarith [hlo _ h₀, gap _ _ h₀]
    exact pos_of_mul_pos_right this (by linarith)
  let L := φ.comp (ContinuousLinearMap.inl ℝ E ℝ)
  refine ⟨(-d⁻¹) • L, u / d - ε, fun x a ha => ?_⟩
  have splitφ : φ (x, a) = L x + a * d := by
    rw [show (x, a) = (x, 0) + a • ((0, 1) : E × ℝ) by simp [Prod.smul_mk],
      map_add, map_smul]
    rfl
  have hl := hlo _ ha
  have hu := gap x a ha
  rw [splitφ] at hl hu
  change |-d⁻¹ * L x + (u / d - ε) - a| < ε
  apply abs_lt.mpr
  constructor <;> field_simp <;> linarith

/-- If observations may be perturbed by r, pairs at distance at
most 2r are precisely those which can give the same input. -/
theorem necessary {g : E → ℝ}
    (h : ∀ x a, (x, a) ∈ s → ∀ y, dist y x ≤ r → |g y - a| < ε)
    (x y : E) (a b : ℝ) (hx : (x, a) ∈ s) (hy : (y, b) ∈ s) (hd : dist x y ≤ 2 * r) :
    |a - b| < 2 * ε := by
  have h₁ := h x a hx (midpoint ℝ x y) (by
    rw [dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith)
  have h₂ := h y b hy (midpoint ℝ x y) (by
    rw [dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith)
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith

variable [FiniteDimensional ℝ E]

/-- Exact deterministic error criterion. The decoder must succeed
at all points in the closed observation ball, including off the
set of feasible observations. -/
theorem robust_iff (hc : Convex ℝ s) (hk : IsCompact s) (hε : 0 < ε) :
    (∃ L : E →L[ℝ] ℝ, ∃ c : ℝ, ∀ x a, (x, a) ∈ s →
      ∀ y, dist y x ≤ r → |L y + c - a| < ε) ↔
    ∀ x y a b, (x, a) ∈ s → (y, b) ∈ s → dist x y ≤ 2 * r → |a - b| < 2 * ε := by
  refine ⟨fun ⟨L, c, h⟩ => necessary (g := fun y => L y + c) h, fun h => ?_⟩
  let T := closedBall (0 : E) r ×ˢ ({0} : Set ℝ)
  have hc' : Convex ℝ T := (convex_closedBall _ _).prod (convex_singleton _)
  have hk' : IsCompact T := (isCompact_closedBall _ _).prod isCompact_singleton
  have he (y : E) (a : ℝ) :
      (y, a) ∈ s + T ↔ ∃ x, (x, a) ∈ s ∧ dist y x ≤ r := by
    constructor
    · rintro ⟨⟨x, b⟩, hx, ⟨v, w⟩, ⟨hv, hw⟩, hxy⟩
      change w = 0 at hw
      subst w
      have hb : b = a := by simpa using congrArg Prod.snd hxy
      have hz : x + v = y := congrArg Prod.fst hxy
      subst b y
      exact ⟨x, hx, by simpa [mem_closedBall] using hv⟩
    rintro ⟨x, hx, hd⟩
    exact mem_add.mpr ⟨_, hx, (y - x, 0), ⟨by simpa [mem_closedBall, dist_eq_norm] using hd, rfl⟩,
      by simp⟩
  have hh : ∀ y a b, (y, a) ∈ s + T → (y, b) ∈ s + T → |a - b| < 2 * ε := by
    intro y a b ha hb
    obtain ⟨x, hx, hx'⟩ := (he _ _).mp ha
    obtain ⟨z, hz, hz'⟩ := (he _ _).mp hb
    exact h x z a b hx hz (by linarith [dist_triangle x y z, dist_comm x y])
  obtain ⟨L, c, hl⟩ := affine_of_fibers (hc.add hc') (hk.add hk') hε hh
  exact ⟨L, c, fun x a hx y hy => hl y a ((he y a).mpr ⟨x, hx, hy⟩)⟩

open Filter Topology

/-- Exact identification also has an affine witness. The range
of affine reports restricted to the feasible set is finite dimensional
and therefore closed even for pointwise convergence. -/
theorem affine_exact (hc : Convex ℝ s) (hk : IsCompact s)
    (h : ∀ x a b, (x, a) ∈ s → (x, b) ∈ s → a = b) :
    ∃ L : E →L[ℝ] ℝ, ∃ c : ℝ, ∀ x a, (x, a) ∈ s → L x + c = a := by
  let A : ((E →L[ℝ] ℝ) × ℝ) →ₗ[ℝ] (s → ℝ) :=
    { toFun := fun p z => p.1 z.val.1 + p.2
      map_add' := by
        intro p q
        ext z
        simp [add_add_add_comm]
      map_smul' := by
        intro a p
        ext z
        simp [mul_add] }
  let g : s → ℝ := fun z => z.val.2
  have hh (δ : ℝ) : ∃ p, 0 < δ → ∀ z, |A p z - g z| < δ := by
    by_cases hd : 0 < δ
    · obtain ⟨L, c, hl⟩ := affine_of_fibers hc hk hd fun x a b ha hb => by
        rw [h x a b ha hb, sub_self, abs_zero]
        linarith
      exact ⟨(L, c), fun _ z => hl _ _ z.property⟩
    exact ⟨0, fun hp => (hd hp).elim⟩
  choose p hp using hh
  have ht : Tendsto (fun δ => A (p δ)) (𝓝[>] 0) (𝓝 g) := by
    refine tendsto_pi_nhds.mpr fun z => Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)]
      with t ht ht'
    rw [Real.dist_eq]
    exact (hp t ht z).trans ht'
  have he : g ∈ A.range := A.range.isClosed_of_finiteDimensional.mem_of_tendsto ht
    (.of_forall fun δ => LinearMap.mem_range_self A (p δ))
  obtain ⟨⟨L, c⟩, heq⟩ := LinearMap.mem_range.mp he
  exact ⟨L, c, fun x a ha => congrFun heq ⟨(x, a), ha⟩⟩

end Rati.Math.ScalarRecovery
