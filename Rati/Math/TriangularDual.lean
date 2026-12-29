/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Rati.Math.Triangular
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Sion
import Mathlib.Tactic.FunProp

/-! # An exact duality for estimating an affine functional

The feasible vectors consist of nonnegative measurements and a
real target. Penalizing the target gap of two feasible vectors
by triangular discrimination is dual to controlling the bias
and the second moment of a single bounded score. Sion's minimax
theorem makes the score work simultaneously on the entire set.
-/

@[expose] public section
noncomputable section
namespace Rati.Math.Triangular
open Set Real

variable {I : Type*} [Fintype I] {T : Set ((I → ℝ) × ℝ)} {r e : ℝ}

def distance (u v : I → ℝ) := ∑ i, term (u i) (v i)

def linear (s u : I → ℝ) := ∑ i, u i * s i

def quadratic (s u : I → ℝ) := ∑ i, u i * s i ^ 2

def objective (r : ℝ) (s : I → ℝ) (p : ((I → ℝ) × ℝ) × ((I → ℝ) × ℝ)) :=
  p.1.2 - p.2.2 + r * ∑ i, cost (s i) (p.1.1 i) (p.2.1 i)

theorem objective_expand (r : ℝ) (s : I → ℝ) (x y : (I → ℝ) × ℝ) :
    objective r s (x, y) =
      (x.2 - 2*r * linear s x.1 + r * quadratic s x.1) -
      (y.2 - 2*r * linear s y.1 - r * quadratic s y.1) := by
  have h (u v t : ℝ) : cost t u v = u * t ^ 2 - 2 * (u * t) + v * t ^ 2 + 2 * (v * t) := by
    unfold cost
    ring
  simp only [objective, h, linear, quadratic, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem objective_convex (hr : 0 ≤ r) {x y : (I → ℝ) × ℝ}
    (hx : ∀ i, 0 ≤ x.1 i) (hy : ∀ i, 0 ≤ y.1 i)
    {S : Set (I → ℝ)} (hs : Convex ℝ S) :
    ConvexOn ℝ S (fun s => objective r s (x, y)) := by
  refine ⟨hs, fun s _ t _ a b ha hb he => ?_⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    cost_convex (hx i) (hy i) ha hb he (s i) (t i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  simp only [objective, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h hr, congrArg (fun w => w * (x.2 - y.2)) he]

theorem objective_concave_between {U : Set ((I → ℝ) × ℝ)}
    (r : ℝ) (s : I → ℝ) (hc : Convex ℝ T) (hc' : Convex ℝ U) :
    ConcaveOn ℝ (T ×ˢ U) (objective r s) := by
  refine ⟨hc.prod hc', fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
  simp only [objective, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, cost_linear, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem objective_concave (r : ℝ) (s : I → ℝ) (hc : Convex ℝ T) :
    ConcaveOn ℝ (T ×ˢ T) (objective r s) :=
  objective_concave_between r s hc hc

theorem objective_min (hr : 0 ≤ r) {x y : (I → ℝ) × ℝ}
    (hx : ∀ i, 0 ≤ x.1 i) (hy : ∀ i, 0 ≤ y.1 i) (s : I → ℝ) :
    x.2 - y.2 - r * distance x.1 y.1 ≤ objective r s (x, y) := by
  unfold distance
  rw [sub_eq_add_neg, ← mul_neg, ← Finset.sum_neg_distrib]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => cost_lower (hx i) (hy i) _) hr)

theorem objective_score_between {U : Set ((I → ℝ) × ℝ)}
    (hk : IsCompact T) (hc : Convex ℝ T) (hne : T.Nonempty)
    (hp : ∀ x ∈ T, ∀ i, 0 ≤ x.1 i)
    (hk' : IsCompact U) (hc' : Convex ℝ U) (hne' : U.Nonempty)
    (hp' : ∀ x ∈ U, ∀ i, 0 ≤ x.1 i) (hr : 0 ≤ r)
    (h : ∀ x ∈ T, ∀ y ∈ U, x.2 - y.2 ≤ e + r * distance x.1 y.1) :
    ∃ s : I → ℝ, (∀ i, s i ∈ Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ T, ∀ y ∈ U, objective r s (x, y) ≤ e := by
  let S := univ.pi fun _ : I => Icc (-1 : ℝ) 1
  have hs : Convex ℝ S := convex_pi fun _ _ => convex_Icc _ _
  have hm : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hn : S.Nonempty := ⟨0, fun _ _ => ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩⟩
  have ht : Continuous (fun p : (I → ℝ) × (((I → ℝ) × ℝ) × ((I → ℝ) × ℝ)) =>
      objective r p.1 p.2) := by unfold objective cost; fun_prop
  obtain ⟨s, hsm, ⟨x, y⟩, ⟨hx, hy⟩, hd⟩ := Sion.exists_isSaddlePointOn
    (Y := T ×ˢ U) (f := objective r) hn hs hm (fun z _ =>
      ContinuousOn.lowerSemicontinuousOn
        (ht.comp (continuous_id.prodMk (continuous_const (y := z)))).continuousOn)
    (fun z hz => (objective_convex hr (hp _ hz.1) (hp' _ hz.2) hs).quasiconvexOn)
    (hc.prod hc') (hne.prod hne') (hk.prod hk')
    (fun t _ => (ht.comp ((continuous_const (y := t)).prodMk
      continuous_id)).continuousOn.upperSemicontinuousOn)
    (fun t _ => (objective_concave_between r t hc hc').quasiconcaveOn)
  let t := fun i => vote (x.1 i) (y.1 i)
  have ht' : t ∈ S := fun i _ => vote_mem (hp x hx i) (hp' y hy i)
  refine ⟨s, fun i => hsm i (mem_univ _), fun u hu v hv =>
    (hd t ht' (u, v) ⟨hu, hv⟩).trans ?_⟩
  have he (i) : cost (t i) (x.1 i) (y.1 i) = -term (x.1 i) (y.1 i) :=
    cost_vote (hp _ hx i) (hp' _ hy i)
  simp only [objective, he, Finset.sum_neg_distrib, mul_neg]
  unfold distance at h
  linarith only [h x hx y hy]

theorem objective_score (hk : IsCompact T) (hc : Convex ℝ T) (hne : T.Nonempty)
    (hp : ∀ x ∈ T, ∀ i, 0 ≤ x.1 i) (hr : 0 ≤ r)
    (h : ∀ x ∈ T, ∀ y ∈ T, x.2 - y.2 ≤ e + r * distance x.1 y.1) :
    ∃ s : I → ℝ, (∀ i, s i ∈ Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ T, ∀ y ∈ T, objective r s (x, y) ≤ e :=
  objective_score_between hk hc hne hp hk hc hne hp hr h

/-- The coefficient bound is automatic even if some coordinates
vanish identically. No strict positivity assumption is needed. -/
theorem dual (hk : IsCompact T) (hc : Convex ℝ T) (hne : T.Nonempty)
    (hp : ∀ x ∈ T, ∀ i, 0 ≤ x.1 i) (hr : 0 ≤ r) :
    (∀ x ∈ T, ∀ y ∈ T, x.2 - y.2 ≤ e + r * distance x.1 y.1) ↔
    ∃ s : I → ℝ, ∃ c : ℝ, (∀ i, s i ∈ Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ T, |x.2 - (c + 2*r * linear s x.1)| + r * quadratic s x.1 ≤ e / 2 := by
  constructor
  · intro h
    obtain ⟨s, hs, ht⟩ := objective_score hk hc hne hp hr h
    let U (x : (I → ℝ) × ℝ) := x.2 - 2*r * linear s x.1 + r * quadratic s x.1
    have hu : Continuous U := by unfold U linear quadratic; fun_prop
    obtain ⟨y, hy, hm⟩ := hk.exists_isMaxOn hne hu.continuousOn
    refine ⟨s, U y - e / 2, hs, fun x hx => ?_⟩
    have hl := ht y hy x hx
    rw [objective_expand] at hl
    rw [← le_sub_iff_add_le, abs_le]
    have hm' : U x ≤ U y := hm hx
    unfold U at *
    constructor <;> linarith only [hm', hl]
  rintro ⟨s, c, _, hs⟩ x hx y hy
  have h := objective_min hr (hp _ hx) (hp _ hy) s
  rw [objective_expand] at h
  have hu := le_abs_self (x.2 - (c + 2*r * linear s x.1))
  have hl := neg_le_abs (y.2 - (c + 2*r * linear s y.1))
  linarith only [hu, hl, h, hs x hx, hs y hy]

/-- Separate two different feasible sets with an additive
score. Both the unobserved stake and the quadratic term have
to fit inside the margin on each side of the threshold. -/
theorem threshold_score {U : Set ((I → ℝ) × ℝ)}
    (hk : IsCompact T) (hc : Convex ℝ T) (hne : T.Nonempty)
    (hp : ∀ x ∈ T, ∀ i, 0 ≤ x.1 i)
    (hk' : IsCompact U) (hc' : Convex ℝ U) (hne' : U.Nonempty)
    (hp' : ∀ x ∈ U, ∀ i, 0 ≤ x.1 i) (hr : 0 ≤ r)
    (h : ∀ x ∈ T, ∀ y ∈ U, x.2 - y.2 ≤ r * distance x.1 y.1) :
    ∃ s : I → ℝ, ∃ c : ℝ, (∀ i, s i ∈ Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ T, x.2 + r * quadratic s x.1 ≤ c + 2*r * linear s x.1) ∧
      (∀ y ∈ U, c + 2*r * linear s y.1 ≤ y.2 - r * quadratic s y.1) := by
  obtain ⟨s, hs, ht⟩ := objective_score_between hk hc hne hp hk' hc' hne' hp' hr
    (e := 0) (fun x hx y hy => by rw [zero_add]; exact h x hx y hy)
  let f (x : (I → ℝ) × ℝ) := x.2 - 2*r * linear s x.1 + r * quadratic s x.1
  have hf : Continuous f := by unfold f linear quadratic; fun_prop
  obtain ⟨z, hz, hm⟩ := hk.exists_isMaxOn hne hf.continuousOn
  refine ⟨s, f z, hs, fun x hx => ?_, fun y hy => ?_⟩
  · have hh : f x ≤ f z := hm hx
    unfold f at *
    linarith only [hh]
  have hh := ht z hz y hy
  rw [objective_expand] at hh
  unfold f
  linarith only [hh]

end Rati.Math.Triangular
