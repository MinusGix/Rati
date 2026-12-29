/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Rati.Math.TriangularDual
import Mathlib.Tactic.FunProp

/-! # One level of triangular discrimination controls every scale

Blend two feasible points toward each other. The gap of the answers
scales linearly and triangular discrimination scales quadratically.
This turns a local comparison into the penalized comparison required
for the estimation duality.
-/

public section
noncomputable section
namespace Rati.Math.Triangular
open Set Real

variable {I : Type*} [Fintype I] {T : Set ((I → ℝ) × ℝ)} {r e : ℝ}

theorem distance_self (u : I → ℝ) : distance u u = 0 := by simp [distance, term_self]

theorem distance_comm (u v : I → ℝ) : distance u v = distance v u :=
  Finset.sum_congr rfl fun _ _ => term_comm _ _

theorem distance_nonneg {u v : I → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ distance u v := Finset.sum_nonneg fun i _ => term_nonneg (hu i) (hv i)

theorem distance_mix (u v : I → ℝ) (s : ℝ) :
    distance ((1-s) • u + s • v) ((1-s) • v + s • u) =
      (1 - 2*s)^2 * distance u v := by
  simp only [distance, Pi.add_apply, Pi.smul_apply, smul_eq_mul, term_midpoint, Finset.mul_sum]

theorem distance_le_iff {u v : I → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    distance u v ≤ r ↔ ∀ s : I → ℝ, -(∑ i, cost (s i) (u i) (v i)) ≤ r := by
  constructor
  · intro h s
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum fun i _ => neg_le.mp (cost_lower (hu i) (hv i) (s i))).trans h
  intro h
  have he (i) := cost_vote (hu i) (hv i)
  simpa only [he, Finset.sum_neg_distrib, neg_neg, distance] using
    h (fun i => vote (u i) (v i))

theorem distance_closed {W : Type*} [TopologicalSpace W] {u v : W → I → ℝ}
    (hc : Continuous u) (hd : Continuous v)
    (hu : ∀ w i, 0 ≤ u w i) (hv : ∀ w i, 0 ≤ v w i) (r : ℝ) :
    IsClosed {w | distance (u w) (v w) ≤ r} := by
  have h : {w | distance (u w) (v w) ≤ r} =
      ⋂ s : I → ℝ, {w | -(∑ i, cost (s i) (u w i) (v w i)) ≤ r} := by
    ext w
    rw [mem_iInter]
    exact distance_le_iff (hu w) (hv w)
  rw [h]
  exact isClosed_iInter fun s => isClosed_le (by unfold cost; fun_prop) continuous_const

theorem extend_gap (hc : Convex ℝ T) (hp : ∀ x ∈ T, ∀ i, 0 ≤ x.1 i)
    (h : ∀ x ∈ T, ∀ y ∈ T, distance x.1 y.1 ≤ 1 → x.2 - y.2 ≤ e) :
    ∀ x ∈ T, ∀ y ∈ T, x.2 - y.2 ≤ e + e / 4 * distance x.1 y.1 := by
  intro x hx y hy
  let D := distance x.1 y.1
  have hd : 0 ≤ D := distance_nonneg (hp x hx) (hp y hy)
  let s := D / (2 * (4 + D))
  have hs : 0 ≤ s := by unfold s; positivity
  have hs' : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hm {x y} (hx : x ∈ T) (hy : y ∈ T) : (1-s) • x + s • y ∈ T :=
    hc hx hy (sub_nonneg.mpr hs') hs (sub_add_cancel _ _)
  have he : 1 - 2*s = 4 / (4 + D) := by
    unfold s
    field_simp
    ring
  have hl := h _ (hm hx hy) _ (hm hy hx) (by
    simp only [Prod.fst_add, Prod.smul_fst, distance_mix, he]
    change (4 / (4 + D)) ^ 2 * D ≤ 1
    field_simp
    linarith only [sq_nonneg (4 - D)])
  have hh : (1 - 2*s) * (x.2 - y.2) ≤ e := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hl
    linarith only [hl]
  rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem score_of_local (hk : IsCompact T) (hc : Convex ℝ T) (hne : T.Nonempty)
    (hp : ∀ x ∈ T, ∀ i, 0 ≤ x.1 i)
    (h : ∀ x ∈ T, ∀ y ∈ T, distance x.1 y.1 ≤ 1 → x.2 - y.2 ≤ e) :
    ∃ s : I → ℝ, ∃ c : ℝ, (∀ i, s i ∈ Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ T, |x.2 - (c + e/2 * linear s x.1)| + e/4 * quadratic s x.1 ≤ e/2 := by
  obtain ⟨x, hx⟩ := hne
  have he : 0 ≤ e := by simpa using h x hx x hx (by rw [distance_self]; norm_num)
  simpa only [show 2 * (e / 4) = e / 2 by ring] using
    (dual hk hc ⟨x, hx⟩ hp (by positivity : 0 ≤ e / 4)).mp (extend_gap hc hp h)

end Rati.Math.Triangular
