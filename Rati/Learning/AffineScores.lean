/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryCommon
import Rati.Learning.ScalarObservation
import Rati.Math.ScalarRecovery

/-!
# A single randomized score for affine functions of many tests

On a compact mixture space, identification of an affine target by
continuous affine tests implies uniform approximation by finite
affine combinations. One question can therefore elicit the target
whenever the tests admit scores small compared to the square root
of the total strength.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments Real

variable {Θ : Type*} {Y U : ℕ → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)]
    {N : ℕ → ℕ} {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {p : Sequence Θ U} {f g : Θ → ℝ}

variable [TopologicalSpace Θ] [CompactSpace Θ] {M : Mixtures Θ}
    {I : Type*} {u : I → Θ → ℝ}

omit [CompactSpace Θ] in
theorem convex_affine_graph (ha : M.Affine f) (hu : ∀ j, M.Affine (u j)) :
    Convex ℝ (range fun x => (fun j => u j x, f x)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b h₁ h₂ h₃
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨h₂, by linarith⟩
  have e : 1 - b = a := by linarith
  refine ⟨M.mix x y b, Prod.ext (funext fun j => ?_) ?_⟩
  · have ht := hu j x y b hb
    rw [e] at ht
    exact ht
  have ht := ha x y b hb
  rw [e] at ht
  exact ht

/-- Extract finitely many tests, then separate the feasible graph
from a vertical translate to obtain a *linear* decoder with offset. -/
theorem affine_approx (hf : Continuous f) (ha : M.Affine f)
    (hc : ∀ j, Continuous (u j)) (hu : ∀ j, M.Affine (u j))
    (hd : ∀ x y, (∀ j, u j x = u j y) → f x = f y) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset I, ∃ a : s → ℝ, ∃ c : ℝ,
      ∀ x, |(∑ j : s, u j.val x * a j) + c - f x| < ε := by
  classical
  obtain ⟨s, r, hr, hs⟩ := finite_tests hc hf hd (mul_pos zero_lt_two hε)
  let v (x : Θ) (j : s) := u j.val x
  let H := range fun x => (v x, f x)
  have hk : IsCompact H := isCompact_range
    ((continuous_pi fun j : s => hc j.val).prodMk hf)
  have hv : Convex ℝ H := convex_affine_graph ha (fun j : s => hu j.val)
  obtain ⟨L, c, hl⟩ := Math.ScalarRecovery.affine_of_fibers hv hk hε (by
    rintro _ _ _ ⟨x, he⟩ ⟨y, he'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨heq, rfl⟩ := Prod.mk.inj he'
    rw [← Real.dist_eq]
    apply hs
    change dist (v x) (v y) < 2 * r
    rw [heq, dist_self]
    positivity)
  refine ⟨s, fun j => L (Pi.single j 1), c, fun x => ?_⟩
  have e := hl _ _ ⟨x, rfl⟩
  rw [pi_eq_sum_univ' (v x)] at e
  simp only [map_sum, map_smul, smul_eq_mul] at e
  exact e

theorem SmallScores.of_tests (hf : Continuous f) (ha : M.Affine f)
    (hc : ∀ j, Continuous (u j)) (hu : ∀ j, M.Affine (u j))
    (hd : ∀ x y, (∀ j, u j x = u j y) → f x = f y)
    (he : ∀ j, SmallScores K p (u j))
    (hs : Tendsto (fun i => total (K i)) atTop atTop) : SmallScores K p f := by
  apply SmallScores.approx
  intro ε hε
  obtain ⟨s, a, c, h⟩ := affine_approx hf ha hc hu hd hε
  exact ⟨_, (SmallScores.sum (fun j : s => (he j.val).mul_const (a j)) hs).add
    (SmallScores.constant hs c), fun x => (h x).le⟩

end Rati.Learning.BinaryLink
