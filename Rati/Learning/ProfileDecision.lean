/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PayoffProfile

/-!
# Equivalence of acting and estimating for a given experiment

The encoder stays fixed in both directions. Postprocessing which
simulates admixture is needed only when recovering the numerical
profile from the decisions.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ B I D : Type*} [TopologicalSpace Θ] [Fintype B] [Nonempty B]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A} {M : Mixtures Θ}
    {u : I → Θ → B → ℝ} {F : Θ → D}

variable [Fintype I]

variable [CompactSpace Θ] [Nonempty Θ]

theorem gapProfile_loss (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a)) (i : I) (P : Sequence Θ A)
    (T : Rule A (I × B × B → ℝ)) :
    ∃ R, ∃ C > 0, ∀ n x r, 0 < r → actionLoss P (actionRegret (u i)) R n x ≤
      2 * r + C * error P (gapProfile u) T n x r := by
  classical
  let f (x : Θ) (b : B) := actionRegret (u i) x b
  have hf : Continuous f := continuous_pi (continuous_actionRegret (hu i))
  obtain ⟨C, hc⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have ub (x b) : actionRegret (u i) x b ≤ max C 1 :=
    (le_abs_self _).trans ((norm_le_pi_norm (f x) b).trans
      ((hc x (mem_univ _)).trans (le_max_left _ _)))
  obtain ⟨d, hd⟩ := gapProfile_decoder hu ha i
  refine ⟨fun n w => d (T n w), max C 1, lt_max_of_lt_right zero_lt_one, fun n x r hr => ?_⟩
  conv => rhs; lhs; rw [← (P n x).expect_const (2 * r)]
  rw [error, ProbDist.chance, ← ProbDist.expect_const_mul, ← ProbDist.expect_add]
  refine (P n x).expect_mono fun w => ?_
  dsimp only
  split
  · rw [mul_one]
    exact (ub x _).trans (le_add_of_nonneg_left (by positivity))
  rename_i hw
  rw [mul_zero, add_zero]
  exact hd x _ _ hr (lt_of_not_ge hw)

theorem acts_of_profile (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a))
    {T : Rule A (I × B × B → ℝ)} (ht : Consistent P (gapProfile u) T) (i : I) :
    ∃ R, Acts P (actionRegret (u i)) R := by
  obtain ⟨R, C, _, h⟩ := gapProfile_loss hu ha i P T
  refine ⟨R, fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have hq : 0 < ε / 4 := by positivity
  have hh := (ht x _ hq).const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_lt_const (half_pos hε)] with n hn
  have hp : 0 ≤ actionLoss P (actionRegret (u i)) R n x :=
    Finset.sum_nonneg fun w _ => mul_nonneg ((P n x).nonneg w) (actionRegret_nonneg _ _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact (h n x _ hq).trans_lt (by linarith only [hn])

theorem uniform_actions_of_profile (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a)) (ht : Estimable P (gapProfile u)) (i : I) :
    ∃ R, ActsUniformly P (actionRegret (u i)) R := by
  obtain ⟨T, ht⟩ := ht
  obtain ⟨R, C, hc, h⟩ := gapProfile_loss hu ha i P T
  refine ⟨R, fun ε hε => ?_⟩
  have hq : 0 < ε / 4 := by positivity
  filter_upwards [ht _ hq (ε / 2 / C) (by positivity)] with n hn x
  have hi := (le_div_iff₀ hc).mp (hn x)
  exact (h n x _ hq).trans (by linarith only [hi])

theorem SimulatesMix.pointwise_iff (h : SimulatesMix P P M)
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a)) :
    (∀ i, ∃ R, Acts P (actionRegret (u i)) R) ↔ ∃ T, Consistent P (gapProfile u) T :=
  ⟨fun hr => h.read hu ha hr (continuous_gapProfile hu) (fromGaps_profile u),
    fun ⟨_, ht⟩ => acts_of_profile hu ha ht⟩

theorem SimulatesMix.uniform_iff (h : SimulatesMix P P M)
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a)) :
    (∀ i, ∃ R, ActsUniformly P (actionRegret (u i)) R) ↔ Estimable P (gapProfile u) :=
  ⟨fun hr => h.estimate hu ha hr (continuous_gapProfile hu) (fromGaps_profile u),
    uniform_actions_of_profile hu ha⟩

end Rati.Learning.Experiments
