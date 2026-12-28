/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Deficiency

/-!
# Comparing sequences of finite experiments

The observation alphabet and decision problem may both change with
sample size. For a fixed finite state space, pointwise convergence of a
single simulator's row errors suffices for vanishing deficiency.
-/

noncomputable section
namespace Rati.SLT

open Rati.Learning Filter
open scoped Topology

variable {Θ : Type*} [Fintype Θ] [Nonempty Θ] {I J : ℕ → Type*}
  [∀ n, Fintype (I n)] [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
  (K : ∀ n, Channel Θ (I n) ℝ) (L : ∀ n, Channel Θ (J n) ℝ)

theorem deficiency_of_simulation (G : ∀ n, Channel (I n) (J n) ℝ)
    (h : ∀ θ, Tendsto (fun n => tvDist ((G n).comp (K n) θ) (L n θ)) atTop (𝓝 0)) :
    Tendsto (fun n => (K n).deficiency (L n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le Channel.deficiency_nonneg, fun ε hε => ?_⟩
  have he : ∀ᶠ n in atTop, ∀ θ, tvDist ((G n).comp (K n) θ) (L n θ) < ε / 2 :=
    eventually_all.mpr fun θ => (h θ).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [he] with n hn
  refine lt_of_le_of_lt (Channel.simulates_iff_deficiency.mp ⟨G n, fun θ => ?_⟩)
    (half_lt_self hε)
  rw [tvDist_symm]
  exact (hn θ).le

variable [∀ n, Nonempty (I n)]

/-- The conclusion holds simultaneously for every sequence of priors,
finite action sets and unit-bounded payoffs. -/
theorem bayes_gap_of_deficiencies
    (h : Tendsto (fun n => (K n).deficiency (L n)) atTop (𝓝 0))
    (g : Tendsto (fun n => (L n).deficiency (K n)) atTop (𝓝 0))
    {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (π : ℕ → ProbDist Θ ℝ) {u : ∀ n, Θ → A n → ℝ} (hu : ∀ n, Channel.UnitPayoff (u n)) :
    Tendsto (fun n => (K n).bayesValue (π n) (u n) - (L n).bayesValue (π n) (u n))
      atTop (𝓝 0) := by
  have hh := h.neg
  rw [neg_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh g (fun n => ?_) (fun n => ?_)
  · have hi := (Channel.simulates_iff_deficiency.mpr (le_refl ((K n).deficiency (L n)))).bayes
      Channel.deficiency_nonneg (π n) (hu n)
    linarith only [hi]
  · exact sub_le_iff_le_add'.mpr
      ((Channel.simulates_iff_deficiency.mpr (le_refl ((L n).deficiency (K n)))).bayes
        Channel.deficiency_nonneg (π n) (hu n))

end Rati.SLT
