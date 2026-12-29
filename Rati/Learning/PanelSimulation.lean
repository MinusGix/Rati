/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MixtureBudget
import Rati.Learning.BalancedMargin

/-!
# Necessary budgets for simulating heterogeneous panels

Each instrument and its number of independent replicates may
differ across the two designs. A single simulator has to work
uniformly over mixtures of populations.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Set Real

variable {I J W : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {Y : I → Type*} [∀ i, Fintype (Y i)] {Z : J → Type*} [∀ j, Fintype (Z j)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {q : ∀ j, W → ProbDist (Z j) ℝ}
    {N : I → ℕ} {M : J → ℕ} {ε δ : ℝ}

def experiment (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) : Channel W (Data N Y) ℝ :=
  ⟨joint N p⟩

theorem joint_lower (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :
    separation N p x y / (1 + separation N p x y / 2) ≤
      (joint N p x).triangular (joint N p y) := by
  have hh := ProbDist.Evidence.pi (fun i => (ProbDist.test_evidence (p i x) (p i y)).iid (N i))
  have hn := separation_nonneg N p x y
  rw [separation_sum] at hn ⊢
  exact hh.lower hn

theorem comparison (h : (experiment N p).Simulates (experiment M q) ε) (x y : W) :
    separation M q x y / (1 + separation M q x y / 2) ≤ separation N p x y + 8 * ε :=
  (joint_lower M q x y).trans ((h.triangular x y).trans
    (add_le_add_left (joint_discrimination N p x y) _))

/-- Where the target has enough evidence, the input must match
a fraction of it that approaches one as simulation error vanishes. -/
theorem AffineLaws.necessary [TopologicalSpace W] {A : Mixtures W}
    (hp : AffineLaws A p) (hq : AffineLaws A q)
    (h : (experiment N p).Simulates (experiment M q) ε)
    (hd : δ ∈ Ioo (0 : ℝ) 1) (he : 4 * ε ≤ δ ^ 2) (x y : W)
    (hb : 2 * δ ≤ (1 - δ) * separation M q x y) :
    (1 - δ) ^ 2 * separation M q x y ≤ separation N p x y := by
  refine Channel.MixtureBudget.budget hd he hb fun s hs => ?_
  obtain ⟨t, ht, hts⟩ := Channel.MixtureBudget.scale hs
  have hx := comparison h (A.mix x y t) (A.mix y x t)
  rwa [hp.symmetric_mix _ _ _ ht, hq.symmetric_mix _ _ _ ht, hts] at hx

end Rati.Learning.Experiments.Panels
