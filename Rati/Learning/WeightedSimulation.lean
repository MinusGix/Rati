/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ConvexTests

/-!
# Simulation under a convex family of state weights
-/

noncomputable section
namespace Rati.Learning.Channel

open Set

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  (K : Channel X Y ℝ) (L : Channel X Z ℝ) (G : Channel Y Z ℝ)

/-- Average total variation for one fixed simulator. Weights may
be unnormalized, for instance when restricted to a branch. -/
def meanError (w : X → ℝ) := ∑ x, w x * tvDist (L x) (G.comp K x)

/-- One simulator, chosen before the weight vector is known. -/
def SimulatesOn (W : Set (X → ℝ)) (ε : ℝ) :=
  ∃ M : Channel Y Z ℝ, ∀ w ∈ W, K.meanError L M w ≤ ε

/-- All payoff tables affordable under some permitted weights. -/
def tests (W : Set (X → ℝ)) : Set (X → A → ℝ) :=
  {u | ∃ w ∈ W, ∀ x a, u x a ∈ Icc 0 (w x)}

omit [Fintype X] in
theorem convex_tests_set {W : Set (X → ℝ)} (c : Convex ℝ W) :
    Convex ℝ (tests (A := A) W) := by
  rintro u ⟨w,g,h⟩ v ⟨t,l,r⟩ a b x y e
  refine ⟨_,c g l x y e,fun i j => ?_⟩
  exact ⟨add_nonneg (mul_nonneg x (h i j).1) (mul_nonneg y (r i j).1),
    add_le_add (mul_le_mul_of_nonneg_left (h i j).2 x) (mul_le_mul_of_nonneg_left (r i j).2 y)⟩

variable {w : X → ℝ} {W : Set (X → ℝ)} {ε : ℝ}

theorem score_le_mean {u : X → Z → ℝ} (h : ∀ x z, u x z ∈ Icc 0 (w x)) :
    L.score u ≤ (G.comp K).score u + K.meanError L G w := by
  rw [← sub_le_iff_le_add',score,score,meanError,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have e := abs_expect_sub_le_tvDist_of_bounds (L x) (G.comp K x) (u x)
    (fun z => (h x z).1) (fun z => (h x z).2)
  rw [sub_zero] at e
  exact (le_abs_self _).trans e

/-- The positive residuals in each row give one test that
witnesses the full average error of this simulator. -/
theorem mean_witness (p : ∀ x, 0 ≤ w x) :
    ∃ u : X → Z → ℝ, (∀ x z, u x z ∈ Icc 0 (w x)) ∧
      K.meanError L G w = L.score u - (G.comp K).score u := by
  let M := G.comp K
  let u (x : X) (z : Z) := if M x z ≤ L x z then w x else 0
  refine ⟨u,fun x z => by unfold u; split <;> simp [p x],?_⟩
  rw [meanError,score,score,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tvDist_eq_sum_pos,Finset.sum_filter,Finset.mul_sum,ProbDist.expect,ProbDist.expect,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [u,M]
  split <;> ring

variable {K L}

theorem SimulatesOn.transfer (h : K.SimulatesOn L W ε) {u : X → A → ℝ}
    (b : u ∈ tests W) (d : Z → A) : ∃ a, L.payoff u d ≤ K.payoff u a + ε := by
  obtain ⟨G,k⟩ := h
  obtain ⟨w,r,g⟩ := b
  let v x z := u x (d z)
  obtain ⟨a,t⟩ := deterministic G K v
  refine ⟨d ∘ a,?_⟩
  exact (score_le_mean K L G (u := v) (w := w) (fun x z => g x (d z))).trans
    (add_le_add t (k w r))

/-- Finite randomization criterion for any convex set of nonnegative
weights. One simulator works simultaneously for the entire set. -/
theorem simulatesOn_iff [Nonempty Z] (c : Convex ℝ W) (p : ∀ w ∈ W, ∀ x, 0 ≤ w x) :
    K.SimulatesOn L W ε ↔ ∀ u ∈ tests W, ∃ d, L.score u ≤ K.payoff u d + ε := by
  refine ⟨fun h u b => h.transfer b _root_.id,fun h => ?_⟩
  obtain ⟨M,b⟩ := (convex_tests K L (convex_tests_set c) ε).mp h
  refine ⟨M,fun w a => ?_⟩
  obtain ⟨u,t,r⟩ := mean_witness K L M (p w a)
  exact r.trans_le (sub_le_iff_le_add'.mpr (b u ⟨w,a,t⟩))

end Rati.Learning.Channel
