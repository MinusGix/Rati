/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ForecastRecovery

/-!
# The price of a fixed alphabet in quadratic forecast loss

Choose one posterior for each label. The best encoder is the nearest
forecast, and for a given encoder the best forecasts are its own
posteriors. This gives an attained minimum without randomization and
a pair of bounds on the optimum for all future tasks.
-/

noncomputable section
namespace Rati.Learning.Channel.Forecast
open Set Rati.Math DecisionTest Filter
open scoped Topology

variable {Θ Y M : Type} [Fintype Θ] [Fintype Y] [Fintype M] [Nonempty M]
  (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ)

theorem nearest_nonneg (C : M → ProbDist Θ ℝ) (p : Θ → ℝ) :
    0 ≤ nearest C p := le_finMin_iff.mpr fun _ => error_nonneg _ _

theorem distortion_nonneg (C : M → ProbDist Θ ℝ) : 0 ≤ distortion π K C :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ((K.marginal π).nonneg _) (nearest_nonneg _ _)

/-- The loss of any encoder dominates the cost of using its
posterior as the forecast attached to each of its output labels. -/
theorem readout (G : Channel Y M ℝ) :
    distortion π K ((G.comp K).reversal π).kernel ≤ ideal π K - ideal π (G.comp K) := by
  rw [lost]
  apply ProbDist.expect_mono
  intro y
  refine le_trans (ProbDist.expect_const (G y) _).symm.le ?_
  exact (G y).expect_mono fun m => finMin_le _ m

theorem encode [DecidableEq M] (C : M → ProbDist Θ ℝ) :
    ∃ d : Y → M, ideal π K - ideal π ((ofDet d).comp K) ≤ distortion π K C := by
  obtain ⟨d, e⟩ := DecisionTest.encode K π (offer C) (Function.Embedding.refl M)
  rw [← score_gap]
  exact ⟨d, sub_le_sub_left (e.trans (upper _ _ _)) _⟩

open scoped Classical in
def budget (M : Type) [Fintype M] [Nonempty M] :=
  finMin fun d : Y → M => ideal π K - ideal π ((ofDet d).comp K)

theorem best [inst : DecidableEq M] :
    ∃ d : Y → M, budget π K M = ideal π K - ideal π ((ofDet d).comp K) := by
  classical
  have e : inst = Classical.typeDecidableEq M := Subsingleton.elim _ _
  subst inst
  exact finMin_exists (fun d : Y → M => ideal π K - ideal π ((ofDet d).comp K))

theorem least (C : M → ProbDist Θ ℝ) : budget π K M ≤ distortion π K C := by
  classical
  obtain ⟨d, e⟩ := encode π K C
  exact (finMin_le _ d).trans e

theorem minimum (M : Type) [Fintype M] [Nonempty M] :
    IsLeast (Set.range (distortion π K (M := M))) (budget π K M) := by
  classical
  obtain ⟨d, e⟩ := best (M := M) π K
  refine ⟨⟨_, (readout π K (ofDet d)).trans_eq e.symm |>.antisymm (least π K _)⟩, ?_⟩
  rintro _ ⟨C, rfl⟩
  exact least π K C

theorem budget_nonneg (M : Type) [Fintype M] [Nonempty M] : 0 ≤ budget π K M := by
  obtain ⟨C, e⟩ := (minimum π K M).1
  exact (distortion_nonneg _ _ _).trans_eq e

variable [Nonempty Θ] [Nonempty Y]

theorem obstruction (G : Channel Y M ℝ) :
    budget π K M ≤ (G.comp K).deficiency K :=
  (least π K _).trans ((readout π K G).trans (lower _ _ _))

theorem sufficient [DecidableEq M] {c : ℝ} (b : 0 < c) (h : ∀ i, c ≤ π i) :
    ∃ d : Y → M, 2 * c^2 * (((ofDet d).comp K).deficiency K)^2 ≤ budget π K M := by
  obtain ⟨d, e⟩ := best (M := M) π K
  exact ⟨d, (comparison π K (ofDet d) b h).1.trans_eq e.symm⟩

end Rati.Learning.Channel.Forecast
