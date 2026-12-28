/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriceThresholds
import RatiSLTExamples.TangentPrices

/-! # What two learners can do together at critical decay

The possible share pairs form a triangle unless the displacements
are equal, in which case they form the full diagonal. A whole curve
of shares can be prescribed along one subsequence.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
open SingularLearningTheory ProbabilityTheory
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem critical_profiles (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (ha : 0 < a) :
    ∀ᵐ ω ∂P, criticalPlan.ProfilePath X ω a := by
  filter_upwards [(follows_fair hiid criticalPlan).ae_profile (power_bounded (by norm_num)) ha]
    with ω hh using hh (critical_order X ω)

theorem critical_triangle (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∀ b c x y : ℝ,
      MapClusterPt (x, y) atTop (fun n =>
        (fraction Occupation.count (fun i =>
          criticalPlan.directPath X i ω < criticalPlan.directOffer X ω a b i) n,
         fraction Occupation.count (fun i =>
          criticalPlan.latentPath X i ω < criticalPlan.latentOffer X ω a c i) n)) ↔
      x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧ (b ≤ c → x ≤ y) ∧ (c ≤ b → y ≤ x) := by
  filter_upwards [critical_profiles hiid ha] with ω hh b c x y using
    hh.joint_counts (criticalPlan.strict_offers X ω a) b c x y

theorem critical_curves (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∀ D L, criticalPlan.AtOffers X ω a D L → ∀ F G,
      ((∃ φ : ℕ → ℕ, StrictMono φ ∧ CurveLimit (countCurve D) φ F ∧
        CurveLimit (countCurve L) φ G) ↔ ShareCurve F ∧ F = G) ∧
      ((∃ φ : ℕ → ℕ, StrictMono φ ∧ UniformLimit (countCurve D) φ F ∧
        UniformLimit (countCurve L) φ G) ↔ ContinuousShare F ∧ F = G) := by
  filter_upwards [critical_profiles hiid ha] with ω hh D L hd F G using
    ⟨hh.curves hd F G, hh.uniform_curves hd F G⟩

end Rati.SLT.DiscountProbe.ProbePlan
