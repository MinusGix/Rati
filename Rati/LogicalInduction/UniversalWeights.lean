/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalVanishing
import Rati.LogicalInduction.UniversalLabels

/-!
# When do weighted scalar tests suffice?

Separate weights can be used on each claim. The weights must have
unbounded total to enforce repeated visits. Their product with the
public uncertainty must have bounded total to include all safe prices.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {f g w : ℕ → R} {a : R} {W : WorldStream World} {eval : World → Φ → R}
  {P T : Market Φ R}

theorem FiniteCost.scale (budget : FiniteCost f) (nn : 0 ≤ a) :
    FiniteCost (fun i => a * f i) := by
  obtain ⟨pos, B, cap⟩ := budget
  refine ⟨fun i => mul_nonneg nn (pos i), a * B, fun n => ?_⟩
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (cap n) nn

theorem FiniteCost.add (left : FiniteCost f) (right : FiniteCost g) :
    FiniteCost (fun i => f i + g i) := by
  obtain ⟨p, B, b⟩ := left
  obtain ⟨q, C, c⟩ := right
  exact ⟨fun i => add_nonneg (p i) (q i), B+C, fun n => by
    rw [sum_add_distrib]; exact add_le_add (b n) (c n)⟩

theorem finiteCost_add_iff (nf : ∀ i, 0 ≤ f i) (ng : ∀ i, 0 ≤ g i) :
    FiniteCost (fun i => f i + g i) ↔ FiniteCost f ∧ FiniteCost g := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.add h.2⟩
  · exact h.of_eventually_le nf ⟨0, fun i _ => le_add_of_nonneg_right (ng i)⟩
  exact h.of_eventually_le ng ⟨0, fun i _ => le_add_of_nonneg_left (nf i)⟩

theorem FiniteCost.visits (budget : FiniteCost (fun i => w i * g i)) (nn : ∀ i, 0 ≤ w i)
    (many : ¬ FiniteCost w) (pos : 0 < a) (m : ℕ) : ∃ i ≥ m, 0 < w i ∧ g i ≤ a := by
  by_contra! bad
  apply many
  apply (budget.scale (inv_pos.mpr pos).le).of_eventually_le nn
  refine ⟨m, fun i hi => ?_⟩
  rcases (nn i).eq_or_lt with zero | paid
  · simp [← zero]
  rw [inv_mul_eq_div, le_div_iff₀ pos]
  exact mul_le_mul_of_nonneg_left (bad i hi paid).le (nn i)

/-- The weights can be zero on any unobserved date. Error bounds
are required only for scalar observations with positive weight. -/
structure Feedback (W : WorldStream World) (eval : World → Φ → R) (T : Market Φ R)
    (weight err : Φ → ℕ → R) : Prop where
  nonneg : ∀ x i, 0 ≤ weight x i
  covers : ∀ x, ¬ FiniteCost (weight x)
  precise : ∀ x, FiniteCost (fun i => weight x i * err x i)
  valid : ∀ x i, 0 < weight x i → ∀ w ∈ W.atDay i, |T i x - eval w x| ≤ err x i

variable {weight err : Φ → ℕ → R}

/-- Uncertainty is small on some measured dates. The world sets are
nested, so a genuine resolution statement follows on *all* later dates. -/
theorem Feedback.labels (h : Feedback W eval T weight err) (u : ℕ → World)
    (live : ∀ n, u n ∈ W.atDay n) : Labels W eval (fun n => eval (u n)) := by
  intro x ε pos
  obtain ⟨m, _, paid, small⟩ := (h.precise x).visits (h.nonneg x) (h.covers x) (half_pos pos) 0
  refine ⟨m, fun i hi w hw => (abs_sub_le _ (T m x) _).trans ?_⟩
  rw [abs_sub_comm (eval (u i) x)]
  have lim := h.valid x m paid
  exact (add_le_add (lim _ (W.anti hi (live i))) (lim _ (W.anti hi hw))).trans (by linarith)

theorem Feedback.cost (h : Feedback W eval T weight err)
    (live : ∀ n, (W.atDay n).Nonempty) (ok : Feasible W eval P) (x : Φ) :
    FiniteCost (fun i => weight x i * |P i x - T i x|) := by
  obtain ⟨m, good⟩ := ok
  apply (h.precise x).of_eventually_le (fun i => mul_nonneg (h.nonneg x i) (abs_nonneg _))
  refine ⟨m, fun i hi => ?_⟩
  rcases (h.nonneg x i).eq_or_lt with eq | paid
  · simp [← eq]
  have lo := good i hi (Finsupp.single x 1) (T i x - err x i) (fun v hv => by
    rw [value_single, one_mul]
    linarith [(abs_le.mp (h.valid x i paid v hv)).2]) (live _)
  have up := good i hi (Finsupp.single x (-1)) (-(T i x + err x i)) (fun v hv => by
    rw [value_single, neg_one_mul]
    linarith [(abs_le.mp (h.valid x i paid v hv)).1]) (live _)
  simp only [value_single, one_mul, neg_one_mul] at lo up
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) paid.le

/-- A weighted score on each claim suffices. Neither the dates nor
the error budgets must be uniform over the language. -/
theorem Feedback.safe_iff [Archimedean R] (h : Feedback W eval T weight err)
    (live : ∀ n, (W.atDay n).Nonempty) :
    IsLogicalInductorStream W eval Set.univ P ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ Persists W eval ∧
        (∀ x, FiniteCost (fun i => weight x i * |P i x - T i x|)) ∧
        FiniteVariation W eval P := by
  constructor
  · intro safe
    exact ⟨(unrestricted_iff.mp safe).1, persists_of_safe safe,
      h.cost live (daily_of_safe safe).feasible, variation_of_li safe⟩
  rintro ⟨cap, keep, cost, var⟩
  choose u hu using live
  apply ((h.labels u hu).safe_iff (fun i => ⟨_, hu i⟩)).mpr
  refine ⟨cap, keep, ?_, var⟩
  intro x ε pos m
  have joint := (cost x).add (h.precise x)
  simp only [← mul_add] at joint
  obtain ⟨i, hi, paid, small⟩ := joint.visits (h.nonneg x) (h.covers x) pos m
  exact ⟨i, hi, (abs_sub_le _ (T i x) _).trans
    ((add_le_add le_rfl (h.valid x i paid _ (hu i))).trans small)⟩

end Rati.LogicalInduction.Universal
