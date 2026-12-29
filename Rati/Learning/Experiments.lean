/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EmpiricalFrequency
import Rati.Learning.TwoPointLoss

/-! # Estimation in a sequence of finite experiments

The observation alphabet and conditional law may change at every
stage. No assumption links the observations across stages.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ D : Type*} {A : ℕ → Type*} [∀ i, Fintype (A i)]

abbrev Sequence (Θ : Type*) (A : ℕ → Type*) [∀ i, Fintype (A i)] :=
  (i : ℕ) → Θ → ProbDist (A i) ℝ

abbrev Rule (A : ℕ → Type*) (D : Type*) := (i : ℕ) → A i → D

variable [PseudoMetricSpace D] {P : Sequence Θ A} {F : Θ → D} {R : Rule A D}

def error (P : Sequence Θ A) (F : Θ → D) (R : Rule A D)
    (i : ℕ) (x : Θ) (ε : ℝ) :=
  (P i x).chance fun w => ε ≤ dist (R i w) (F x)

def Consistent (P : Sequence Θ A) (F : Θ → D) (R : Rule A D) : Prop :=
  ∀ x, ∀ ε > 0, Tendsto (fun i => error P F R i x ε) atTop (𝓝 0)

def Uniform (P : Sequence Θ A) (F : Θ → D) (R : Rule A D) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∀ᶠ i in atTop, ∀ x, error P F R i x ε ≤ δ

def Estimable (P : Sequence Θ A) (F : Θ → D) : Prop := ∃ R, Uniform P F R

theorem Uniform.consistent (h : Uniform P F R) : Consistent P F R := by
  intro x ε hε
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [h ε hε (δ / 2) (half_pos hδ)] with i hi
  have hp : 0 ≤ error P F R i x ε := ProbDist.chance_nonneg _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact (hi x).trans_lt (half_lt_self hδ)

/-- Choose a single sequence of procedures from fixed-precision guarantees.
The procedure can change the observed law, for instance by randomization. -/
theorem uniform_select_law {J Y : ℕ → Type*} [∀ i, Nonempty (J i)] [∀ i, Fintype (Y i)]
    (K : ∀ i, J i → Θ → ProbDist (Y i) ℝ) (rule : ∀ i, J i → Y i → D)
    (h : ∀ ε > 0, ∀ᶠ i in atTop, ∃ k, ∀ x, (K i k x).chance
      (fun w => ε ≤ dist (rule i k w) (F x)) ≤ ε) :
    ∃ k : ∀ i, J i, Uniform (fun i => K i (k i)) F (fun i => rule i (k i)) := by
  classical
  let r := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  let Good (i j : ℕ) := ∃ k, ∀ x,
    (K i k x).chance
      (fun w => r j ≤ dist (rule i k w) (F x)) ≤ r j
  have hev (j : ℕ) : ∀ᶠ i in atTop, Good i j := h _ (hr j)
  have sel (i : ℕ) : ∃ k, ∀ j ≤ i, Good i j → ∀ x,
      (K i k x).chance
        (fun w => r j ≤ dist (rule i k w) (F x)) ≤ r j := by
    by_cases h : ∃ j ≤ i, Good i j
    · obtain ⟨j, hj, hj'⟩ := h
      obtain ⟨k, hk⟩ := Nat.findGreatest_spec hj hj'
      refine ⟨k, fun a ha hgood x => ?_⟩
      have hl : r (Nat.findGreatest (Good i) i) ≤ r a := by
        unfold r
        exact one_div_le_one_div_of_le (by positivity)
          (add_le_add_left (Nat.cast_le.mpr (Nat.le_findGreatest ha hgood)) _)
      exact (ProbDist.chance_mono _ (fun _ hw => hl.trans hw)).trans ((hk x).trans hl)
    exact ⟨Classical.arbitrary (J i), fun j hj hj' => (h ⟨j, hj, hj'⟩).elim⟩
  choose k hk using sel
  refine ⟨k, fun ε hε δ hδ => ?_⟩
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j, hjε, hjδ⟩ := ((ht.eventually (gt_mem_nhds hε)).and
    (ht.eventually (gt_mem_nhds hδ))).exists
  filter_upwards [eventually_ge_atTop j, hev j] with i hi hi' x
  exact (ProbDist.chance_mono _ (fun _ hw => hjε.le.trans hw)).trans
    ((hk i j hi hi' x).trans hjδ.le)

/-- Combine fixed-precision guarantees into one estimator while
preserving the allowed type of report at each stage. -/
theorem uniform_select {J : ℕ → Type*} [∀ i, Nonempty (J i)]
    (rule : (i : ℕ) → J i → A i → D)
    (h : ∀ ε > 0, ∀ᶠ i in atTop, ∃ k, ∀ x, (P i x).chance
      (fun w => ε ≤ dist (rule i k w) (F x)) ≤ ε) :
    ∃ k : (i : ℕ) → J i, Uniform P F (fun i => rule i (k i)) := by
  exact uniform_select_law (fun i (_ : J i) => P i) rule h

theorem estimable_of_precision [Nonempty D]
    (h : ∀ ε > 0, ∀ᶠ i in atTop, ∃ f : A i → D, ∀ x, (P i x).chance
      (fun w => ε ≤ dist (f w) (F x)) ≤ ε) : Estimable P F :=
  uniform_select (P := P) (F := F) (J := fun i => A i → D) (fun _ f => f) h

theorem error_lower (R : Rule A D) (i : ℕ) {x y : Θ} {ε : ℝ}
    (h : 2 * ε ≤ dist (F x) (F y)) :
    1 - tvDist (P i x) (P i y) ≤ error P F R i x ε + error P F R i y ε := by
  classical
  rw [← one_mul (1 - _)]
  unfold error ProbDist.chance
  refine two_point_loss _ _ (fun w => by split <;> norm_num)
    (fun w => by split <;> norm_num) ?_
  intro w
  have ht := dist_triangle (F x) (R i w) (F y)
  rw [dist_comm (F x) (R i w)] at ht
  split_ifs <;> linarith

/-- A consistent estimator forces asymptotically perfect separation
of every fixed pair with different target values. -/
theorem Consistent.separates (h : Consistent P F R) {x y : Θ}
    (hd : 0 < dist (F x) (F y)) :
    Tendsto (fun i => 1 - tvDist (P i x) (P i y)) atTop (𝓝 0) := by
  have ht := (h x _ (half_pos hd)).add (h y _ (half_pos hd))
  rw [add_zero] at ht
  exact squeeze_zero (fun i => sub_nonneg.mpr (tvDist_le_one _ _))
    (fun i => error_lower R i (by linarith)) ht

end Rati.Learning.Experiments
