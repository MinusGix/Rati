/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DecisionLimit
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Derandomizing pointwise consistency in metric targets

The conditional report law after each finite observation can have
infinite support. For a deterministic replacement, select the smallest
available scale at which a ball contains a strict majority of the
reports. Two such balls must meet. The replacement does not use the
true target, the parameter, or the observation law.
-/

noncomputable section
namespace Rati.Learning

open MeasureTheory Filter Set
open scoped Topology

variable {A : ℕ → Type*} [∀ n, Fintype (A n)] {Y : Type*}
  [MetricSpace Y] [MeasurableSpace Y]

def RandomConcentration (p : ∀ n, ProbDist (A n) ℝ) (M : ∀ n, A n → Measure Y) (y : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (p n).expect
    (fun a => (M n a).real {z | ε ≤ dist z y})) atTop (𝓝 0)

namespace RandomConcentration

open ConcentratesAt

def majority (μ : Measure Y) (k : ℕ) (y : Y) :=
  μ.real {z | margin k ≤ dist z y} < 1 / 2

variable {μ : Measure Y} [IsProbabilityMeasure μ] {y z : Y} {k j : ℕ}

theorem near (hy : majority μ k y) (hz : majority μ j z) :
    dist z y < margin j + margin k := by
  by_contra! he
  have ht : (univ : Set Y) ⊆ {u | margin k ≤ dist u y} ∪ {u | margin j ≤ dist u z} := by
    intro u _
    change margin k ≤ dist u y ∨ margin j ≤ dist u z
    by_contra! h
    linarith only [h.1, h.2, he, dist_triangle_left z y u]
  have hu := (measureReal_mono (μ := μ) ht).trans (measureReal_union_le _ _)
  rw [show μ.real univ = 1 by simp [measureReal_def]] at hu
  unfold majority at hy hz
  linarith only [hu, hy, hz]

open Classical in
def center (μ : Measure Y) [IsProbabilityMeasure μ] (n : ℕ) : Y :=
  let k := Nat.findGreatest (fun k => ∃ z, majority μ k z) n
  if h : ∃ z, majority μ k z then h.choose else (nonempty_of_isProbabilityMeasure μ).some

theorem center_near {n : ℕ} (hkn : k ≤ n) (hy : majority μ k y) :
    dist (center μ n) y < 2 * margin k := by
  classical
  let P (i : ℕ) := ∃ z, majority μ i z
  have hh : P k := ⟨y, hy⟩
  have hj := Nat.findGreatest_spec (P := P) hkn hh
  have he : margin (Nat.findGreatest P n) ≤ margin k :=
    one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (by exact_mod_cast Nat.le_findGreatest (P := P) hkn hh) 1)
  have ht : center μ n = hj.choose := dite_eq_left hj
  rw [ht, two_mul]
  exact (near hy hj.choose_spec).trans_le (add_le_add_left he _)

variable {p : ∀ n, ProbDist (A n) ℝ} {M : ∀ n, A n → Measure Y}

theorem deterministic [∀ n a, IsProbabilityMeasure (M n a)] (h : RandomConcentration p M y) :
    ConcentratesAt p (fun n a => center (M n a) n) y := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hr : 2 * margin k < ε := by unfold margin; linarith only [hk]
  have ht := (h (margin k) (by unfold margin; positivity)).const_mul 2
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => ProbDist.chance_nonneg _ _) ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [← ProbDist.expect_const_mul]
  refine (p n).expect_mono fun a => ?_
  split_ifs with he
  · have hu : ¬ majority (M n a) k y := fun hg =>
      (lt_of_lt_of_le (center_near hn hg) (hr.le.trans he)).false
    unfold majority at hu
    linarith only [hu]
  exact mul_nonneg (by norm_num) measureReal_nonneg

theorem dirac [OpensMeasurableSpace Y] {E : ∀ n, A n → Y}
    (h : ConcentratesAt p E y) : RandomConcentration p (fun n a => Measure.dirac (E n a)) y := by
  intro ε hε
  refine (h ε hε).congr fun n => ?_
  unfold ProbDist.chance
  congr 1
  ext a
  have hm : MeasurableSet {z | ε ≤ dist z y} :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  dsimp only
  rw [measureReal_def, Measure.dirac_apply' _ hm]
  by_cases he : ε ≤ dist (E n a) y <;> simp [indicator, he]

end RandomConcentration

end Rati.Learning
