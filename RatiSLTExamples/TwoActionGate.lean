/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportBudget
import RatiSLTExamples.TwoActions

/-!
# A fixed gate identifies any countable list yet loses the second moment

Ask every person in every panel whether both actions were positive.
The answer alone suffices to identify a member of any known countable
list, including a dense one. On the full population model, precisely
the continuous functions of the mean survive this question.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

def direct (i : ℕ) (_ : Fin (twoActions.N i)) : Channel Bool Bool ℝ := Channel.ofDet id

abbrev responses := survey direct twoActions.d (Channel.ofDet gate)

theorem direct_strength (n : ℕ) : BinaryLink.total (direct n) = twoActions.N n := by
  have h (i : Fin (twoActions.N n)) : BinaryLink.strength (direct n i) = 1 := by
    norm_num [strength_formula, direct, Channel.ofDet, ProbDist.dirac_apply]
  simp [BinaryLink.total, h]

theorem direct_enough (k : ℕ) : LinkEnough twoActions direct k := by
  unfold LinkEnough
  simp_rw [direct_strength]
  exact twoActions_enough k

theorem only_gates (b : Row 2 → Bool) :
    (∀ e : ℕ → Population,
      ∃ R, Exact (fun i j => survey direct twoActions.d (Channel.ofDet b) i (e j)) e R) ↔
      IsGate b := by
  rw [deterministic_iff _ (N := twoActions.N) (d := twoActions.d) twoActions_vanish]
  exact and_iff_left fun k _ => direct_enough k

theorem gate_list {I : Type*} [Countable I] [Nonempty I] (e : I → Population) :
    ∃ R, Exact (fun i j => responses i (e j)) e R :=
  exact_list e gate_mixed twoActions_vanish fun k _ => direct_enough k

variable {D : Type*} [MetricSpace D] {F : Population → D}

theorem gate_full (hf : Continuous F) :
    (∃ R, Consistent responses F R) ↔ Depends F 1 := by
  rw [(tracks_mean gate_mixed.1).consistent_iff
    (N := twoActions.N) (d := twoActions.d) twoActions_vanish (by decide) (by decide) hf]
  exact ⟨fun h => h.elim (fun he μ ν _ => he μ ν) And.left, fun h => .inr ⟨h, direct_enough _⟩⟩

theorem gate_uniform (hf : Continuous F) : Estimable responses F ↔ Depends F 1 := by
  rw [(tracks_mean gate_mixed.1).estimable_iff
    (N := twoActions.N) (d := twoActions.d) twoActions_vanish (by decide) (by decide) hf]
  exact ⟨fun h => h.elim (fun he μ ν _ => he μ ν) And.left, fun h => .inr ⟨h, direct_enough _⟩⟩

theorem gate_gap :
    Estimable twoActions.experiments (moment 2) ∧ Estimable responses (moment 1) ∧
    ¬ ∃ R, Consistent responses (moment 2) R := by
  exact ⟨estimable_moment twoActions_vanish (by decide) twoActions_length (twoActions_enough 2),
    (gate_uniform (continuous_moment 1)).mpr fun _ _ h => h, loses_second gate_mixed.1
      twoActions_vanish⟩

theorem gate_dense :
    ∃ e : ℕ → Population, DenseRange e ∧
      (∃ R, Exact (fun i j => responses i (e j)) e R) ∧
      ¬ Estimable (fun i j => responses i (e j)) (moment 2 ∘ e) := by
  have : Nonempty Population := ⟨neutral⟩
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq Population
  refine ⟨e, he, gate_list e, ?_⟩
  rintro ⟨R, h⟩
  have hu : Uniform responses (moment 2) R :=
    h.of_dense he (scalar direct twoActions.d (Channel.ofDet gate)).continuous (continuous_moment 2)
  exact gate_gap.2.2 ⟨R, hu.consistent⟩

/-- The first moment needs one deterministic question, their sum needs
one changing randomized question, and variance needs two questions. -/
theorem three_decisions :
    Estimable responses (moment 1) ∧
    Estimable (changing direct twoActions.d (switch ∘ twoActions.d)) combined ∧
    (∀ b : ℕ → Row 2 → Bool, ¬ ∃ R, Consistent
      (changing direct twoActions.d (fun i => Channel.ofDet (b i))) combined R) ∧
    Menu direct twoActions.individual Bool dispersion ∧
    ¬ OneQuestion direct twoActions.individual dispersion := by
  refine ⟨gate_gap.2.1, switch_suffices (N := twoActions.N) twoActions_vanish (direct_enough _),
    fun b => ?_, (dispersion_two_iff twoActions_vanish).mpr
      ⟨twoActions_length, direct_enough _⟩, dispersion_not_one⟩
  exact combined_no_finite (N := twoActions.N) (d := twoActions.d)
    (L := direct) twoActions_vanish Channel.ofDet b

theorem grid_cost {M : ℕ → ℕ} (hm : ∀ i, 0 < M i) :
    (∃ Q : ℕ → Question, (∀ i, Grid (M i) (Q i)) ∧
      ∃ R, Consistent (changing direct twoActions.d Q) combined R) ↔
      Tendsto (fun i => min (1 : ℝ) ((M i : ℝ) / (i + 1))) atTop (𝓝 1) := by
  rw [grid_iff (N := twoActions.N) (L := direct) (d := twoActions.d) twoActions_vanish hm]
  refine (and_iff_left (direct_enough 2)).trans ?_
  simp only [Precise, twoActions, mul_one_div]

theorem grid_boundary :
    Estimable (changing direct twoActions.d
      (fun i => Rounding.ask (Nat.succ_pos i) (twoActions.d i))) combined := by
  refine rounded_suffices (N := twoActions.N) twoActions_vanish
    (fun i => Nat.succ_pos i) ?_ (direct_enough 2)
  unfold Precise
  refine tendsto_const_nhds.congr fun i => ?_
  change 1 = min (1 : ℝ) ((↑(i + 1) : ℝ) * (1 / (i+1 : ℝ)))
  rw [Nat.cast_add, Nat.cast_one, mul_one_div, div_self (by positivity), min_self]

theorem grid_shortfall {M : ℕ → ℕ} (hm : ∀ i, 0 < M i)
    (hshort : ∃ᶠ i in atTop, 2 * M i ≤ i + 1) :
    ¬ ∃ Q : ℕ → Question, (∀ i, Grid (M i) (Q i)) ∧
      ∃ R, Consistent (changing direct twoActions.d Q) combined R := by
  intro h
  have ht := (grid_cost hm).mp h
  obtain ⟨i, hi, he⟩ := (hshort.and_eventually
    (ht.eventually_const_lt (show (1 : ℝ) / 2 < 1 by norm_num))).exists
  have hu : 2 * (M i : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hi
  have hv := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp he).2
  linarith

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
