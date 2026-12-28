/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ScalarRows

/-!
# Which rows are free on a positive fraction?

There is no search over codes or word lengths in the test. The
field controls unlimited isolation. The ring and the signs at
nonnegative real images supply the actual sampling rules.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Marginal.Arithmetic
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {κ : Law D} {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ}

/-- The arithmetic conditions concern only the common letter and
the individual nonzero entries of the requested channel. -/
theorem finite_fraction_arithmetic_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧
      ((¬∃ e d, K e d ∈ Ioo (0 : ℝ) 1) ∨ Mixed σ) ∧
      ∀ e d, 0 < K e d → K e d ∈ sourceField σ ∧ Positive σ (K e d) := by
  refine ⟨fun a => ⟨a.orders.direct,(a.orders.constraints u read common).imp_right And.left,
    fun e d l => ?_⟩,?_⟩
  · have v := a.orders.recurring u read common e d
    exact ⟨v.field,positive_of_event (v 0).choose_spec l v.algebraic⟩
  rintro ⟨p,w|h,a⟩
  · exact ⟨1,zero_lt_one,fun _ _ _ _ => (full_of_no_split p w).one_full _ _⟩
  refine (finite_fraction_field_iff u read common).mpr
    ⟨finite_one_of_positive u read common h p (fun e d l => (a e d l).2),.inr h,?_⟩
  intro e d
  rcases (K e).nonneg d |>.eq_or_lt with b|l
  · rw [← b]
    exact zero_mem _
  exact (a e d l).1

/-- There is no compatibility condition between distinct entries,
even if each was witnessed at a different sequence of lengths. -/
theorem finite_fraction_entries_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧
      ∀ e d, Recurring σ (K e d) := by
  refine ⟨fun a => ⟨a.orders.direct,a.orders.recurring u read common⟩,?_⟩
  rintro ⟨p,a⟩
  refine (finite_fraction_arithmetic_iff u read common).mpr ⟨p,?_,fun e d l =>
    ⟨(a e d).field,positive_of_event (a e d 0).choose_spec l (a e d).algebraic⟩⟩
  refine or_iff_not_imp_left.mpr fun w => ?_
  obtain ⟨e,d,l,b⟩ := not_not.mp w
  exact (a e d).mixed l.ne' b.ne

theorem finite_tag_arithmetic_iff [Nontrivial D] :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id κ)) ↔
      Mixed σ ∧ ∀ d, κ.p d ∈ sourceField σ ∧ Positive σ (κ.p d) := by
  rw [finite_tag_field_iff]
  refine and_congr_right fun h => ⟨?_,fun v => ?_⟩
  · rintro ⟨⟨n,f,b⟩,v⟩ d
    exact ⟨v d,positive_of_mass (b d) (κ.pos d)
      ((compares_of_field (q := κ.p.prob) v).algebraic d)⟩
  obtain ⟨n,f,b⟩ := Sampling.realize (κ := κ) (r := 0) h
    (fun d => signed_zero (v d).2.mem) (fun d => (v d).2)
  exact ⟨⟨n,f,b.push⟩,fun d => (v d).1⟩

theorem finite_short_arithmetic_iff [Nontrivial D] :
    ShortSeeds σ κ ↔ Mixed σ ∧ ∀ d, κ.p d ∈ sourceField σ ∧ Positive σ (κ.p d) :=
  finite_short_iff.trans (finite_fraction_iff.symm.trans finite_tag_arithmetic_iff)

end Rati.Condensation.TwoReader.Experiment
