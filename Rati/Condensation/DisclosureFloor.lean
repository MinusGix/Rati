/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.Disclosure
import Rati.Condensation.UnconstrainedCosts

/-!
# Which part of the price is compulsory?

Each disclosure charge can be attained in isolation. The
smallest common increment above all three charges is the
ordinary two-reader rate of the augmented reports. No coordinate
can be decreased at that point.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function

variable {E G F X Y D B : Type} [Fintype E] [Fintype G] [Fintype F]
    {μ : Law E} {ρ : Law G} {ν : Law F} {p : G → E} {u : F → G}
    {q : F → B} {d : G → D} {x : Bool → E → X} {r : Option Bool → ℝ}

variable [Fintype D] {K : Channel E D ℝ} {t : ℝ}

theorem disclosure_le (h : ρ.Push μ p) (d : G → D)
    (a : r ∈ Budgets μ x (h.observe d) 0) :
    disclosure x h d ≤ r := by
  rw [budgets_zero,disclosure_iff] at a
  exact sub_nonneg.mp (unconstrained_nonneg a)

theorem disclosure_axis (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D)
    (i : Option Bool) :
    IsLeast ((fun b => b i) '' Budgets μ x (h.observe d) 0) (disclosure x h d i) := by
  obtain ⟨b,u,k⟩ := unconstrained_axis ρ (augmented x p d) i
  constructor
  · rw [disclosure_budgets]
    exact ⟨_,mem_image_of_mem _ u,by simp [k]⟩
  rintro _ ⟨q,a,rfl⟩
  exact disclosure_le h d a i

theorem disclosure_tied (h : ρ.Push μ p) (d : G → D)
    (a : r ∈ Budgets μ x (h.observe d) 0)
    (l : r ≤ disclosure x h d + fun _ => singleRate ρ (augmented x p d)) :
    r = disclosure x h d + fun _ => singleRate ρ (augmented x p d) := by
  rw [budgets_zero,disclosure_iff] at a
  exact sub_eq_iff_eq_add'.mp (unconstrained_tied a (sub_le_iff_le_add'.mpr l))

/-- There is a coordinatewise least vector precisely when the
augmented reports admit a perfect code for a single sample. -/
theorem least_budgets_iff (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) :
    (∃ r, IsLeast (Budgets μ x (h.observe d) 0) r) ↔ HasPerfect (augmented x p d) ρ := by
  rw [← disclosure_attained x h d]
  constructor
  · rintro ⟨r,u,l⟩
    exact budgets_mono u fun i => by
      obtain ⟨b,a,e⟩ := (disclosure_axis x h d i).1
      exact (l a i).trans_eq e
  exact fun u => ⟨_,u,fun _ a => disclosure_le h d a⟩

theorem disclosure_orthant (h : ρ.Push μ p) (d : G → D)
    (a : HasPerfect (augmented x p d) ρ) :
    Budgets μ x (h.observe d) 0 = Ici (disclosure x h d) :=
  Set.ext fun _ => ⟨disclosure_le h d,budgets_mono ((disclosure_attained x h d).mpr a)⟩

theorem disclosure_weighted (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D)
    (w : ProbDist (Option Bool) ℝ) :
    weightedPrice μ x (h.observe d) 0 w = w.expect (disclosure x h d) +
      weightedPrice ρ (augmented x p d) (blank G) 0 w := by
  have : Nonempty D := ρ.nonempty.map d
  obtain ⟨b,a,e⟩ := (least_weighted μ x (h.observe d) le_rfl w).1
  obtain ⟨s,c,f⟩ := (least_weighted ρ (augmented x p d) (blank G) le_rfl w).1
  rw [disclosure_budgets] at a
  obtain ⟨v,g,rfl⟩ := a
  rw [← e]
  simp only [Pi.add_def,ProbDist.expect_add]
  refine le_antisymm ?_ (add_le_add le_rfl (weighted_le le_rfl g w))
  have k : disclosure x h d + s ∈ Budgets μ x (h.observe d) 0 := by
    rw [disclosure_budgets]
    exact mem_image_of_mem _ c
  have l := e.trans_le (weighted_le le_rfl k w)
  simpa only [Pi.add_def,ProbDist.expect_add,f] using l

end Rati.Condensation.TwoReader.Experiment
