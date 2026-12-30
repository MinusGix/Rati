/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DisclosureFloor
import Rati.Condensation.DirectPrice
import Rati.Condensation.DesignEnvelope
import Rati.Condensation.ReferenceEntropy

/-!
# Exactly when a more informative forecast helps

For the target itself the singleton charges are already the
coordinatewise minima. A further forecast helps precisely
when residual dependence makes the union strictly dearer
than either singleton.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function

variable {E G F X Y D B : Type} [Fintype E] [Fintype G] [Fintype F]
    {μ : Law E} {ρ : Law G} {ν : Law F} {p : G → E} {u : F → G}
    {q : F → B} {d : G → D} {x : Bool → E → X} {r : Option Bool → ℝ}

variable [Fintype D] {K : Channel E D ℝ} {t : ℝ}

open Rati.Math

/-- Some coordinate at the optimum remains expensive under
any given feasible change. This holds at every tolerance. -/
theorem active_competitor [Nonempty D] {s : Option Bool → ℝ} (a : 0 ≤ t)
    (b : r ∈ Budgets μ x K t) (l : r ≤ fun _ => minimumPrice μ x K t)
    (c : s ∈ Budgets μ x K t) :
    ∃ i, r i = minimumPrice μ x K t ∧ minimumPrice μ x K t ≤ s i := by
  obtain ⟨w,k⟩ := weights μ x K a
  obtain ⟨A,_,τ,e,u⟩ := Histogram.realize w
  have : Nonempty A := τ.nonempty
  have eq : τ.p.expect (r ∘ e) = τ.p.expect (fun _ => minimumPrice μ x K t) := by
    rw [Histogram.expect_mass _ _ u,ProbDist.expect_const]
    exact ((w.expect_mono l).trans_eq (w.expect_const _)).antisymm (k.2 ⟨_,b,rfl⟩)
  have z := τ.expect_tight (fun i => l (e i)) eq
  obtain ⟨i,m⟩ := finMax_exists (s ∘ e)
  refine ⟨e i,z i,?_⟩
  have a' := k.2 ⟨_,c,rfl⟩
  rw [← Histogram.expect_mass _ _ u] at a'
  exact a'.trans ((τ.p.expect_le_finMax _).trans_eq m)

section
omit [Fintype D]

theorem disclosure_some (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) (i : Bool) :
    costs x h d (some i) = disclosure x h d (some i) := by
  have c := account_costs h x d (some i)
  cases i <;> simp only [account,sharedCosts,disclosure] at c ⊢ <;> linarith only [c]

theorem disclosure_none (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) :
    costs x h d none = disclosure x h d none + residualInfo ρ (fun i => x i ∘ p) d := by
  have c := account_costs h x d none
  rw [account,sharedCosts,joint_gap] at c
  rw [disclosure]
  unfold hiddenEntropy at c
  linarith! only [c]

theorem disclosure_order (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) (i : Bool) :
    disclosure x h d none ≤ disclosure x h d (some i) := by
  rw [disclosure,disclosure]
  refine sub_le_sub ?_ le_rfl
  apply ρ.given_le
  cases i
  · exact fun _ _ e => congrArg Prod.fst e
  exact fun _ _ e => congrArg Prod.snd e

def individual (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) :=
  max (disclosure x h d (some false)) (disclosure x h d (some true))

end

theorem individual_le (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) :
    individual x h d ≤ minimumPrice μ x (h.observe d) 0 := by
  have : Nonempty D := ρ.nonempty.map d
  have l := disclosure_le h d
    (budgets_uniform.mpr (least_price μ x (h.observe d) le_rfl).1)
  exact max_le (l _) (l _)

theorem direct_disclosure (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) :
    directPrice μ x (h.observe d) = max (individual x h d)
      (disclosure x h d none + residualInfo ρ (fun i => x i ∘ p) d) := by
  rw [direct_observe,max_costs,disclosure_some,disclosure_some,disclosure_none]
  rfl

theorem direct_optimal_iff (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) :
    minimumPrice μ x (h.observe d) 0 = directPrice μ x (h.observe d) ↔
      disclosure x h d none + residualInfo ρ (fun i => x i ∘ p) d ≤ individual x h d := by
  have : Nonempty D := ρ.nonempty.map d
  have c : costs x h d ∈ Budgets μ x (h.observe d) 0 :=
    budgets_zero.mpr (allocated_read h le_rfl (fun _ _ e => e))
  have b := (costs_le (v := price x h d) h d).mpr le_rfl
  rw [← direct_observe] at b
  have a := individual_le x h d
  constructor
  · intro e
    obtain ⟨s,u,m⟩ := (disclosure_axis x h d none).1
    rw [← e] at b
    obtain ⟨i,eq,l⟩ := active_competitor le_rfl c b u
    have z : minimumPrice μ x (h.observe d) 0 ≤ individual x h d := by
      rcases i with _|(_|_)
      · exact (l.trans_eq m).trans ((disclosure_order x h d false).trans (le_max_left _ _))
      · rw [← eq,disclosure_some]
        exact le_max_left _ _
      rw [← eq,disclosure_some]
      exact le_max_right _ _
    rw [e,direct_disclosure] at z
    exact (le_max_right _ _).trans z
  intro e
  have z := (least_price μ x (h.observe d) le_rfl).2
    (budgets_uniform.mp (budgets_mono c b))
  rw [direct_disclosure,max_eq_left e] at z ⊢
  exact z.antisymm a

end Rati.Condensation.TwoReader.Experiment
