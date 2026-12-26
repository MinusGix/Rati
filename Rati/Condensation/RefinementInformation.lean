/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LocalDraws

/-!
# The cost of simulating each finer report independently
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E F : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype F]
  {X Y K : I → Type} [∀ i, Fintype (K i)]
  {μ : Law E} {ν : Law F} {p : F → E}
  {x : (i : I) → E → X i} {y : (i : I) → F → Y i}
  {κ : ∀ i, Law (K i)} {r : (i : I) → E → K i → Y i}

namespace LocalDraws
variable (d : LocalDraws μ x ν p y κ r)
include d

theorem weight_pos (v : F) :
    0 < (μ.prod (piLaw κ)).mass (drawAll r) (readings y v) := by
  rw [d.weight]
  exact mul_pos (μ.mass_pos _ _) (Finset.prod_pos fun i _ =>
    div_pos (ν.mass_pos _ _) (μ.mass_pos _ _))

theorem log_loss :
    ν.p.expect (fun v => -log ((μ.prod (piLaw κ)).mass (drawAll r) (readings y v))) =
      μ.H (readings x) + ∑ i, (ν.H (y i) - μ.H (x i)) := by
  have e (v : F) :
      -log ((μ.prod (piLaw κ)).mass (drawAll r) (readings y v)) =
        -log (μ.mass (readings x) (readings x (p v))) +
        ∑ i, (-log (ν.mass (y i) (y i v)) - -log (μ.mass (x i) (x i (p v)))) := by
    have pos i := div_pos (ν.mass_pos (y i) v) (μ.mass_pos (x i) (p v))
    rw [d.weight,log_mul (μ.mass_pos _ _).ne' (Finset.prod_pos fun i _ => pos i).ne',
      log_prod (fun i _ => (pos i).ne'),neg_add,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [log_div (ν.mass_pos _ _).ne' (μ.mass_pos _ _).ne']
    ring
  simp only [e,ProbDist.expect,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  refine congrArg₂ (· + ·) (d.push.expect (fun a =>
    -log (μ.mass (readings x) (readings x a)))) ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_sub,Finset.sum_sub_distrib]
  exact congrArg (_ - ·) (d.push.expect (fun a => -log (μ.mass (x i) (x i a))))

/-- The increase in total correlation is precisely the relative
entropy from the actual joint law to its independent simulation. -/
theorem log_ratio :
    ν.totalCorrelation y - μ.totalCorrelation x =
      ν.p.expect (fun v => log (ν.mass (readings y) (readings y v) /
        (μ.prod (piLaw κ)).mass (drawAll r) (readings y v))) := by
  have e (v : F) : log (ν.mass (readings y) (readings y v) /
        (μ.prod (piLaw κ)).mass (drawAll r) (readings y v)) =
      -log ((μ.prod (piLaw κ)).mass (drawAll r) (readings y v)) -
        -log (ν.mass (readings y) (readings y v)) := by
    rw [log_div (ν.mass_pos _ _).ne' (d.weight_pos v).ne']
    ring
  simp only [e,ProbDist.expect_sub,d.log_loss,totalCorrelation,Finset.sum_sub_distrib]
  simp only [H,ProbDist.expect]
  ring

private theorem compare :
    ν.H (readings y) ≤ μ.H (readings x) + ((∑ i, ν.H (y i)) - ∑ i, μ.H (x i)) ∧
      (ν.H (readings y) = μ.H (readings x) + ((∑ i, ν.H (y i)) - ∑ i, μ.H (x i)) ↔
        ν.SameLaw (readings y) (μ.prod (piLaw κ)) (drawAll r)) := by
  have supp : range (readings y) ⊆ range (drawAll r) := by
    rintro _ ⟨v,rfl⟩
    exact (mass_pos_iff _ _ _).mp (d.weight_pos v)
  have a := relative_entropy ν (readings y) (μ.prod (piLaw κ)) (drawAll r) supp
  rw [d.log_loss,Finset.sum_sub_distrib] at a
  exact a

/-- A local reconstruction gets every joint event right exactly when
the extra detail adds no total correlation. Missing cells are included. -/
theorem exact_iff :
    (μ.prod (piLaw κ)).SameLaw (drawAll r) ν (readings y) ↔
      ν.totalCorrelation y ≤ μ.totalCorrelation x := by
  have a := d.compare
  rw [show (μ.prod (piLaw κ)).SameLaw (drawAll r) ν (readings y) ↔
      ν.SameLaw (readings y) (μ.prod (piLaw κ)) (drawAll r) from
        ⟨SameLaw.symm,SameLaw.symm⟩,← a.2]
  unfold totalCorrelation
  constructor <;> intro e <;> linarith only [a.1,e]

end LocalDraws

omit [DecidableEq I] in
theorem totalCorrelation_le (push : ν.Push μ p)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i)) :
    μ.totalCorrelation x ≤ ν.totalCorrelation y := by
  classical
  obtain ⟨T,_,τ,t,d⟩ := local_draws push reads
  have a := d.compare.1
  unfold totalCorrelation
  linarith only [a]

end Rati.Condensation.Law
