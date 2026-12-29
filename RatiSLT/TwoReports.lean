/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationLists
import Rati.Learning.BinarySignal

/-!
# What can one common question about two actions measure?

Any randomized question has three coefficients. Only the contrasts
of degree one and two matter. For deterministic questions they are
both nonzero exactly for an indicator of one agreeing word, or its
complement.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

abbrev Question := Channel (Row 2) Bool ℝ

def yes (Q : Question) (d : ℝ) (μ : Population) :=
  ((records 2 d).population μ).bind Q.kernel

def constant (Q : Question) :=
  (Q ![true, true] true + Q ![false, false] true +
   Q ![true, false] true + Q ![false, true] true) / 4

def linear (Q : Question) := (Q ![true, true] true - Q ![false, false] true) / 2

def quadratic (Q : Question) :=
  (Q ![true, true] true + Q ![false, false] true -
   Q ![true, false] true - Q ![false, true] true) / 4

def mixed (Q : Question) := linear Q ≠ 0 ∧ quadratic Q ≠ 0

def gate (w : Row 2) : Bool := w 0 && w 1

/-- Select one of the two agreeing words, allowing an output relabeling. -/
def IsGate (b : Row 2 → Bool) :=
  b ![true, true] ≠ b ![false, false] ∧ b ![true, false] = b ![false, true]

theorem mixed_iff (b : Row 2 → Bool) : mixed (Channel.ofDet b) ↔ IsGate b := by
  unfold mixed linear quadratic IsGate
  simp only [Channel.ofDet, ProbDist.dirac_apply]
  cases b ![true, true] <;> cases b ![false, false] <;> cases b ![true, false] <;>
    cases b ![false, true] <;> norm_num

theorem gate_mixed : mixed (Channel.ofDet gate) :=
  (mixed_iff gate).mpr (by constructor <;> decide)

theorem conditional (Q : Question) (z : ℝ) :
    ((choice z).iid 2).expect (fun w => Q w true) =
      constant Q + linear Q * tanh z ^ 1 + quadratic Q * tanh z ^ 2 := by
  have hs := (choice z).sum_eq_one
  rw [Fintype.sum_bool] at hs
  have h := ProbePlan.sign_mean z
  have hp : choice z true = (1 + tanh z) / 2 := by linarith
  have hn : choice z false = (1 - tanh z) / 2 := by linarith
  rw [ProbDist.expect, ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Fintype.sum_bool, ProbDist.iid_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hp, hn, constant, linear, quadratic]
  ring

theorem probability (Q : Question) (d : ℝ) (μ : Population) :
    yes Q d μ true = constant Q + linear Q * linkedMoment d 1 μ +
      quadratic Q * linkedMoment d 2 μ := by
  change ((records 2 d).average (μ : Measure Signal)).expect (fun w => Q w true) = _
  rw [average_expect]
  change (∫ x, ((choice (d * x.val)).iid 2).expect (fun w => Q w true)
    ∂(μ : Measure Signal)) = _
  simp_rw [conditional]
  have h₁ := (linked_integrable d 1 μ).const_mul (linear Q)
  have h₂ := (linked_integrable d 2 μ).const_mul (quadratic Q)
  have hh : Integrable (fun x : Signal => constant Q + linear Q * tanh (d * x.val) ^ 1)
      (μ : Measure Signal) := (integrable_const _).add h₁
  rw [integral_add hh h₂, integral_add (integrable_const _) h₁,
    integral_const_mul, integral_const_mul]
  simp [linkedMoment]

theorem gate_probability (d : ℝ) (μ : Population) :
    yes (Channel.ofDet gate) d μ true =
      (1 + 2 * linkedMoment d 1 μ + linkedMoment d 2 μ) / 4 := by
  rw [probability]
  norm_num [constant, linear, quadratic, gate, Channel.ofDet, ProbDist.dirac_apply]
  ring

abbrev design (N : ℕ → ℕ) (d : ℕ → ℝ) : Schedule := ⟨fun _ => 2, N, d⟩

def survey {N : ℕ → ℕ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (d : ℕ → ℝ) (Q : Question) :
    Sequence Population (fun i => Fin (N i) → Y i) :=
  fun i μ => BinaryLink.replies (L i) (yes Q (d i) μ)

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
