/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReader
import Rati.Condensation.ConditionalCharge

/-!
# The entropy cost of a randomized common description

The three coordinates of tension are the gaps in the Gray–Wyner
rate inequalities. For a single observation each optimal excess at
a fixed shared label adds exactly the same conditional entropy to
its corresponding gap. The identity also applies on every finite
extension. See Prabhakaran and Prabhakaran, arXiv:1206.1282,
Definition 2.2 and Theorem 4.3.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning

variable {E X S : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) (s : E → S)

def reports (w : E) := (x false w, x true w)

theorem joint_reports : μ.joint x Finset.univ = μ.H (reports x) := by
  apply μ.H_congr
  intro u v
  rw [block_eq]
  refine ⟨fun h => Prod.ext (h false (Finset.mem_univ _)) (h true (Finset.mem_univ _)),?_⟩
  intro h i _
  cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- The part of the shared description unpredictable even with both reports. -/
def hiddenEntropy := μ.given s (reports x)

theorem hiddenEntropy_nonneg : 0 ≤ hiddenEntropy μ x s :=
  sub_nonneg.mpr (μ.H_mono fun _ _ h => congrArg Prod.snd h)

/-- The private rate gap for reader i, the information that s gives
about the other report conditional on i's report. -/
def help (i : Bool) := μ.given s (x i) - hiddenEntropy μ x s

/-- The residual mutual information of the two reports given s. -/
def residualInfo :=
  μ.given (x false) s + μ.given (x true) s - μ.given (reports x) s

def tension := max (max (help μ x s false) (help μ x s true)) (residualInfo μ x s)

theorem joint_gap :
    info μ x + μ.given s (x false) + μ.given s (x true) - μ.H s =
      residualInfo μ x s + hiddenEntropy μ x s := by
  rw [info,joint_reports,residualInfo,hiddenEntropy]
  linarith only [μ.given_swap s (x false),μ.given_swap s (x true),μ.given_swap s (reports x)]

theorem objective_eq_tension :
    objective μ x s = tension μ x s + hiddenEntropy μ x s := by
  rw [objective,joint_gap,tension,← max_add_add_right,← max_add_add_right,help,help,
    sub_add_cancel,sub_add_cancel]

theorem tension_le : tension μ x s ≤ objective μ x s := by
  rw [objective_eq_tension]
  exact le_add_of_nonneg_right (hiddenEntropy_nonneg μ x s)

theorem tension_eq_iff :
    tension μ x s = objective μ x s ↔ Function.FactorsThrough s (reports x) := by
  rw [objective_eq_tension,eq_comm,add_eq_left,hiddenEntropy,μ.given_zero_iff]

/-- Mutual information between the shared label and reader i's report. -/
def gained (i : Bool) := μ.H s - μ.given s (x i)

/-- The least informed reader sets the singleton cost. A further
penalty applies only when both readers are below mutual information. -/
theorem objective_eq_gained :
    objective μ x s = μ.H s - min (gained μ x s false) (gained μ x s true) +
      max (info μ x - max (gained μ x s false) (gained μ x s true)) 0 := by
  unfold objective gained
  rcases le_total (μ.given s (x false)) (μ.given s (x true)) with h|h
  · rw [max_eq_right h,min_eq_right (sub_le_sub_left h _),max_eq_left (sub_le_sub_left h _),
      add_max,add_zero,max_comm]
    congr 1 <;> ring
  rw [max_eq_left h,min_eq_left (sub_le_sub_left h _),max_eq_right (sub_le_sub_left h _),
    add_max,add_zero,max_comm]
  congr 1 <;> ring

/-- Equal information on all three edges is exactly the condition
that the three excesses tie. -/
theorem tied_iff :
    (μ.given s (x false) = μ.given s (x true) ∧
      μ.given s (x false) = info μ x + μ.given s (x false) + μ.given s (x true) - μ.H s) ↔
      gained μ x s false = info μ x ∧ gained μ x s true = info μ x := by
  unfold gained
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b]

/-- The private records remain the original reports, so any upper
bounds on the three description lengths give an exact-decoding result. -/
theorem objective_le_of_rates {a b c : ℝ}
    (l : μ.given (x false) s ≤ a) (r : μ.given (x true) s ≤ b) (m : μ.H s ≤ c) :
    objective μ x s ≤ max (max (a + c - μ.H (x false)) (b + c - μ.H (x true)))
      (a + b + c - μ.H (reports x)) := by
  have u := μ.given_swap s (x false)
  have v := μ.given_swap s (x true)
  rw [objective,info,joint_reports]
  apply max_le_max (max_le_max ?_ ?_) <;> linarith only [l,r,m,u,v]

/-- Nonnegative weights with sum one support the worst cost. The
shared entropy has coefficient one whatever the weights. -/
theorem weighted_le {a : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) 1) :
    μ.H s + a * (μ.given (x false) s + μ.given (x true) s) -
      ((1 - a) * (μ.H (x false) + μ.H (x true)) +
       (2 * a - 1) * μ.H (reports x)) ≤ objective μ x s := by
  have l : μ.given s (x false) ≤ objective μ x s := (le_max_left _ _).trans (le_max_left _ _)
  have r : μ.given s (x true) ≤ objective μ x s := (le_max_right _ _).trans (le_max_left _ _)
  have m : info μ x + μ.given s (x false) + μ.given s (x true) - μ.H s ≤ objective μ x s :=
    le_max_right _ _
  rw [info,joint_reports] at m
  linarith only [mul_le_mul_of_nonneg_left (add_le_add l r) (sub_nonneg.mpr ha.2),
    mul_le_mul_of_nonneg_left m (show 0 ≤ 2 * a - 1 by linarith only [ha.1]),
    congrArg (a * ·) (μ.given_swap s (x false)),congrArg (a * ·) (μ.given_swap s (x true))]

end Rati.Condensation.TwoReader
