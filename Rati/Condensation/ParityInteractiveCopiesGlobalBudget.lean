/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalBalance
import Rati.Condensation.ParityInteractiveCopiesGlobalSimulation

/-!
# Allocating the three simulated marks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

/-- The third flag is useful only when the three-state lower
bound exceeds the two-state one. -/
def extra (q v : ℝ) := max 0 ((q*v-gap q v)/(1-q))

/-- The first two allocations sum to the full chance of a mark
minus the desired error. Only the excess disagreement flag uses
more probability. -/
def allocation (q v : ℝ) : Scheme :=
  let δ := gap q v
  ⟨q*(1-2*q),q*(1+q)-δ,extra q v,q-δ-(1-q)*extra q v,0⟩

variable {q u v : ℝ} (h : Small q) (g : v ∈ Icc (0 : ℝ) 1)
include h

theorem budget_min (v : ℝ) : q^2*(3-2*q) ≤ gap q v := by
  have a : q*(3-2*q) ≤ 5/8 := by
    linarith only [mul_nonneg (sub_nonneg.mpr h.2)
      (show 0 ≤ 5/2-2*q by linarith only [h.2])]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right a h.1.le])
    ((two_lb h).trans (le_max_left _ _))

theorem budget_two (v : ℝ) : 2*q^2 ≤ gap q v := by
  have l : 0 ≤ 1-2*q := by linarith only [h.2]
  exact le_trans (by linarith only [mul_nonneg (sq_nonneg q) l]) (budget_min h v)

include g

theorem budget_upper : gap q v ≤ q*(1-q) := (gap_mono h g.2).trans_eq (gap_bit h)

theorem budget_limits :
    (1-q)*(allocation q v).mass ≤ q ∧
    (1-q)*(1-q)*(allocation q v).mass ≤ gap q v := by
  have p := tail_pos h
  have a : two q ≤ gap q v := le_max_left _ _
  have b : three q v ≤ gap q v := le_max_right _ _
  simp only [two,three] at a b
  rw [div_le_iff₀ (by positivity)] at a b
  simp only [allocation,Scheme.mass,extra]
  rcases le_total ((q*v-gap q v)/(1-q)) 0 with f|f
  · rw [max_eq_left f]
    refine ⟨?_,by linarith only [a]⟩
    apply le_of_mul_le_mul_left _ (show 0 < 1+(1-q)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left a p.le,sq_nonneg q]
  rw [max_eq_right f]
  have c := mul_div_cancel₀ (q*v-gap q v) p.ne'
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 1+(1-q)+(1-q)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ 1+(1-q) by positivity),
      congrArg (fun x => (1+(1-q)+(1-q)^2)*x) c,
      mul_nonneg h.1.le (sub_nonneg.mpr g.2)]
  linarith only [b,congrArg (fun x => (1-q)*x) c]

theorem budget_total : (allocation q v).mass ≤ 1-(1-q)*(1-q) := by
  apply le_of_mul_le_mul_left _ (tail_pos h)
  refine (budget_limits h g).1.trans ?_
  have a : 1 ≤ (1-q)*(2-q) := by nlinarith only [h.2,sq_nonneg q]
  linarith only [mul_le_mul_of_nonneg_right a h.1.le]

theorem allocated (a : u ∈ Icc (0 : ℝ) q) :
    (allocation q v).Fits q u v := by
  have p := tail_pos h
  have r := h.1
  have d := budget_two h v
  have b : 0 ≤ gap q v := (by positivity : 0 ≤ 2*q^2).trans d
  have e : 0 ≤ extra q v := le_max_left _ _
  have l : q*v-gap q v ≤ (1-q)*extra q v := (div_le_iff₀' p).mp (le_max_right _ _)
  refine ⟨?_,?_,e,budget_total h g,?_,?_,?_,?_,?_,le_rfl,sub_nonpos.mpr (budget_limits h g).1⟩
  · exact mul_nonneg r.le (by linarith only [h.2] : 0 ≤ 1-2*q)
  · simp only [allocation]
    linarith only [budget_upper h g,sq_nonneg q]
  · simp only [allocation]
    linarith only [sq_nonneg q]
  · simp only [allocation]
    linarith only [d,mul_le_mul_of_nonneg_left a.2 r.le]
  · rw [show (allocation q v).z = extra q v by rfl,mul_comm,← le_div_iff₀ p,
      extra,max_le_iff]
    exact ⟨div_nonneg (mul_nonneg r.le g.1) p.le,
      div_le_div_of_nonneg_right (sub_le_self _ b) p.le⟩
  · simp only [allocation]
    linarith only [l]
  simp only [allocation]
  linarith only [mul_le_mul_of_nonneg_left d r.le,mul_nonneg p.le e,
    pow_nonneg r.le 3]

theorem allocated_errors (i : Quad) : (allocation q v).errors q i ≤ gap q v := by
  obtain ⟨i,j⟩ := i
  cases i <;> cases j
  · simp only [Scheme.errors,allocation,four]
    linarith
  · simp only [Scheme.errors,allocation,four]
    linarith
  · simp only [Scheme.errors,allocation,four]
    linarith only [budget_min h v]
  exact (budget_limits h g).2

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
