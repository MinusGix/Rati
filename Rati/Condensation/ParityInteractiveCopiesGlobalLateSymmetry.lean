/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateWeights
import Rati.Condensation.ParityInteractiveCopiesGlobalLateFloor

/-!
# Uniform error bounds for the three symmetric simulations
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData) {x r : ℝ}

def symmetric (x r : ℝ) : Scheme := ⟨x/2,x/2,0,l.t*(x/2),r⟩

theorem symmetric_mass (x r : ℝ) : (l.symmetric x r).mass = x := by
  simp only [Scheme.mass,symmetric]
  ring

theorem q_low : l.q ≤ l.low := by
  have p := l.tpos
  rw [low,le_div_iff₀ (by positivity : 0 < 1+l.t*l.t),s_eq]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [mul_le_of_le_one_right p.le l.tmax.le]) l.qpos.le

theorem cap_le {x : ℝ} (h : x ≤ l.highMark) : x/2 ≤ l.t*l.q := by
  rw [highMark] at h
  linarith only [h]

theorem fit {u v : ℝ} (a : u ≤ l.q) (b : v ∈ Icc (0 : ℝ) l.q)
    (y : x ∈ Icc l.low l.highMark) (p : 0 ≤ r) (w : l.t * x - l.q ≤ r) :
    (l.symmetric x r).Fits l.q u v := by
  have x0 := l.low_pos.trans_le y.1
  have d := l.cap_le y.2
  have h : l.t*(x/2) ≤ x/2 := mul_le_of_le_one_left (by positivity) l.tmax.le
  refine ⟨half_pos x0 |>.le,half_pos x0 |>.le,le_rfl,?_,d,?_,?_,?_,le_rfl,p,?_⟩
  · rw [symmetric_mass]
    exact y.2.trans l.high_le
  · change x/2 ≤ _
    rw [mul_comm]
    exact d.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left a 1) l.qpos.le)
  · rw [symmetric]
    simpa using mul_nonneg l.qpos.le b.1
  · change l.t*(x/2) ≤ _
    rw [mul_comm l.q]
    exact (h.trans d).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left b.2 1) l.qpos.le)
  rw [symmetric_mass]
  exact w

theorem errors (x r : ℝ) :
    (l.symmetric x r).errors l.q =
      four (l.s-x) (l.q+r-l.t*x/2) (l.q+r-l.t*x/2) (l.t*l.t*x) := by
  funext i
  obtain ⟨i,j⟩ := i
  cases i <;> cases j <;> simp only [Scheme.errors,Scheme.mass,symmetric,four,s,t] <;> ring

theorem error_cap (p : l.low ≤ x) (a : r = 0 ∨ r = l.t * x - l.q) (i : Quad) :
    (l.symmetric x r).errors l.q i ≤ l.t*l.t*x := by
  have u := l.low_pos.trans_le p
  have k : l.q+r-l.t*x/2 ≤ l.t*l.t*x := by
    have v : 1 ≤ l.t*l.t+l.t/2 := by nlinarith only [l.tmin,sq_nonneg (l.t-17/20)]
    rcases a with rfl|rfl
    · linarith only [l.q_low,p,mul_le_mul_of_nonneg_right v u.le]
    have d : l.t/2 ≤ l.t*l.t := by nlinarith only [l.tmin,sq_nonneg (l.t-17/20)]
    linarith only [mul_le_mul_of_nonneg_right d u.le]
  rw [l.errors]
  obtain ⟨i,j⟩ := i
  cases i <;> cases j
  · change l.s-x ≤ _
    exact (sub_le_sub_left p _).trans (l.low_balance.trans_le
      (mul_le_mul_of_nonneg_left p (mul_self_nonneg _)))
  · exact k
  · exact k
  exact le_rfl

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
