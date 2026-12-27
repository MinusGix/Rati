/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderPair
import Rati.Condensation.ShellLetter

/-!
# Agreement and orientation coordinates on the parity square

The posterior changes a fair orientation to a biased coin exactly
on agreements. Disagreements keep their original distribution.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Counts
open Real Set TwoReader Masks Rati.Learning Law Law.Shell Words.Order

variable (p : Noise) {n : ℕ}

def flag : Law Bool := toss (1 - p.p)
  ⟨by linarith only [p.small],sub_lt_self _ p.pos⟩

theorem flag_true : (flag p).p true = 1 - p.p := by simp [flag,toss]

theorem flag_false : (flag p).p false = p.p := by simp [flag,toss]

theorem fair (x : Bool) : (uniform Bool).p x = 1 / 2 := by
  simp [uniform,ProbDist.uniform_apply]

def bias := (1 - 3*p.p/2) / (1-p.p)

theorem bias_mul : (1-p.p) * bias p = 1 - 3*p.p/2 :=
  mul_div_cancel₀ _ (by linarith only [p.small])

theorem bias_other : (1-p.p) * (1 - bias p) = p.p/2 := by
  linarith only [bias_mul p]

theorem bias_mem : bias p ∈ Ioo (1 / 2 : ℝ) 1 := by
  have h : 0 < 1-p.p := by linarith only [p.small]
  exact ⟨(lt_div_iff₀ h).mpr (by linarith only [p.small]),
    (div_lt_one h).mpr (by linarith only [p.pos])⟩

theorem level_eq : (1 - p.p) * Shell.level (bias p) = common p := by
  have u : 0 < 1-p.p := by linarith only [p.small]
  have h : (1 - 3*p.p/2) / ((1-p.p)/2) = 2 * bias p := by
    rw [div_eq_iff (half_pos u).ne']
    linarith only [bias_mul p]
  have l : (p.p/2) / ((1-p.p)/2) = 2 * (1 - bias p) := by
    rw [div_eq_iff (half_pos u).ne']
    linarith only [bias_other p]
  rw [← raised_mean p true,Local.mean_law,Shell.level,mul_add,
    ← mul_assoc,← mul_assoc,bias_mul,bias_other]
  simp [klDiv,raised,spike,square,cell,Fintype.sum_prod_type,h,l,div_self (half_pos p.pos).ne']

theorem parameters : Parameters ((flag p).p true) (bias p) := by
  rw [flag_true]
  have u : 0 < 1-p.p := by linarith only [p.small]
  obtain ⟨a,b⟩ := bias_mem p
  have l : 0 < 2*(1-bias p) := by linarith only [b]
  have t : 0 < Shell.slope (bias p) :=
    sub_pos.mpr (log_lt_log l (by linarith only [a]))
  have j : 0 < Shell.level (bias p) :=
    pos_of_mul_pos_right ((common_pos p).trans_eq (level_eq p).symm) u.le
  refine ⟨⟨u,sub_le_self _ p.pos.le⟩,⟨by linarith only [a],b⟩,t,j.le,?_⟩
  have y := mul_le_of_le_one_left t.le b.le
  unfold Shell.slope at y ⊢
  unfold Shell.level
  linarith only [y,Real.log_nonpos l.le (show 2*(1-bias p) ≤ 1 by linarith only [a])]

/-- z records agreement. x tells whether the first bit is b. -/
def letter (b z x : Bool) : State :=
  let t := if x then b else !b
  (t,if z then t else !t)

theorem raised_formula (b : Bool) (g : State → ℝ) :
    (flag p).p true * (bias p * g (letter b true true) +
      (1 - bias p) * g (letter b true false)) +
    (flag p).p false * ((1/2) * g (letter b false true) + (1/2) * g (letter b false false)) =
      (raised p b).p.expect g := by
  rw [flag_true,flag_false,mul_add,← mul_assoc,← mul_assoc,bias_mul,bias_other]
  cases b <;> simp [ProbDist.expect,raised,Fintype.sum_prod_type,spike,letter] <;> ring

end Rati.Condensation.NoisyParity.Words.Counts
