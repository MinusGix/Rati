/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityShellLaw
import Rati.Condensation.ShellShift
import Rati.Condensation.MarkedForecast

/-!
# Revealed and hidden letters of a noisy parity readout

A mark is either a fixed distinguished bit or an invitation to
forecast it privately. On a hidden agreement the forecast can
move the log likelihood. For both readers its change exactly
pays for the corresponding change in the number of mistakes.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Overlap
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Marginal Counts

variable (p : Noise) {n : ℕ}

def base : Option Bool → Law State
  | none => square p
  | some b => raised p b

def guess (b : Option Bool) (h : Bool) := b.getD h

abbrev free (b : Option Bool) (z : State) := b = none ∧ z.1 = z.2

def slot (b : Option Bool) (z : State) : ℝ := if free b z then 1 else 0

def win (b : Option Bool) (z : State) (h : Bool) : ℝ := if free b z ∧ z.1 = h then 1 else 0

def visible (b : Option Bool) (z : State) := log ((base p b).p z / (square p).p z)

def center (b : Option Bool) (z : State) :=
  visible p b z + slot b z * Shell.level (Counts.bias p)

def gain (b : Option Bool) (z : State) (h : Bool) :=
  center p b z + (win b z h - slot b z * Counts.bias p) * Shell.slope (Counts.bias p)

def bill (i : Bool) (b : Option Bool) (z : State) (h : Bool) :=
  if z.1 = z.2 then log (2 * Counts.bias p)
  else Shell.slope (Counts.bias p) * miss (read i z) (guess b h)

def allowance (i : Bool) (b : Option Bool) (z : State) :=
  ((uniform Bool).p.expect (bill p i b z) - common p) / Shell.slope (Counts.bias p)

theorem slot_mean (b : Option Bool) :
    (base p b).p.expect (slot b) = if b = none then 1 - p.p else 0 := by
  cases b <;> simp [base,ProbDist.expect,Fintype.sum_prod_type,square,cell,slot,free]
  ring

theorem visible_none (z : State) : visible p none z = 0 := by
  rw [visible,base,div_self ((square p).pos _).ne',log_one]

theorem center_mean (b : Option Bool) :
    (base p b).p.expect (center p b) = common p := by
  unfold center
  rw [ProbDist.expect_add,ProbDist.expect_mul_const,slot_mean]
  cases b with
  | none => simp [show visible p none = fun _ => 0 from funext (visible_none p),
      ProbDist.expect_const,level_eq]
  | some b =>
    simp only [reduceCtorEq,↓reduceIte,zero_mul,add_zero]
    exact (Local.mean_law _ _).symm.trans (raised_mean p b)

theorem allowance_mean (i : Bool) (b : Option Bool) :
    (base p b).p.expect (allowance p i b) = p.p := by
  have u : (base p b).p.expect (fun z => (uniform Bool).p.expect (bill p i b z)) =
      (1 - p.p) * log (2 * Counts.bias p) + p.p / 2 * Shell.slope (Counts.bias p) := by
    cases b with
    | none =>
      cases i <;> simp [ProbDist.expect,Fintype.sum_prod_type,bill,base,square,cell,Counts.fair,
        read,miss,guess] <;> ring
    | some j =>
      cases j <;> cases i <;>
        simp [ProbDist.expect,Fintype.sum_prod_type,bill,base,raised,spike,Counts.fair,
          read,miss,guess] <;> ring
  unfold allowance
  simp only [div_eq_mul_inv,ProbDist.expect_mul_const,ProbDist.expect_sub,ProbDist.expect_const,u]
  rw [← div_eq_mul_inv,div_eq_iff (parameters p).positive.ne',← level_eq]
  have h := congrArg (fun y => y * Shell.slope (Counts.bias p)) (bias_other p)
  unfold Shell.slope Shell.level at *
  linarith only [h]

theorem letter_identity (i : Bool) (b : Option Bool) (z : State) (h : Bool) :
    gain p b z h + Shell.slope (Counts.bias p) * miss (read i z) (guess b h) = bill p i b z h := by
  have u : 0 < 1 - p.p := by linarith only [p.small]
  have a : (1 - 3*p.p/2) / ((1-p.p)/2) = 2 * Counts.bias p := by
    rw [div_eq_iff (half_pos u).ne']
    linarith only [bias_mul p]
  have l : (p.p/2) / ((1-p.p)/2) = 2 * (1 - Counts.bias p) := by
    rw [div_eq_iff (half_pos u).ne']
    linarith only [bias_other p]
  rcases z with ⟨x,y⟩
  cases b with
  | none =>
    cases i <;> cases x <;> cases y <;> cases h <;>
      simp [gain,center,visible_none,slot,win,free,read,guess,miss,bill,
        Shell.level,Shell.slope] <;> ring
  | some j =>
    cases i <;> cases x <;> cases y <;> cases j <;>
      simp [gain,center,visible,base,raised,spike,square,cell,slot,win,free,read,guess,miss,bill,
        Shell.slope,a,l,div_self (half_pos p.pos).ne']

end Rati.Condensation.NoisyParity.Words.Overlap
