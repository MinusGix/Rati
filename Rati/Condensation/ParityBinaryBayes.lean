/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryMargins

/-!
# Which decoder should read the fourth label?

Only the disagreement split can change a Bayes decision. The second
reader reverses its vote on that label and gains its full probability
mass. A common prediction for both readers cannot use this gain.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Priority.Diagonal Risk Rati.Learning

/-- The orientation here gives the first test to reader false. -/
def forecast (n : Noise) (m : Mode) (j : Bool) :=
  baseError n.p (bias n) - if m = .opposite ∧ j = true then bonus n.p (bias n) else 0

def guess (b : Bool) (m : Mode) (j : Bool) (w : Bool × Bool) : Bool :=
  if w = (false,false) ∨ (m = .opposite ∧ j = true ∧ w = (true,true)) then !b else b

private theorem min_signed (n : Noise) (m : Mode) (j : Bool) :
    forecast n m j =
      baseError n.p (bias n) + min 0 (signedMass n.p (bias n) m j) := by
  have a := bonus_pos n
  have b := half_pos (mul_pos (show 0 < 1 - n.p by linarith [n.small])
    (sq_pos_of_pos (bias_mem n).1))
  unfold bonus at a
  cases m <;> cases j <;>
    simp [forecast,signedMass,bonus,min_eq_left a.le,min_eq_left b.le,
      min_eq_right (neg_nonpos.mpr a.le)]
  ring

variable {n : Noise} {μ : Law Bool} {i : Report}
    (face : μ.p i.2 = bias n) (high : crossing.p ≤ n.p)
include face

theorem guess_error (m : Mode) (j : Bool) :
    (law n μ μ).error (parity j) (announce i m) (guess i.1 m j) = forecast n m j := by
  rw [vote_rule,face,forecast,← base_eq _ _ j]
  cases m <;> cases j <;> cases i.1 <;>
    simp [vote,guess,rate,signedMass,bonus] <;> ring

/-- Always guessing the marked bit on announcements and the other
bit on silence gives the same error for either target. -/
theorem common_error (m : Mode) (j : Bool) :
    (law n μ μ).error (parity j) (announce i m) (guess i.1 .priority false) =
      baseError n.p (bias n) := by
  rw [vote_rule,face,← base_eq _ _ j]
  cases i.1 <;> simp [vote,guess,rate] <;> ring

include high

/-- Keep the term that depends on the vote at the double-true label.
This way the two bounds can also be added for a single decoder. -/
theorem error_bound (m : Mode) (j : Bool) (d : Bool × Bool → Bool) :
    baseError n.p (bias n) + signedMass n.p (bias n) m j *
      (1 - vote i.1 (d (true,true))) ≤ (law n μ μ).error (parity j) (announce i m) d := by
  obtain ⟨u,v⟩ := margins high m j
  have a : 0 ≤ firstGain n.p (bias n) j := by
    unfold firstGain
    exact div_nonneg (mul_nonneg (by split <;> linarith [n.small]) (bias_mem n).1.le) zero_le_two
  have k (w : Bool × Bool) : vote i.1 (d w) ∈ Icc (0 : ℝ) 1 := by
    unfold vote
    split <;> simp
  rw [vote_rule,face,← base_eq _ _ j,rate]
  dsimp only [Function.comp_apply]
  linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr (k (true,false)).2),
    mul_nonneg v (sub_nonneg.mpr (k (false,true)).2),mul_nonneg (add_nonneg a v)
      (k (false,false)).1]

theorem bayes (m : Mode) : (law n μ μ).BayesErrors parity (announce i m) (forecast n m) := by
  intro j
  refine ⟨⟨_,guess_error face m j⟩,?_⟩
  rintro _ ⟨d,rfl⟩
  apply le_trans _ (error_bound face high m j d)
  rw [min_signed]
  apply add_le_add le_rfl
  unfold vote
  split <;> simp

theorem one_rule (m : Mode) (d : Bool × Bool → Bool) :
    let τ := law n μ μ
    let s := announce i m
    2 * baseError n.p (bias n) ≤ τ.error (parity false) s d + τ.error (parity true) s d := by
  have h := add_le_add (error_bound face high m false d) (error_bound face high m true d)
  refine le_trans ?_ h
  have pos : 0 ≤ 1 - vote i.1 (d (true,true)) := by unfold vote; split <;> norm_num
  have a := mul_nonneg (mul_nonneg (show 0 ≤ 1 - n.p by linarith [n.small])
    (sq_nonneg (bias n))) pos
  cases m <;> simp only [signedMass,Bool.false_eq_true,ite_false,ite_true] <;>
    linarith only [a]

end Rati.Condensation.NoisyParity.Masks.Binary
