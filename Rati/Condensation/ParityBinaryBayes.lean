/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryMargins
import Rati.Condensation.BinaryErrorFrontier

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

variable {n : Noise} {μ : Law Bool} {i : Report}
    (face : μ.p i.2 = bias n) (high : crossing.p ≤ n.p)
include face

/-- The disagreement test contributes exactly one conflicting
label. It has mass `p q² / 2`. -/
def conflict (n : Noise) (m : Mode) :=
  if m = .opposite then bonus n.p (bias n) else 0

theorem corner (m : Mode) (a j : Bool) :
    (law n μ μ).error (parity j) (announce i m) (guess i.1 m a) =
      Law.favor (forecast n m) (conflict n m) a j := by
  rw [vote_rule,face,Law.favor,forecast,← base_eq _ _ j]
  cases m <;> cases a <;> cases j <;> cases i.1 <;>
    simp [vote,guess,rate,signedMass,bonus,conflict] <;> ring

theorem guess_error (m : Mode) (j : Bool) :
    (law n μ μ).error (parity j) (announce i m) (guess i.1 m j) = forecast n m j := by
  simpa [Law.favor] using corner face m j j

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

theorem frontier_raw (m : Mode) :
    (law n μ μ).ErrorFrontier parity (announce i m) (forecast n m) (conflict n m) := by
  refine ⟨by unfold conflict; split; exacts [(bonus_pos n).le,le_rfl],
    fun a => ⟨_,corner face m a⟩,fun d => ?_⟩
  let a := decide (d (true,true) ≠ i.1)
  refine ⟨a,fun j => le_trans ?_ (error_bound face high m j d)⟩
  have h := mul_nonneg (mul_nonneg (show 0 ≤ 1 - n.p by linarith [n.small])
    (sq_nonneg (bias n))) (show 0 ≤ 1 - vote i.1 (d (true,true)) by
      unfold vote
      split <;> norm_num)
  cases m
  · simp [Law.favor,conflict,forecast,signedMass]
  · simp [Law.favor,conflict,forecast,signedMass]
    linarith only [h]
  by_cases e : d (true,true) = i.1 <;> cases j <;>
    simp [Law.favor,conflict,forecast,signedMass,vote,a,e,bonus]

theorem bayes (m : Mode) : (law n μ μ).BayesErrors parity (announce i m) (forecast n m) :=
  (frontier_raw face high m).errors

theorem one_rule (m : Mode) (d : Bool × Bool → Bool) :
    let τ := law n μ μ
    let s := announce i m
    2 * baseError n.p (bias n) ≤ τ.error (parity false) s d + τ.error (parity true) s d := by
  apply le_trans _ ((frontier_raw face high m).sum.2 ⟨d,rfl⟩)
  cases m <;> simp [forecast,conflict] <;> linarith

end Rati.Condensation.NoisyParity.Masks.Binary
