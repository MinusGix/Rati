/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicFlipBinary

/-!
# Equal accuracy on both reports can hide a strict decision gap

The two tasks predict the first or second bit from the observation
under the actual source law. The formula includes the entire
probability of disagreement.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState

variable (n : Noise) {u v : ℝ} (hu : u ∈ Icc 0 (1 / 2 : ℝ))
    (hv : v ∈ Icc 0 (1 / 2 : ℝ))

def predict (i : Bool) (x : Bool × Bool) (a : Bool) : ℝ := if read i x = a then 1 else 0

theorem predict_unit (i : Bool) : UnitPayoff (predict i) := by
  intro x a
  unfold predict
  split <;> norm_num

theorem prediction {Y : Type} [Fintype Y] (K : Channel Bool Y ℝ) (i : Bool) :
    (K.comp pick).bayesValue (prior n) (predict i) =
      1 / 2 + (1 - n.p) * curve K (1 / 2) := by
  let u := weighted (prior n) (predict i)
  have e (b a) : Intermediate.reduce pick u b a =
      n.p / 4 + (1 - n.p) * guess fairWeights b a := by
    cases i <;> cases b <;> cases a <;>
      simp [Intermediate.reduce,Intermediate.project,u,weighted,predict,read,pick,guess,
        fairWeights,prior,square,cell,Fintype.sum_prod_type] <;> ring
  rw [bayesValue,Intermediate.optimum_comp,row_affine K (fun _ => n.p / 4) (mass_pos n).le e,
    TwoState.gain_guess,curve,Fintype.sum_bool,fairWeights,fairWeights,
    show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]
  ring

theorem noisy_accuracy (i : Bool) :
    (noisy n hu).bayesValue (prior n) (predict i) = 1 - n.p - span n * u := by
  have a := (crossover_le (flip_range n) hu).2
  rw [← restore n (noisy_available n hu),prediction,noisy_diagonal,flipped,cascade,
    curve_symmetric,max_eq_right (by linarith only [a] :
      1 / 2 - (1 - TwoState.crossover (agreementFlip n.p) u) ≤ 0),
    max_eq_left (sub_nonneg.mpr a),← netFlip]
  linarith only [cross_eq n u]

theorem missing_accuracy (i : Bool) :
    (missing n hv).bayesValue (prior n) (predict i) = 1 - n.p - span n * v := by
  have h := fair_tie (flip_range n) hv
  rw [gap,sub_eq_zero] at h
  rw [← restore n (missing_available n hv),prediction,missing_diagonal,h]
  exact (prediction n (flipped (flip_range n) hv) i).symm.trans (by
    rw [← noisy_diagonal,restore n (noisy_available n hv),noisy_accuracy])

theorem equally_accurate (i : Bool) :
    (missing n hu).bayesValue (prior n) (predict i) =
      (noisy n hu).bayesValue (prior n) (predict i) := by
  rw [missing_accuracy,noisy_accuracy]

/-- When both accuracy tasks tie, the erasure can always
simulate the flip by filling in the missing bit fairly. -/
theorem simulate_noisy :
    (missing n hu).BlackwellDominates (noisy n hu) :=
  ⟨fairFill,by rw [missing,← comp_assoc,fill]⟩

/-- At every noise below one third there are two attainable
observations matching both prediction tasks, with a strict
separation between two-action and unrestricted gains. -/
theorem low (h : n.p < 1 / 3) :
    ∃ K : Channel (Bool × Bool) Bool ℝ, ∃ L : Channel (Bool × Bool) (Option Bool) ℝ,
      Available n K ∧ Available n L ∧ L.BlackwellDominates K ∧
      (∀ i, L.bayesValue (prior n) (predict i) = K.bayesValue (prior n) (predict i)) ∧
      ∃ b d, IsGreatest (values n Bool K L) b ∧ IsGreatest (K.gains L (prior n).prob) d ∧
        b < d := by
  let s := room n / 2
  have m := room_lt n
  have x : 0 < s := by unfold s room; linarith only [h]
  have y : s < 1 / 2 := by unfold s; linarith only [m]
  have f := show s ∈ Icc (0 : ℝ) (1 / 2) from ⟨x.le,y.le⟩
  refine ⟨_,_,noisy_available n f,missing_available n f,simulate_noisy n f,
    equally_accurate n f,_,_,binary n f f,full n f f,(strict_binary n x x y).mpr ?_⟩
  have p : span n < 1 := by unfold span; linarith only [n.pos]
  exact (mul_lt_of_lt_one_left x p).trans (by unfold s at x ⊢; linarith only [x])

end Rati.Condensation.NoisyParity.Words.Public
