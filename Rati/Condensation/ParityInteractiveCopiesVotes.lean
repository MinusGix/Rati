/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesMessages
import Rati.Condensation.ParityBinaryVote

/-!
# Two optional transfers of prediction error
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning

abbrev Guess := Bool × Bool × Bool → Bool

/-- A rule on the three ordinary labels. Retain the decisions on
misses and guess the marked bit on every hit. -/
def baseline (i : Binary.Report) (d : Guess) (s : Bool × Bool) :=
  if s.1 then i.1 else d (false,s.2,false)

def wrong (i : Binary.Report) (d : Guess) (z : Bool × Bool) : ℝ :=
  if d (true,z) = i.1 then 0 else 1

private theorem sum_four (i : Binary.Report) (f : Binary.Report → ℝ) :
    ∑ j, f j = f i + f (other i) + f (Binary.mate i) + f (far i) := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [Fintype.sum_prod_type,far,other,Binary.mate] <;> ring

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {m : Mode}

open Classical in
private theorem flip_loss (a b c : Bool) :
    (@ite ℝ (a = c) (Classical.propDecidable _) 0 1 -
      @ite ℝ (a = b) (Classical.propDecidable _) 0 1) =
      (if a = b then 1 else -1) * (if c = b then 0 else 1) := by
  cases a <;> cases b <;> cases c <;> norm_num

/-- Only the four worlds on the hit row can alter the errors.
A change of decision on a disagreement helps one target by
exactly the amount it hurts the other. -/
theorem hit_votes (n : Noise) (μ : Law Bool) (i : Binary.Report) (h : m ≠ .full)
    (j : Bool) (d : Guess) :
    let τ := law n μ μ
    τ.error (parity j) (record i m) d -
      τ.error (parity j) (Local.flags (Binary.event i) (Binary.event i)) (baseline i d) =
      ∑ y, τ.p (i,y) * ((if parity j (i,y) = i.1 then 1 else -1) *
        wrong i d (probe i m y)) := by
  dsimp only
  rw [Law.error,Law.error,ProbDist.expect,ProbDist.expect,
    ← Finset.sum_sub_distrib,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro y _
    have b : record i m (i,y) = (true,probe i m y) := by
      simp [record,Dialogue.talk,Binary.event,reply]
    have e : baseline i d (Local.flags (Binary.event i) (Binary.event i) (i,y)) = i.1 := by
      simp [baseline,Local.flags,Binary.event]
    rw [b,e,← mul_sub,flip_loss]
    rfl
  · intro x _ ne
    apply Finset.sum_eq_zero
    intro y _
    have b : d (record i m (x,y)) =
        baseline i d (Local.flags (Binary.event i) (Binary.event i) (x,y)) := by
      simp [record,Dialogue.talk,reply,h,baseline,Local.flags,Local.reply,Binary.event,ne]
    rw [b,sub_self]
  simp

/-- Masses of the two disagreement cells on a hit. -/
def rareMass (p q : ℝ) := p * q ^ 2 / 2
def heavyMass (p q : ℝ) := p * q * (1-q) / 2

/-- Mass carried by each distinguishable disagreement label.
A bit reply groups both cells. A split keeps them distinct. -/
def weightOf (p q : ℝ) (m : Mode) (k : Bool) :=
  match m with
  | .rare => if k then 0 else rareMass p q
  | .heavy => if k then 0 else heavyMass p q
  | .bit => if k then 0 else p*q/2
  | .split => if k then rareMass p q else heavyMass p q
  | _ => 0

def move (p q : ℝ) (m : Mode) (z : Bool → Bool) :=
  (if z false then weightOf p q m false else 0) + (if z true then weightOf p q m true else 0)

def choices (i : Binary.Report) (d : Guess) (z : Bool) := decide (d (true,true,z) ≠ i.1)

def shift (e t : ℝ) (b : Bool) := if b then e-t else e+t

/-- The both-marks protocol spends a label on agreement. -/
def agreement (p q : ℝ) (m : Mode) := if m = .both then (1-p)*q^2/2 else 0

def rest (p q : ℝ) (m : Mode) (j : Bool) :=
  Risk.firstGain p q j - agreement p q m -
    shift 0 (weightOf p q m false + weightOf p q m true) j

theorem vote_identity (n : Noise) (μ : Law Bool) (i : Binary.Report) (h : m ≠ .full)
    (j : Bool) (d : Guess) :
    let τ := law n μ μ
    let q := μ.p i.2
    let e := τ.error (parity j) (Local.flags (Binary.event i) (Binary.event i)) (baseline i d)
    τ.error (parity j) (record i m) d =
      shift e (move n.p q m (choices i d)) j +
      rest n.p q m j * wrong i d (false,false) +
      agreement n.p q m * wrong i d (true,false) := by
  dsimp only
  have c := hit_votes n μ i h j d
  dsimp only at c
  rw [sum_four i] at c
  have e (z) : (if choices i d z then (1:ℝ) else 0) = wrong i d (true,z) := by
    simp [choices,wrong]
  have a (x : ℝ) (z) : (if choices i d z then x else 0) = x * wrong i d (true,z) := by
    rw [← e,mul_ite,mul_one,mul_zero]
  rw [move,a,a]
  simp only [law_apply,cell,parity,far,other,Binary.mate,other_prob] at c
  rw [sub_eq_iff_eq_add.mp c]
  cases m <;> cases j <;>
    simp [probe,rest,agreement,shift,weightOf,Risk.firstGain,heavyMass,rareMass,
      differs,Binary.event,Prod.ext_iff,far,other,Binary.mate] at h ⊢ <;> ring

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
