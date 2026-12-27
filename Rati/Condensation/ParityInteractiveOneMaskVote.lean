/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskCosts
import Rati.Condensation.ParityRiskFlags
import Rati.Condensation.BinaryErrorFrontier

/-!
# The decision cost of replying on a hit
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

open Local Risk

variable {U : Type} [Fintype U] {μ : Law U} {u : Bool × U → Bool}
  {b : Bool} {q : ℝ} (n : Noise)

/-- The second bit is hidden on a miss. On a hit both bits are known. -/
def hitError (n : Noise) (q : ℝ) (i : Bool) :=
  (1 - q)/2 + if i then n.p*q/2 else 0

/-- Separate the two unanimous labels from the single disagreement
label. On the latter the vote helps exactly one of the targets. -/
theorem hit_rule (k : Marks μ u b q) (i : Bool) (d : Bool × Bool → Bool) :
    (law n μ (uniform Unit)).error (parity i) (record u false true) d =
      hitError n q i + firstGain n.p q i * vote b (d (false,false)) +
      (1-n.p)*q/2 * (1 - vote b (d (true,b))) +
      n.p*q/2 * (if i then vote b (d (true,!b)) else 1 - vote b (d (true,!b))) := by
  let v : Bool × Unit → Bool := Prod.fst
  have y (c : Bool) : onBit (uniform Unit) v c = if c then 1 else 0 := by
    cases c <;> simp [onBit,v,Law.mass,uniform]
  refine (Risk.error_eq n μ (uniform Unit) u v b i
    (fun a t => d (a,(if a then true else false) && t))).trans ?_
  simp only [k _,y]
  cases b <;> cases i <;> simp [cell,Risk.mix,hitError,firstGain] <;> ring

theorem hit_frontier (k : Pure (Axis.ofMask μ) u q) (lo : 0 ≤ q) :
    (law n μ (uniform Unit)).ErrorFrontier parity (record u false true)
      (hitError n q) (n.p*q/2) := by
  have a : ∃ b, Marks μ u b q := by
    simp only [Parallel.Pure,rate_ofMask] at k
    rcases k with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨true,by rintro (_|_) <;> [exact l; exact r]⟩
    exact ⟨false,by rintro (_|_) <;> [exact r; exact l]⟩
  obtain ⟨b,m⟩ := a
  refine ⟨div_nonneg (mul_nonneg n.pos.le lo) zero_le_two,fun j => ?_,fun d => ?_⟩
  · let f (w : Bool × Bool) := if w.1 then (if j then w.2 else b) else !b
    refine ⟨f,fun i => ?_⟩
    rw [hit_rule n m]
    cases b <;> cases i <;> cases j <;> simp [Law.favor,f,vote]
  let j := decide (d (true,!b) ≠ b)
  refine ⟨j,fun i => ?_⟩
  rw [hit_rule n m]
  have r : 0 ≤ firstGain n.p q i := by
    unfold firstGain
    exact div_nonneg (mul_nonneg (by split <;> linarith [n.small]) lo) zero_le_two
  have c : 0 ≤ (1-n.p)*q/2 := div_nonneg
    (mul_nonneg (by linarith [n.small]) lo) zero_le_two
  have v : ∀ w, vote b (d w) ∈ Icc (0 : ℝ) 1 := by
    intro w
    unfold vote
    split <;> simp
  have f := mul_nonneg r (v (false,false)).1
  have g := mul_nonneg c (sub_nonneg.mpr (v (true,b)).2)
  have e : (if i = j then 0 else n.p*q/2) = n.p*q/2 *
      (if i then vote b (d (true,!b)) else 1 - vote b (d (true,!b))) := by
    by_cases h : d (true,!b) = b <;> cases i <;> simp [vote,j,h]
  rw [Law.favor,e]
  linarith only [f,g]

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
