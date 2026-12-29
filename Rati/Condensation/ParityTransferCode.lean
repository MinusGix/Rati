/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTransferLimit
import Rati.Condensation.ParityDistanceRegion

/-!
# Prediction as a test on an actual finite shared message

At a uniformly sampled index, the experiment can include a
decoder or the entire message. The constant depends on the
source noise alone, even when the private masks vary.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning
open Channel TwoState Rati.Math
open Filter
open scoped Topology

open Distance Experiment

variable (n : Noise) {Y F S D : Type} [Fintype F] [Fintype S] [Fintype D] [Nonempty D]
    {ν : Law F} {k : ℕ} [NeZero k] {v C ε η : ℝ}
    {z : F → Fin k → Bool × Bool} {y : Bool → F → Y}

theorem from_price [Nonempty S] (a : Controls n C) (u : 0 < C)
    (h : ν.Push ((square n).iid k) z) (s : F → S)
    (f : ∀ i, Function.FactorsThrough (words k read i ∘ z) (y i))
    (g : info ν y ≤ info ((square n).iid k) (words k read))
    (b : objective ν y s ≤ k * v) :
    (bitChannel n).deficiency (h.withIndex s) ≤ √(C * (v - binaryRate n.p)) := by
  have e := simulates_zero.mpr (BlackwellDominates.refl (h.withIndex s))
  have c : CodeOn h y (h.withIndex s) v 0 0 :=
    ⟨F,S,_,_,ν,id,s,ν.push_id,b,e,e⟩
  have r := a.code_on n u c f g
  rw [sub_zero,max_eq_left deficiency_nonneg] at r
  exact le_sqrt_of_sq_le r

/-- A decoder's own success probability suffices. This bound
requires no external estimate of the Bayes error of the message. -/
theorem from_decoder [Nonempty S] (a : Controls n C) (u : 0 < C)
    (h : ν.Push ((square n).iid k) z) (s : F → S)
    (f : ∀ i, Function.FactorsThrough (words k read i ∘ z) (y i))
    (g : info ν y ≤ info ((square n).iid k) (words k read))
    (b : objective ν y s ≤ k * v)
    (i : Bool) (d : S × Fin k → Bool) {t : ℝ}
    (l : 1 - n.p - t ≤ (h.withIndex s).payoff (weighted (prior n) (predict i)) d) :
    let e := √(C * (v - binaryRate n.p))
    (1 - n.p) * (h.withIndex s).deficiency (bitChannel n) ≤
      (1 - n.p) * e + ceiling n (t + e) := by
  have r := from_price n a u h s f g b
  have m : shortfall n i (h.withIndex s) ≤ t := by
    have w := l.trans (payoff_le_optimum _ _ d)
    unfold shortfall bayesValue
    linarith only [w]
  have w := (shortfall_bounds n (h.withIndex s) i).1
  apply (transfer_approx n (h.withIndex s) i r).trans
  exact add_le_add le_rfl (Tent.meeting_mono (span_pos n) (by linarith only [w,r])
    (add_le_add m le_rfl))

/-- A useful form for a sequence of codes, including a changing
observation alphabet or a supplied lossy readout. -/
theorem from_code {K : Channel (Bool × Bool) D ℝ} (a : Controls n C) (u : 0 < C)
    (b : Code (square n) read K k v ε η) :
    (bitChannel n).deficiency K ≤ ε + √(C * (v - binaryRate n.p)) := by
  have r := le_sqrt_of_sq_le (a.code n u b)
  linarith only [(le_max_left _ _).trans r]

variable {I : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, Nonempty (I j)]
    {F' : ∀ j, Channel (Bool × Bool) (I j) ℝ}
    {length : ℕ → ℕ} [∀ j, NeZero (length j)] {price out back : ℕ → ℝ}

/-- The reverse tolerance need not vanish. Just simulate the
observation from the record and test either original parity. -/
theorem efficient_iff_guess (i : Bool)
    (b : ∀ j, Code (square n) read (F' j) (length j) (price j) (out j) (back j))
    (p : Tendsto price atTop (𝓝 (binaryRate n.p))) (q : Tendsto out atTop (𝓝 0)) :
    LimitExperiment F' (bitChannel n) ↔
      Tendsto (fun j => (F' j).bayesValue (prior n) (predict i)) atTop (𝓝 (1 - n.p)) := by
  obtain ⟨C,u,a⟩ := controls n
  apply limit_iff_guess n i
  have d := q.add (((p.sub_const (binaryRate n.p)).const_mul C).sqrt)
  simp only [sub_self,mul_zero,Real.sqrt_zero,add_zero] at d
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds d
    (fun _ => deficiency_nonneg) fun j => from_code n a u (b j)

end Rati.Condensation.NoisyParity.Words.Public
