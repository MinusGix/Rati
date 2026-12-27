/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeStageSample

/-!
# A short list of forecasts with nearly the prescribed state law

Use the score decomposition twice. First split on the expected
cost of public labels. Within each part split on the remaining
cost of the tapes, with the same mixture weights for every label.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {j : Fin n → J} {d : J → F → U → E → ℝ}
    {v e : Draw (LabelRow F U n)} {η m R : ℝ} {b : (Fin n → F) → ℝ}
    {Q X : Type} {q : J → F → U → Q} {D : ℝ}
    {a : (Fin n → F) → (Fin n → U) → ℝ} {good : LabelRow F U n → Prop}
    {L V W B B' C' C₀ : ℝ}

def combined (M N n r : ℕ) (C₀ B C B' C' η : ℝ) :=
  overhead M N n r C₀ η + scoreFee n η B C 4 + scoreFee n η B' C' 4 + 4 * log 2

theorem stages (s : Scale n r η) (c : 1 ≤ C) (c' : 1 ≤ C') (c₀ : 1 ≤ C₀)
    (w₁ : ∀ y, 1 ≤ C * w.p y) (u₁ : ∀ y, 1 ≤ C' * κ.p y)
    (m : Source w κ μ z)
    (e : ∀ i y, |labelScore w κ μ z q j i y| ≤ B)
    (e' : ∀ y i u, |tapeScore κ μ z q j y i u| ≤ B') :
    Near w κ μ z j r (precision r n C₀ η) (list q j r) (μ.iid n).p.prob
      (expected w κ μ z q j + combined (Fintype.card F) (Fintype.card E) n r C₀ B C B' C' η) := by
  let A := expected w κ μ z q j + overhead (Fintype.card F) (Fintype.card E) n r C₀ η
  let L := Near w κ μ z j r (precision r n C₀ η) (list q j r)
  let P := fun b => L (target w κ z j b (fun _ _ => 1))
  have step (V) (h : 1 ≤ V) (b : (Fin n → F) → ℝ)
      (d : PortionScore w (labelScore w κ μ z q j) r V (cutoff n η B C V) b) :
      P b (A + scoreFee n η B C V + scoreFee n η B' C' 4 + 2 * log 2) := by
    refine score_layers (f := tapeScore κ μ z q j) s c' u₁
      (fun y i => ?_) e' (fun a => L (target w κ z j b a))
      (A + scoreFee n η B C V) (fun x y => x.mono y) ?_ ?_
    · unfold tapeScore
      simp [labelCost,ProbDist.expect_sub,ProbDist.expect_const]
    · intro a d l t p p'
      rw [target_tape]
      exact p.half p'
    intro W k a l
    exact stage_near s c c' c₀ h k d l m
  have a : P (fun _ => 1)
      (A + scoreFee n η B' C' 4 + 2*log 2 + scoreFee n η B C 4 + 2*log 2) := by
    refine score_layers (f := fun (_ : Unit) => labelScore w κ μ z q j) s c w₁
      (fun _ i => ?_) (fun _ => e) (fun b => P (b ())) (A + scoreFee n η B' C' 4 + 2*log 2)
      (fun x y => x.mono y) ?_ ?_
    · unfold labelScore
      simp [rate,ProbDist.expect_sub,ProbDist.expect_const]
    · intro a d l t p p'
      unfold P averagePortions
      rw [target_label]
      exact p.half p'
    intro V h b l
    exact (step V h (b ()) (l ())).mono (le_of_eq (by ring))
  unfold P at a
  rw [target_one m] at a
  exact a.mono (le_of_eq (by unfold A combined; ring))

theorem near_prior [Finite J] (m : Source w κ μ z) (q : J → F → U → Q) (c₀ : 1 ≤ C₀) :
    ∃ B C B' C' : ℝ, 1 ≤ C ∧ 1 ≤ C' ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η → ∀ j : Fin n → J,
      Near w κ μ z j r (precision r n C₀ η) (list q j r) (μ.iid n).p.prob
        (expected w κ μ z q j + combined (Fintype.card F) (Fintype.card E) n r C₀ B C B' C' η) := by
  obtain ⟨C,c,l⟩ := inverse_ceiling (fun _ : Unit => w)
  obtain ⟨C',c',l'⟩ := inverse_ceiling (fun _ : Unit => κ)
  obtain ⟨B,b⟩ := (Set.finite_range (fun t : J × F =>
    |labelCost κ μ z q t.1 t.2 - rate w κ μ z q t.1|)).bddAbove
  obtain ⟨B',b'⟩ := (Set.finite_range (fun t : J × F × U =>
    |score κ μ (z t.1 t.2.1) (q t.1 t.2.1) t.2.2 - labelCost κ μ z q t.1 t.2.1|)).bddAbove
  exact ⟨B,C,B',C',c,c',fun s j => stages s c c' c₀ (l ()) (l' ()) m
    (fun i y => b (mem_range_self (j i,y))) (fun y i u => b' (mem_range_self (j i,y i,u)))⟩

end Rati.Condensation.Law.Marginal.Tape
