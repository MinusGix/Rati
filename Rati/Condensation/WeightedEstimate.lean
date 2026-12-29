/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.GrossDesign
import Rati.Condensation.DesignEstimate

/-!
# A uniform logarithmic allowance with fixed coalition weights

Charging gross cost first eliminates the fitting term. The
publication fee and one copy of the histogram entropy suffice.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F X D : Type} [Fintype E] [Fintype D] [Fintype F]
    {n : ℕ} [NeZero n] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {t : ℝ}
    {f : Sample E n → Sample E n} {R : Channel (Sample E n × Fin n) D ℝ}

open CountSimulation
variable {b : ProbDist E ℝ → Option Bool → ℝ} {w : ProbDist (Option Bool) ℝ}

def weightedFee (N d n : ℕ) := designFee N d n

theorem weighted_sample (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (w : ProbDist (Option Bool) ℝ) (z : Sample E n) :
    weightedRate x K t w (Law.empirical z) =
      weightedPrice (position n) (fun i => x i ∘ z) (onStates K z) t w := by
  classical
  apply weighted_mass
  funext e
  simp [Law.empirical,Law.mass,position,ProbDist.map_apply]

variable [Nonempty D]

theorem weighted_image (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) (n : ℕ) [NeZero n] (ν : Law F) (p : F → E) :
    (ν.iid n).p.expect (fun z => n * weightedRate x K t w (Law.empirical (word n p z))) ≤
      n * weightedPrice ν (fun i => x i ∘ p) (onStates K p) t w +
        (Fintype.card E - 1 : ℝ) := by
  classical
  obtain ⟨κ,m⟩ := ν.to_range p
  let e := (Subtype.val : range p → E)
  let y := fun i => x i ∘ e
  let L := onStates K e
  have eq : weightedPrice ν (fun i => x i ∘ p) (onStates K p) t w =
      weightedPrice κ y L t w :=
    congrArg (fun s => sInf (w.expect '' s)) (budgets_repeated y L m t)
  rw [eq]
  have le := Nat.cast_le (α := ℝ) |>.mpr (Fintype.card_le_of_injective e Subtype.val_injective)
  refine le_trans (b := n * weightedPrice κ y L t w + (Fintype.card (range p) - 1 : ℝ)) ?_
    (add_le_add le_rfl (sub_le_sub le le_rfl))
  let g (z : Sample (range p) n) := n * weightedRate y L t w (Law.empirical z)
  have h : (ν.iid n).p.expect (g ∘ word n (rangeFactorization p)) = (κ.iid n).p.expect g :=
    (m.iid n).expect g
  refine le_trans (le_of_eq ?_) (h.trans_le (empirical_weighted κ y L a w n))
  refine expect_congr _ fun z => ?_
  simp only [comp_apply,g,weighted_sample]
  rfl

/-- A profile may spend a different amount above the weighted optimum
at each empirical law. Retain that amount separately from the fee. -/
theorem DesignTable.weighted_extra (h : DesignTable x K t f R b) (a : 0 ≤ t)
    (c : ProbDist E ℝ → ℝ) (m : ∀ P, w.expect (b P) = weightedRate x K t w P + c P)
    (ν : Law F) (p : F → E) :
    w.expect (account (sharedCosts (ν.iid n) (words n (fun i => x i ∘ p)) (f ∘ word n p))) ≤
      n * weightedPrice ν (fun i => x i ∘ p) (onStates K p) t w +
        (ν.iid n).p.expect (fun z => n * c (Law.empirical (word n p z))) +
        (publicationCost (Fintype.card E) (Fintype.card D) n +
          (ν.iid n).H (counts n ∘ word n p)) := by
  let y := fun j => x j ∘ p
  let L := onStates K p
  let fee := publicationCost (Fintype.card E) (Fintype.card D) n
  have avg (z : Sample F n) :
      w.expect (fun i => grossBill D x b i (word n p z)) =
        n * weightedGross y L t w (Law.empirical z) + n * c (Law.empirical (word n p z)) +
          fee := by
    simp only [grossBill,expect_add,expect_const_mul,expect_const,m,
      weightedGross,weighted_sample,profileBase_sample,funext (profileBase_sample y z)]
    rw [add_right_comm (weightedPrice _ _ _ _ _) (c _) _,mul_add]
    rfl
  have k := w.expect_mono (h.gross_image ν p)
  change w.expect (fun i => grossCost (ν.iid n) (words n y) (f ∘ word n p) i) ≤ _ at k
  simp only [grossCost,accountBase_words,expect_add,expect_const,expect_const_mul] at k
  rw [expect_swap] at k
  simp only [comp_apply,avg,expect_add,expect_const,expect_const_mul] at k
  have g := mul_le_mul_of_nonneg_left (empirical_gross ν y L a w n) (Nat.cast_nonneg (α:=ℝ) n)
  rw [gross_positive] at g
  change _ ≤ n * weightedPrice ν y L t w + _ + (fee + _)
  rw [expect_const_mul]
  linarith! only [k,g]

theorem DesignTable.weighted_exact_fee (h : DesignTable x K t f R b) (a : 0 ≤ t)
    (m : ∀ P, w.expect (b P) = weightedRate x K t w P) (ν : Law F) (p : F → E) :
    w.expect (account (sharedCosts (ν.iid n) (words n (fun i => x i ∘ p)) (f ∘ word n p))) ≤
      n * weightedPrice ν (fun i => x i ∘ p) (onStates K p) t w +
        (publicationCost (Fintype.card E) (Fintype.card D) n +
          (ν.iid n).H (counts n ∘ word n p)) := by
  have eq (P) : w.expect (b P) = weightedRate x K t w P + 0 := by rw [m,add_zero]
  simpa only [mul_zero,expect_const,add_zero] using h.weighted_extra a (fun _ => 0) eq ν p

theorem DesignTable.weighted (h : DesignTable x K t f R b) (a : 0 ≤ t)
    (m : ∀ P, w.expect (b P) = weightedRate x K t w P) (ν : Law F) (p : F → E) :
    w.expect (account (sharedCosts (ν.iid n) (words n (fun i => x i ∘ p)) (f ∘ word n p))) ≤
      n * weightedPrice ν (fun i => x i ∘ p) (onStates K p) t w +
        weightedFee (Fintype.card E) (Fintype.card D) n := by
  obtain ⟨σ,s⟩ := approximate ν p
  have l := le_of_tendsto (entropy_limit s n (counts n))
    (Filter.Eventually.of_forall fun j => (σ j).counts_entropy n)
  exact (h.weighted_exact_fee a m ν p).trans (add_le_add le_rfl (add_le_add le_rfl l))

end Rati.Condensation.TwoReader.Histogram
