/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DesignReadout
import Rati.Condensation.EmpiricalDesign

/-!
# Storage cost of the universal experiment

The empirical optimum is charged first. Its fitting bound and
the encoding fee are independent of the number and probabilities
of any additional hidden states.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F X D : Type} [Fintype E] [Fintype D] [Fintype F]
    {n : ℕ} [NeZero n] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {t : ℝ}
    {f : Sample E n → Sample E n} {R : Channel (Sample E n × Fin n) D ℝ}

open Filter Topology

def designFee (N d n : ℕ) := publicationCost N d n + 2 * (N * log (n+1 : ℝ))

def designOverhead (N d n : ℕ) := fitting N n + designFee N d n

variable [Nonempty D]

theorem DesignTable.estimate (h : DesignTable x K t f R) (ν : Law F) (p : F → E) :
    objective (ν.iid n) (words n (fun i => x i ∘ p)) (f ∘ word n p) ≤
      (ν.iid n).p.expect (fun w => n *
        designPrice (fun i => x i ∘ p) (onStates K p) t (Law.empirical w)) +
      designFee (Fintype.card E) (Fintype.card D) n := by
  obtain ⟨σ,s⟩ := approximate ν p
  have cost (j : ℕ) := (h.cost (σ j)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((σ j).counts_entropy n) zero_le_two))
  have b := le_of_tendsto_of_tendsto (objective_limit s n x f)
    ((expect_limit s n (designBill x K t)).add_const _) (Eventually.of_forall cost)
  have eq (w : Sample F n) : designBill x K t (word n p w) =
      n * designPrice (fun i => x i ∘ p) (onStates K p) t (Law.empirical w) +
        publicationCost (Fintype.card E) (Fintype.card D) n := by
    rw [designBill,design_empirical,design_empirical]
    rfl
  simp only [comp_def,eq,expect_add,expect_const,add_assoc] at b
  exact b

theorem DesignTable.upper (h : DesignTable x K t f R) (a : 0 ≤ t) (ν : Law F) (p : F → E) :
    objective (ν.iid n) (words n (fun i => x i ∘ p)) (f ∘ word n p) ≤
      n * minimumPrice ν (fun i => x i ∘ p) (onStates K p) t +
        designOverhead (Fintype.card E) (Fintype.card D) n := by
  classical
  obtain ⟨κ,m⟩ := ν.to_range p
  let e := (Subtype.val : range p → E)
  let y := fun i => x i ∘ e
  let L := onStates K e
  have b := empirical_design κ y L a n
  have c : fitting (Fintype.card (range p)) n ≤ fitting (Fintype.card E) n := by
    have s := Fintype.card_le_of_injective e Subtype.val_injective
    unfold fitting
    gcongr
  have d := (h.estimate κ e).trans (add_le_add
    (b.trans (add_le_add le_rfl c)) le_rfl)
  rw [add_assoc,← price_repeated y L m,← objective_pull (m.iid n)] at d
  exact d

theorem DesignTable.lower (h : DesignTable x K t f R) (a : 0 ≤ t) (ν : Law F) (p : F → E) :
    n * minimumPrice ν (fun i => x i ∘ p) (onStates K p) t ≤
      objective (ν.iid n) (words n (fun i => x i ∘ p)) (f ∘ word n p) := by
  have u : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← le_div_iff₀' u]
  apply (least_price _ _ _ a).2
  exact of_message (ν.iid n).push_id (f ∘ word n p)
    (le_of_eq (mul_div_cancel₀ _ u.ne').symm) ⟨R,h.read ν p⟩

end Rati.Condensation.TwoReader.Histogram
