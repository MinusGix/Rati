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

def designFee (N d n : ℕ) := publicationCost N d n + N * log (n+1 : ℝ)

def designOverhead (N d n : ℕ) := fitting N n + designFee N d n

variable [Nonempty D]

theorem DesignTable.gross_image {b : ProbDist E ℝ → Option Bool → ℝ}
    (h : DesignTable x K t f R b) (ν : Law F) (p : F → E) (i : Option Bool) :
    let y := fun j => x j ∘ p
    grossCost (ν.iid n) (words n y) (f ∘ word n p) i ≤
      (ν.iid n).p.expect (grossBill D x b i ∘ word n p) + (ν.iid n).H (counts n ∘ word n p) := by
  intro y
  obtain ⟨σ,s⟩ := approximate ν p
  have l : Tendsto (fun j => accountBase ((σ j).iid n) (words n x) i) atTop
      (𝓝 (accountBase (ν.iid n) (words n y) i)) := by
    cases i with
    | some j => exact entropy_limit s n (words n x j)
    | none => exact entropy_limit s n (reports (words n x))
  exact le_of_tendsto_of_tendsto ((account_limit s n x f i).add l)
    ((expect_limit s n (grossBill D x b i)).add (entropy_limit s n (counts n)))
    (Eventually.of_forall fun j => h.gross (σ j) i)

theorem DesignTable.account_image {b : ProbDist E ℝ → Option Bool → ℝ}
    (h : DesignTable x K t f R b) (ν : Law F) (p : F → E) (i : Option Bool) :
    account (sharedCosts (ν.iid n) (words n (fun i => x i ∘ p)) (f ∘ word n p)) i ≤
      (ν.iid n).p.expect (fun w => n * b (Law.empirical (word n p w)) i) +
        designFee (Fintype.card E) (Fintype.card D) n := by
  obtain ⟨σ,s⟩ := approximate ν p
  have cost (j : ℕ) := (h.limits (σ j) i).trans
    (add_le_add le_rfl ((σ j).counts_entropy n))
  have k := le_of_tendsto_of_tendsto (account_limit s n x f i)
    ((expect_limit s n (profileBill D b i)).add_const _) (Eventually.of_forall cost)
  simp only [comp_def,profileBill,expect_add,expect_const,add_assoc] at k
  exact k

theorem DesignTable.estimate (h : DesignTable x K t f R) (ν : Law F) (p : F → E) :
    objective (ν.iid n) (words n (fun i => x i ∘ p)) (f ∘ word n p) ≤
      (ν.iid n).p.expect (fun w => n *
        designPrice (fun i => x i ∘ p) (onStates K p) t (Law.empirical w)) +
      designFee (Fintype.card E) (Fintype.card D) n := by
  rw [objective_eq_maxExcess,← account_le]
  intro i
  refine (h.account_image ν p i).trans_eq ?_
  refine congrArg (· + designFee _ _ _) ((ν.iid n).p.expect_congr fun w => ?_)
  rw [design_empirical,design_empirical]
  rfl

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
