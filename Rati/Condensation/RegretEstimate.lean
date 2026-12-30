/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.RegretWord
import Rati.Condensation.WeightedArchive

/-!
# Cost of the same empirical allowance above each coordinate minimum

The separate minima may drift differently with the law.
Each is charged against its own weighted optimum. The only
remaining fitting term is for their common allowance.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F X D : Type} [Fintype E] [Fintype D] [Fintype F]
    {n : ℕ} [NeZero n] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {t : ℝ}
    {f : Sample E n → Sample E n} {R : Channel (Sample E n × Fin n) D ℝ}

open Fitting
variable [Nonempty D] {P : ProbDist E ℝ}
    {b : ProbDist E ℝ → Option Bool → ℝ} {ν : Law F} {p : F → E}

theorem DesignTable.regret_estimate (h : DesignTable x K t f R b)
    (a : 0 ≤ t) (c : ProbDist E ℝ → ℝ)
    (l : ∀ Q, b Q = floorPrice x K t Q + fun _ => c Q) (e : ν.mass p = P.prob) :
    let y := words n (fun i => x i ∘ p)
    let z := f ∘ word n p
    totalRegret x K t P n (account (excesses (ν.iid n) y (raw y z))) ≤
      (P.iid n).expect (fun u => n * c (Law.empirical u)) +
        (publicationCost (Fintype.card E) (Fintype.card D) n +
          (ν.iid n).H (counts n ∘ word n p)) := by
  intro y z
  have u : (ν.iid n).mass (word n p) = (P.iid n).prob := by
    funext w
    rw [iid_mass,e]
    exact (ProbDist.iid_apply P n w).symm
  rw [raw_excesses,totalRegret_le,← expect_mass _ _ u]
  intro i
  have k (Q) : (dirac i).expect (b Q) = weightedRate x K t (dirac i) Q + c Q := by
    rw [expect_dirac,l]
    rfl
  have m := h.weighted_extra a c k ν p
  rw [expect_dirac,← weighted_mass x K t (dirac i) ν p e,add_assoc] at m
  exact m

theorem DesignTable.regret_bound (h : DesignTable x K 0 f R (regretProfile x K))
    (e : ν.mass p = P.prob) :
    let y := words n (fun i => x i ∘ p)
    let z := f ∘ word n p
    let cost := n * regretPrice x K P
    totalRegret x K 0 P n (account (excesses (ν.iid n) y (raw y z))) ∈
      Icc cost (cost + bias (regretPrice x K) P n +
        designFee (Fintype.card E) (Fintype.card D) n) := by
  intro y z cost
  constructor
  · rw [raw_excesses]
    apply regret_lower
    rw [profiles_mass x K 0 ν p e]
    exact budgets_iff.mpr ⟨_,inferInstance,_,word_allocation (fun i => x i ∘ p)
      (ν.iid n).push_id z,R,h.read ν p⟩
  obtain ⟨σ,s⟩ := approximate ν p
  have l := le_of_tendsto (entropy_limit s n (counts n))
    (Filter.Eventually.of_forall fun j => (σ j).counts_entropy n)
  unfold cost
  rw [bias,add_sub_cancel]
  exact (h.regret_estimate le_rfl (regretPrice x K) (fun _ => rfl) e).trans
    (add_le_add le_rfl (add_le_add le_rfl l))

end Rati.Condensation.TwoReader.Histogram
