/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.UniversalExperiment
import Rati.Condensation.WeightedEstimate
import Rati.Condensation.LogarithmicArchive

/-!
# One logarithmic archive for each fixed weighting of the bills

The weighting, reference and tolerance are fixed first. The
encoder and decoder precede the sampling law. The lower bound
applies to every competing code even if it knows that law.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F X D : Type} [Fintype E] [Fintype D] [Fintype F]
    {n : ℕ} [NeZero n] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {t : ℝ}
    {f : Sample E n → Sample E n} {R : Channel (Sample E n × Fin n) D ℝ}

theorem weightedFee_bound (N d n : ℕ) :
    weightedFee N d n ≤ (N * (N*d + 3 : ℝ) + 1) * log (n+1:ℝ) +
      (1 + 2 * log (N*d+3:ℝ)) := by
  have h := log_cover (N*d) n
  simp only [weightedFee,designFee,publicationCost,supportSize,announcementCost,
    Law.overhead,Cover.overhead,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h ⊢
  rw [show 2 + (N:ℝ)*d + 1 = N*d+3 by ring]
  linarith only [h]

variable [Nonempty D]

theorem weighted_lower {b : ProbDist E ℝ → Option Bool → ℝ} (h : DesignTable x K t f R b)
    (a : 0 ≤ t) (w : ProbDist (Option Bool) ℝ) (ν : Law F) (p : F → E) :
    let y := fun i => x i ∘ p
    let z := f ∘ word n p
    n * weightedPrice ν y (onStates K p) t w ≤
      w.expect (account (excesses (ν.iid n) (words n y) (raw (words n y) z))) := by
  intro y z
  rw [raw_excesses]
  exact weighted_word y (onStates K p) a w (ν.iid n).push_id z ⟨R,h.read ν p⟩

open Classical in
theorem weighted_archive [Nonempty E] (x : Bool → E → X)
    (K : Channel E D ℝ) (a : 0 ≤ t) (w : ProbDist (Option Bool) ℝ) (n : ℕ) [NeZero n] :
    ∃ (f : Sample E n → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      (∀ u, f (f u) = f u ∧ counts n (f u) = counts n u) ∧
      ((Channel.ofDet f).comp (experiment E n)).BlackwellDominates (experiment E n) ∧
      ∀ {F : Type} [Fintype F] (ν : Law F) (p : F → E),
        let y := fun i => x i ∘ p
        let z := f ∘ word n p
        let cost := n * weightedPrice ν y (onStates K p) t w
        Decodes (words n y) (raw (words n y) z) ∧
        (∀ e, tvDist (K (p e)) (R.comp ((ν.iid n).push_id.withIndex z) e) ≤ t) ∧
        Protects ((ν.iid n).push_id.withIndex z) (onStates K p) t ∧
        w.expect (account (excesses (ν.iid n) (words n y) (raw (words n y) z))) ∈
          Icc cost (cost + weightedFee (Fintype.card E) (Fintype.card D) n) := by
  obtain ⟨b,c,u⟩ := weighted_profile x K a w
  obtain ⟨f,R,h⟩ := profile_table x K b c n
  refine ⟨f,R,fun y => ⟨h.fixed y,h.counts_eq y⟩,h.reuse,?_⟩
  intro F _ ν p y z cost
  refine ⟨raw_decodes _ _,h.read ν p,h.protects a ν p,weighted_lower h a w ν p,?_⟩
  rw [raw_excesses]
  exact h.weighted a u ν p

end Rati.Condensation.TwoReader.Histogram
