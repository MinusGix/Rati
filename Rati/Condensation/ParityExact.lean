/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactRate
import Rati.Condensation.ParityAttainable

/-!
# Exact public experiments on subwords of noisy parity

One message suffices for all subsets up to a fixed positive fraction,
depending on the price allowance and the requested experiment.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment Law.Marginal

variable (n : Noise)

theorem raised_mixture : Mixture (uniform Bool) (raised n) (square n) := by
  intro x
  have h := triple_push n x
  rw [triple,Law.compound_mass] at h
  exact Eq.trans ((uniform Bool).p.expect_congr fun b => ((raised n b).push_id x).symm) h

theorem raised_information (i : Bool) :
    klDiv (raised n i).p (square n).p = klDiv (raised n false).p (square n).p := by
  cases i
  · rfl
  simp [klDiv,raised,square,spike,cell,Fintype.sum_prod_type]
  ring

variable {D : Type} [Fintype D] (K : Channel (Bool × Bool) D ℝ)

/-- Every garbling of the distinguished bit can be implemented
exactly on all sufficiently small subwords at once. -/
theorem exact_of_bit (g : (bitChannel n).BlackwellDominates K) :
    ExactAt (square n) read K (binaryRate n.p) := by
  refine (raised_mixture n).exactAt (raised_information n) read ?_ g
  change Experiment.price read (triple_push n) label ≤ _
  rw [Experiment.price_eq read (triple_push n) label (fun _ _ e => e),triple_cost]

theorem exact_iff_bit [Nonempty D] :
    ExactAt (square n) read K (binaryRate n.p) ↔ (bitChannel n).BlackwellDominates K :=
  ⟨fun h => (attainable_iff_bit n K).mp h.attainable,exact_of_bit n K⟩

theorem exact_iff_attainable [Nonempty D] :
    ExactAt (square n) read K (binaryRate n.p) ↔
      Attainable (square n) read K (binaryRate n.p) := by
  rw [exact_iff_bit,attainable_iff_bit]

end Rati.Condensation.NoisyParity.Words
