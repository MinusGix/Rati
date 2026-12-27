/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderSharp

/-!
# Finite prices of exact product observations

For the distinguished public bit, prescribing the correct product law
even for pairs of positions has a square-root cost.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment

variable (p : Noise) {D : Type} [Fintype D] (K : Channel (Bool × Bool) D ℝ)

/-- One constant suffices for every length and every requested order. -/
theorem root_of_bit (g : (bitChannel p).BlackwellDominates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ExactCode (square p) read K n r (binaryRate p.p + C * √((r:ℝ)/n)) := by
  refine (raised_mixture p).root_code (raised_information p) read ?_ g
  change Experiment.price read (triple_push p) label ≤ _
  rw [Experiment.price_eq read (triple_push p) label (fun _ _ e => e),triple_cost]

/-- Matching bounds from two positions to the whole block. -/
theorem exact_root (e : K.decisions = (bitChannel p).decisions) :
    ∃ C : ℝ, 0 < C ∧ 0 < Order.lower p ∧ ∀ n r : ℕ, 2 ≤ r → r ≤ n →
      ExactCode (square p) read K n r (binaryRate p.p + C * √((r:ℝ)/n)) ∧
      ∀ {v : ℝ}, ExactCode (square p) read K n r v →
        binaryRate p.p + Order.lower p * √((r:ℝ)/n) ≤ v := by
  obtain ⟨C,u,a⟩ := root_of_bit p K (Channel.decisions_eq.mp e).2
  exact ⟨C,u,Order.lower_pos p,fun n r h b =>
    ⟨a n r (by omega) b,fun j => Order.root_le p e j h b⟩⟩

/-- Both constants are uniform in the two independent private tapes. -/
theorem exact_masks_root (e : K.decisions = (bitChannel p).decisions) :
    ∃ C : ℝ, 0 < C ∧ 0 < Order.lower p ∧ ∀ n r : ℕ, 2 ≤ r → r ≤ n →
      ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V),
      ExactCodeOn (((square p).iid n).prod_fst (α.prod β))
        (masked (words n read)) K r (binaryRate p.p + C * √((r:ℝ)/n)) ∧
      ∀ {v : ℝ}, ExactCodeOn (((square p).iid n).prod_fst (α.prod β))
        (masked (words n read)) K r v →
        binaryRate p.p + Order.lower p * √((r:ℝ)/n) ≤ v := by
  obtain ⟨C,u,a⟩ := root_of_bit p K (Channel.decisions_eq.mp e).2
  exact ⟨C,u,Order.lower_pos p,fun n r h b _ _ _ _ α β =>
    ⟨(a n r (by omega) b).masked α β,fun j => Order.root_le_on p e j h b
      (fun _ _ _ l => congrArg Prod.fst l) (info_masked _ _ _ _).le⟩⟩

end Rati.Condensation.NoisyParity.Words
