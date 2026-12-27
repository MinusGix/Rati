/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SampledExperiment
import Rati.Condensation.EquivalentAuxiliaries
import Rati.Condensation.BlockRefinement
import Rati.Condensation.TwoReaderRelabel

/-!
# Comparing an entire message with the optimal one-position experiment
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Comparison
open Real Set Rati.Learning Law

variable {E X A : Type} [Fintype E] [Fintype A] [Nonempty A] [Fintype X]
  {μ : Law E} {x : Bool → E → X} {K : Channel E A ℝ} {v : ℝ}

/-- An efficient code at a uniformly sampled position, augmented with
the earlier report pairs, admits simulation in both directions. Forgetting
the past preserves simulation from the reference experiment. -/
theorem Equivalent.blocks (a : Equivalent μ x K v) {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : ℕ} [NeZero k] {F S : Type} [Fintype F] [Fintype S]
        {ν : Law F} {z : F → Fin k → E} (h : ν.Push (μ.iid k) z) (s : F → S),
      tension ν (fun i => words k x i ∘ z) s ≤ k * (v + δ) →
        K.Simulates (h.withPast x s) ε ∧ (h.withPast x s).Simulates K ε ∧
        K.Simulates (h.withIndex s) ε := by
  obtain ⟨δ,d,u⟩ := Equivalent.uniform a e
  refine ⟨δ,d,?_⟩
  intro k j F S f g ν z h s t
  have : Nonempty S := ν.nonempty.map s
  have b := (sampled_tension x h s).2
  obtain ⟨l,r⟩ := u h.atPosition (sampledHistory (fun i w => reports x (z w i)) s)
    (le_of_mul_le_mul_left (b.trans t) (Nat.cast_pos.mpr (NeZero.pos k)))
  exact ⟨l,r,by simpa using l.trans (Channel.simulates_zero.mpr (h.forget_past x s))⟩

open Classical in
/-- The actual alphabet of the shared slot consists of the messages
which occur. Additional private information is allowed provided it
introduces no further mutual information between the two reports. -/
theorem Equivalent.codes (a : Equivalent μ x K v) {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : ℕ} [NeZero k] {F Y : Type} [Fintype F]
        {ν : Law F} {z : F → Fin k → E} (h : ν.Push (μ.iid k) z)
        {y : Bool → F → Y}, (∀ i, Function.FactorsThrough (words k x i ∘ z) (y i)) →
      info ν y ≤ info (μ.iid k) (words k x) →
      ∀ {C : Finset Bool → Type} {s : (I : Finset Bool) → F → C I}, Decodes y s →
      TwoReader.worst ν y s ≤ k * (v + δ) →
        let q := rangeFactorization (s Finset.univ)
        K.Simulates (h.withPast x q) ε ∧ (h.withPast x q).Simulates K ε ∧
        K.Simulates (h.withIndex q) ε := by
  obtain ⟨δ,d,u⟩ := Equivalent.blocks a e
  refine ⟨δ,d,?_⟩
  intro k j F Y f ν z h y refines same C s dec price
  apply u
  refine (tension_refinement ν _ refines (same.trans_eq (info_pull h _).symm)).trans ?_
  refine (tension_le _ _ _).trans ?_
  rw [← objective_range]
  exact (lower ν dec).trans price

end Rati.Condensation.TwoReader.Comparison
