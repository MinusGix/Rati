/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockComparison
import Rati.Condensation.ParityBitExperiment
import Rati.Condensation.ParityUniversal

/-!
# The limiting experiment of a long near-optimal parity message
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise)

open Classical in
/-- One simulator from a single bit works for all downstream decisions
and all priors. The past is needed only in the reverse direction. -/
theorem history {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : ℕ} [NeZero k] {F Y : Type} [Fintype F]
        {ν : Law F} {z : F → Fin k → Bool × Bool} (h : ν.Push ((square n).iid k) z)
        {y : Bool → F → Y}, (∀ i, Function.FactorsThrough (words k read i ∘ z) (y i)) →
      info ν y ≤ info ((square n).iid k) (words k read) →
      ∀ {C : Finset Bool → Type} {s : (I : Finset Bool) → F → C I}, Decodes y s →
      worst ν y s ≤ k * (binaryRate n.p + δ) →
        let q := rangeFactorization (s Finset.univ)
        (bitChannel n).Simulates (h.withPast read q) ε ∧
        (h.withPast read q).Simulates (bitChannel n) ε ∧
        (bitChannel n).Simulates (h.withIndex q) ε :=
  Comparison.Equivalent.codes (bit_equivalent n) e

/-- On the universal code, taking the indicated coordinate of the
message recovers the reference experiment exactly, at every length. -/
theorem cover_experiment (k : ℕ) [NeZero k] :
    ∃ s : (Fin k → Triple) → Fin k → Bool,
      objective ((triple n).iid k) (fun i => words k read i ∘ Law.word k source) s ≤
        k * binaryRate n.p + Law.overhead 8 2 k ∧
      (Channel.ofDet (fun a : (Fin k → Bool) × Fin k => a.1 a.2)).comp
        (((triple_push n).iid k).withIndex s) = bitChannel n := by
  obtain ⟨s,b,c⟩ := universal n k
  exact ⟨s,b,((triple_push n).iid k).withIndex_map (triple_push n) s
    (fun a => a.1 a.2) label
    (fun u => c u id)⟩

open Filter

/-- Every sufficiently long word has a code with the original
logarithmic overhead and two-way simulation even without the past. -/
theorem universal_experiment {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      ∃ s : (Fin k → Triple) → Fin k → Bool,
        objective ((triple n).iid k) (fun i => words k read i ∘ Law.word k source) s ≤
          k * binaryRate n.p + Law.overhead 8 2 k ∧
        (((triple_push n).iid k).withIndex s).BlackwellDominates (bitChannel n) ∧
        (bitChannel n).Simulates (((triple_push n).iid k).withIndex s) ε := by
  obtain ⟨δ,d,g⟩ := Comparison.Equivalent.blocks (bit_equivalent n) e
  filter_upwards [overhead_small 8 (k := 2) (by decide) d] with k b j
  obtain ⟨s,a,c⟩ := cover_experiment n k
  refine ⟨s,a,⟨_,c⟩,(g ((triple_push n).iid k) s ?_).2.2⟩
  refine (tension_le _ _ _).trans (a.trans ?_)
  rw [mul_add,mul_comm _ δ]
  exact add_le_add le_rfl b.le

end Rati.Condensation.NoisyParity.Words
