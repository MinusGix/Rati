/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ConditionalTransport
import Rati.Condensation.HistogramWords

/-!
# The average letter of a dependent word

Start from any law of words with the right average letter frequencies.
Draw an auxiliary independently at each position given that word.
Its conditional entropy is additive and its entropy is subadditive.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

variable {E D F B : Type} [Fintype E] [Fintype D] [Fintype F]
    {n : ℕ} {ρ : Law D} {μ : Law E} {ν : Law F} {p : F → E} {u : D → Fin n → E}

/-- The only marginal assumption. Different positions need not have
the same law. A uniform choice of position has law `μ` when `n > 0`. -/
def MeanLetters (ρ : Law D) (u : D → Fin n → E) (μ : Law E) :=
  ∀ g : E → ℝ, ρ.p.expect (fun a => ∑ i, g (u a i)) = n * μ.p.expect g

theorem iid_mean (μ : Law E) (n : ℕ) : MeanLetters (μ.iid n) id μ :=
  fun g => μ.iid_expect_sum n g

theorem MeanLetters.entropy [Finite B] (a : MeanLetters ρ u μ) (s : E → B) :
    ρ.H (word n s ∘ u) ≤ n * μ.H s := by
  let _ := Fintype.ofFinite B
  let v := word n s
  have bound := (ρ.reference_entropy (v ∘ u) ((μ.iid n).mass v)
    ((μ.iid n).mass_nonneg _) (fun _ => (μ.iid n).mass_pos _ _) ((μ.iid n).mass_sum _).le).1
  refine bound.trans_eq ?_
  change ρ.p.expect (fun b => TwoReader.Histogram.surprise (μ.iid n) (word n s) (u b)) = _
  simp_rw [TwoReader.Histogram.word_surprise]
  exact a _

theorem MeanLetters.transport (a : MeanLetters ρ u μ) (h : ν.Push μ p) :
    ∃ (G : Type) (_ : Fintype G) (ξ : Law G) (z : G → D) (y : G → Fin n → F),
      ξ.Push ρ z ∧ (∀ w, word n p (y w) = u (z w)) ∧ MeanLetters ξ y ν ∧
      ∀ {S : Type} [Fintype S] (s : F → S),
        ξ.given (word n s ∘ y) z = n * ν.given s p := by
  obtain ⟨G,_,ξ,z,y,k,same,avg,cond⟩ := (h.iid n).transport ρ u
  have b : MeanLetters ξ y ν := by
    intro g
    have j := avg (fun w => ∑ i, g (w i))
    simp_rw [h.conditional_word,ProbDist.expect_pi_sum _ (fun _ => g)] at j
    exact j.trans ((a (fun v => (h.conditional v).expect g)).trans
      (congrArg ((n:ℝ) * ·) (h.conditional_mean g)))
  refine ⟨G,_,ξ,z,y,k,same,b,fun {S} _ s => ?_⟩
  rw [cond,comp_def]
  simp_rw [iid_charge]
  exact (b _).trans (congrArg ((n:ℝ) * ·) (ν.expect_charge s p))

end Rati.Condensation.Law
