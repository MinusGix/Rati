/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactViews
import Rati.Condensation.AppendScore
import Rati.Condensation.TaggedSignals
import Rati.Learning.Randomization

/-!
# An index sampled independently and announced with the message

For an arbitrary message the value is the average of the individual
experiments' values. Exact singleton views therefore recover the same
experiment also for Rati's random-position observer.
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

open Rati.Math

variable {E F S D : Type} [Fintype E] [Fintype F] [Fintype S] [Fintype D]
    {μ : Law E} {ν : Law F} {k n r : ℕ} {z : F → Fin n → E}
    {s : F → S} {y : F → Fin n → D} {K : Channel E D ℝ}
    {j : Fin k → Fin n} {h : ν.Push (μ.iid n) z}

variable [NeZero n] {A : Type}

theorem withIndex_sum (h : ν.Push (μ.iid n) z) (s : F → S) (u : E → A → ℝ)
    (g : S × Fin n → A) :
    n * (h.withIndex s).payoff u g =
      ∑ i, ((h.letter i).observe s).payoff u (fun a => g (a,i)) := by
  rw [h.withIndex_total]
  simp_rw [observe_payoff]
  exact (ν.sum_expect (fun i a => u (z a i) (g (s a,i)) / μ.p (z a i))).symm

variable [Fintype A] [Nonempty A]

theorem withIndex_optimum (h : ν.Push (μ.iid n) z) (s : F → S) (u : E → A → ℝ) :
    n * (h.withIndex s).optimum u = ∑ i, ((h.letter i).observe s).optimum u := by
  classical
  apply le_antisymm
  · obtain ⟨g,e⟩ : ∃ g, (h.withIndex s).optimum u = (h.withIndex s).payoff u g :=
      Channel.optimum_attained _ _
    rw [e,h.withIndex_sum]
    exact Finset.sum_le_sum fun _ _ => Channel.payoff_le_optimum _ _ _
  have e (i : Fin n) : ∃ g, ((h.letter i).observe s).optimum u =
      ((h.letter i).observe s).payoff u g := Channel.optimum_attained _ _
  choose g b using e
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((h.withIndex s).payoff_le_optimum u (fun a => g a.2 a.1)) (Nat.cast_nonneg _))
  simp_rw [h.withIndex_sum,b]
  exact le_rfl

theorem ExactViews.optimum (a : h.ExactViews s y K r) (b : 1 ≤ r) (u : E → A → ℝ) :
    (h.withIndex s).optimum u = K.optimum u := by
  have e (i : Fin n) : ((h.letter i).observe s).optimum u = K.optimum u :=
    le_antisymm ((a.letter_recover b i).optimum_le u) ((a.letter_forward b i).optimum_le u)
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by exact_mod_cast NeZero.ne n)
  simp [h.withIndex_optimum,e]

theorem ExactViews.sampled (a : h.ExactViews s y K r) (b : 1 ≤ r) :
    (h.withIndex s).BlackwellDominates K ∧ K.BlackwellDominates (h.withIndex s) := by
  have := ν.nonempty.map s
  have := ν.nonempty.map (fun v => y v 0)
  exact ⟨Channel.blackwell_optimum_iff.mpr fun u => (a.optimum b u).ge,
    Channel.blackwell_optimum_iff.mpr fun u => (a.optimum b u).le⟩

end Rati.Condensation.Law.Push
