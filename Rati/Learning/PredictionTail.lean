/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.StreamLearning
import Rati.Learning.LastError

/-!
# The last wrong prediction

At a fixed population, a deterministic predictor has an exponential
last-mistake tail precisely when its one-time error has an exponential
bound. The same-support obstruction therefore persists on a stream.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}
  {D : Reports E A} {θ : Θ} {b : ℝ}

def Reports.correct (D : Reports E A) (a : A) : PrefixEvent E :=
  fun n w => D n w = a

theorem Reports.exponential (K : Channel Θ E ℝ) (f : Θ → A) (D : Reports E A) (θ : Θ) :
    (D.correct (f θ)).Exponential (K θ) ↔ ExponentialAt K f D.procedure θ := by
  simp only [PrefixEvent.Exponential,correct,Rule.pure_error,ExponentialAt,procedure]
  exact exists_congr fun c => and_congr_right fun _ =>
    eventually_congr (Eventually.of_forall fun _ => sub_le_comm)

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem Reports.last_error (K : Channel Θ E ℝ) (f : Θ → A) (D : Reports E A) (θ : Θ) :
    (∃ c ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (K θ).stream.real ((D.correct (f θ)).laterFailure n) ≤ c^n) ↔
      ExponentialAt K f D.procedure θ :=
  (PrefixEvent.exponential_iff_later _ _).symm.trans (D.exponential K f θ)

theorem Stabilizes.slow (h : Stabilizes K f D) (hs : ¬ SeparatedAt K f θ)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, b^n < (K θ).stream.real ((D.correct (f θ)).laterFailure n) := by
  filter_upwards [h.consistent.slow hs hb] with n hn
  apply lt_of_lt_of_le _ ((D.correct (f θ)).laterFailure_ge _ _)
  change b^n < ((K θ).iid n).chance (fun w => D n w ≠ f θ)
  rw [Rule.pure_error]
  exact lt_sub_comm.mp hn

end Rati.Learning.Classification
