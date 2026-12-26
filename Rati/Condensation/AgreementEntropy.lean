/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CommonKnowledge
import Rati.Condensation.Translation

/-!
# From epistemic agreement to equality of conditional entropies
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Rati.LogicalInduction.EpistemicAgreement

variable {E X Y S : Type} [Fintype E] (μ : Law E) (s : E → S)

/-- Use the same weights as a common prior for epistemic agreement. -/
def prior : Prior E ℝ := ⟨μ.p,μ.p.nonneg,μ.p.sum_eq_one⟩

open Classical in
theorem posterior_event [DecidableEq E] (f : E → X) (b : S) :
    Knowledge.posterior μ.prior (Finset.univ.filter (fun w => s w = b)) f =
      fun w => μ.posterior s f (f w) b := by
  funext w
  unfold Knowledge.posterior Prior.condProb Prior.mass posterior
  congr 1
  · rw [show poss (Knowledge.same f) w ∩ Finset.univ.filter (fun a => s a = b) =
        Finset.univ.filter (fun a => (s a,f a) = (b,f w)) from by
          ext a
          simp [Knowledge.same,eq_comm,and_comm],Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases e : s a = b <;> by_cases g : f a = f w <;> simp [e,g,prior]
  · rw [show poss (Knowledge.same f) w = Finset.univ.filter (fun a => f a = f w) from by
          ext a
          simp [Knowledge.same,eq_comm],Finset.sum_filter]
    rfl

/-- A refinement saves no conditional entropy exactly when it leaves
all the conditional probabilities unchanged. -/
theorem given_eq_iff_posterior {f : E → X} {g : E → Y} (h : Function.FactorsThrough f g) :
    μ.given s g = μ.given s f ↔
      ∀ w b, μ.posterior s g (g w) b = μ.posterior s f (f w) b := by
  constructor
  · intro eq w b
    have ind := (μ.given_refinement s h).2.mp eq
    unfold posterior
    apply (div_eq_div_iff (μ.mass_pos g w).ne' (μ.mass_pos f w).ne').mpr
    by_cases hit : ∃ v, s v = b ∧ f v = f w
    · obtain ⟨v,rfl,hv⟩ := hit
      have k := ind v w hv
      dsimp only at k
      rw [hv] at k
      convert k using 2
      apply Finset.sum_congr rfl
      intro u _
      by_cases a : g u = g w
      · by_cases b : s u = s v <;> simp [b,a,h a]
      · simp [a]
    have no : ∀ u, ¬(s u = b ∧ f u = f w) := fun u hu => hit ⟨u,hu⟩
    have no' : ∀ u, ¬(s u = b ∧ g u = g w) := fun u hu => no u ⟨hu.1,h hu.2⟩
    simp [mass,no,no']
  intro e
  rw [given_log,given_log]
  simp_rw [e]

/-- A posterior that is already readable on a coarser partition is
the posterior on that partition, by the agreement theorem. -/
theorem given_eq_of_read {f : E → X} {g : E → Y} (h : Function.FactorsThrough f g)
    (read : ∀ b, Function.FactorsThrough (fun w => μ.posterior s g (g w) b) f) :
    μ.given s g = μ.given s f := by
  classical
  rw [μ.given_eq_iff_posterior s h]
  intro w b
  have k := Knowledge.posterior_eq μ.prior μ.pos
    (Finset.univ.filter (fun u => s u = b)) h (by rw [μ.posterior_event]; exact read b)
  rw [μ.posterior_event,μ.posterior_event] at k
  exact congrFun k w

/-- The double Markov property for any nonempty group. If each member
alone knows as much about the target as the finer report, then their
common part knows just as much. No rectangular support is required. -/
theorem given_part {I : Type} {Z : I → Type}
    (x : (i : I) → E → Z i) {A : Finset I} (ne : A.Nonempty) {g : E → Y}
    (refines : ∀ i ∈ A, Function.FactorsThrough (x i) g)
    (ties : ∀ i ∈ A, μ.given s g = μ.given s (x i)) :
    μ.given s g = μ.given s (part x A) := by
  obtain ⟨i,hi⟩ := ne
  refine μ.given_eq_of_read s (fun _ _ e => visible x A hi (refines i hi e)) ?_
  intro b
  rw [universal]
  intro j hj u v e
  have h := (μ.given_eq_iff_posterior s (refines j hj)).mp (ties j hj)
  dsimp only
  rw [h u,h v,e]

end Rati.Condensation.Law
