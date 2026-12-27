/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LocalCharge
import Rati.Condensation.LocalObservation
import Rati.Condensation.ExactViews
import Rati.Condensation.ExperimentPrice

/-!
# The decoded experiment and the cost of the entire message
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {d : Draw (RowData F E n)}

open Record TwoReader TwoReader.Experiment

theorem PublishedRows.exact [Fintype D] (h : PublishedRows w P μ t r d) (a : Mixture w P μ) :
    h.push.ExactViews Sigma.fst (word n t ∘ hidden d) (a.push.observe (t ∘ Sigma.fst)) r := by
  have e {k : ℕ} {j : Fin k → Fin n} (p : Function.Injective j) (b : k ≤ r) :
      (h.push.select p).observe (view j ∘ word n t ∘ hidden d) =
        (a.push.observe (t ∘ Sigma.fst)).power k := by
    rw [← a.push.observe_word (t ∘ Sigma.fst)]
    exact SameLaw.observe ((h.tuple p b).map (fun l => (l.2,word k t l.1))) _ _
  refine ⟨h.read,fun _ _ p b => e p b,fun _ _ p b => ?_⟩
  rw [← e p b]
  exact h.recover p b

theorem PublishedRows.cost {X : Type} (h : PublishedRows w P μ t r d) (b : 1 ≤ r)
    (x : Bool → E → X) (a : Mixture w P μ) {I : ℝ} (c : ∀ i, klDiv (P i).p μ.p = I) :
    objective (law d) (fun i => words n x i ∘ state d) Sigma.fst ≤
      n * price x a.push Sigma.fst + (d.cost - n * I + 2 * listCost (Fintype.card F) n r) := by
  refine word_bound x a.push Sigma.fst h.push Sigma.fst (list_nonneg _ _ _) ?_
    (fun i => h.private_word b (x i))
  rw [tag_entropy,a.constant_information c,add_sub_cancel]

end Rati.Condensation.Law.Marginal
