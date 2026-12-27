/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LocalSignal
import Rati.Condensation.Correspondence
import Rati.Condensation.RefinementGain

/-!
# Replaying an extension given a matching observation

Start with any other realization of the shared variable and
sample a fresh completion. The conditional entropy of every
statistic of the completion is unchanged even when conditioning
on the entire starting point.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Function

variable {E F U A B : Type} [Fintype E] [Fintype F] [Fintype U]
    {μ : Law E} {ν : Law F} {t : E → A} {s : F → A}

theorem seed_given (μ : Law E) (κ : Law U) {a : E × U → B}
    (h : FactorsThrough a (Prod.map t id)) :
    (μ.prod κ).given a Prod.fst = (μ.prod κ).given a (t ∘ Prod.fst) := by
  have e : (μ.prod κ).given (Prod.map t id) (t ∘ Prod.fst) =
      (μ.prod κ).given (Prod.map t id) Prod.fst := by
    refine (μ.given_with_tag t t κ).trans ((congrArg (· + κ.H id) ?_).trans
      (μ.given_with_tag t id κ).symm)
    exact ((μ.given_zero_iff t t).mpr (fun _ _ z => z)).trans
      ((μ.given_zero_iff t id).mpr (fun _ _ z => congrArg t z)).symm
  have r : FactorsThrough (t ∘ Prod.fst (β := U)) Prod.fst :=
    fun _ _ w => congrArg t w
  have k := (μ.prod κ).given_gap h r
  rw [e,sub_self,sub_nonpos] at k
  exact le_antisymm ((μ.prod κ).given_le a r) k

theorem SameLaw.replay (h : μ.SameLaw t ν s) :
    ∃ (U : Type) (_ : Fintype U) (κ : Law U) (d : E × U → F),
      (μ.prod κ).Push ν d ∧ (∀ w, s (d w) = t w.1) ∧
      ∀ {Y : Type} (q : F → Y), (μ.prod κ).given (q ∘ d) Prod.fst = ν.given q s := by
  obtain ⟨U,i,κ,d,p,e,f⟩ := h.independent_seed
  refine ⟨U,i,κ,d,p,e,?_⟩
  intro Y q
  have a : FactorsThrough (q ∘ d) (Prod.map t id) := fun _ _ l => congrArg q (f l)
  rw [seed_given μ κ a,← show s ∘ d = t ∘ Prod.fst from funext e,p.given]

end Rati.Condensation.Law
