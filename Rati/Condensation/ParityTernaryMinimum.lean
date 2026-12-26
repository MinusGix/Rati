/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTernaryMap

/-!
# A sharp lower bound on the size of an optimal parity experiment
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

open Ternary

/-- The criterion can be checked on the given experiment, without
quantifying over any of its extensions or over candidate codes. -/
theorem Experiment.best_iff_table (e : Experiment n μ x b) (hi : star.p < n.p) :
    μ.bestExcess x = optimum n ↔ ∃ i c proj, Projection n μ x b hi.le i c proj := by
  rw [e.best_eq_iff,or_iff_right hi.not_ge]
  constructor
  · rintro ⟨i,u,v,h⟩
    obtain ⟨c,proj,t,_⟩ := h.project e hi.le
    exact ⟨i,c,proj,t⟩
  rintro ⟨i,c,proj,h⟩
  exact ⟨i,_,_,h.tests⟩

/-- Up to a change of names the shared label is exactly the canonical
announcement on a local projection of the original experiment. -/
theorem Experiment.flags_iff_table (e : Experiment n μ x b) (hi : star.p ≤ n.p) :
    Flags n μ x b s ↔ ∃ i c proj, Projection n μ x b hi i c proj ∧
      ∀ w v, s w = s v ↔ win i (proj w) = win i (proj v) := by
  constructor
  · rintro ⟨i,u,v,h,cell⟩
    obtain ⟨c,proj,t,rfl,rfl⟩ := h.project e hi
    exact ⟨i,c,proj,t,cell⟩
  rintro ⟨i,c,proj,h,cell⟩
  exact ⟨i,_,_,h.tests,cell⟩

theorem Experiment.optimal_iff_table (e : Experiment n μ x b) (hi : star.p < n.p) :
    objective μ x s = optimum n ↔ ∃ i c proj, Projection n μ x b hi.le i c proj ∧
      ∀ w v, s w = s v ↔ win i (proj w) = win i (proj v) := by
  rw [e.optimal_iff_shared,Optimal,or_iff_right (fun h => hi.not_ge h.1),
    and_iff_right hi.le,e.flags_iff_table hi.le]

namespace Ternary

theorem nine : Fintype.card Space = 9 := by simp [Space,Letter]

variable {hi : star.p ≤ n.p} {i c : Bool} {proj : E → Space}
    (h : Projection n μ x b hi i c proj)
include h

theorem Projection.size : 9 ≤ Fintype.card E := by
  rw [← nine]
  exact Fintype.card_le_of_surjective proj h.push.surjective

theorem Projection.reports (j : Bool) : 3 ≤ (range (x j)).ncard := by
  have onto := (h.push.comp (marginal n hi i c j)).surjective
  let f := Function.surjInv onto
  have a (z) : (report j ∘ proj) (f z) = z := Function.surjInv_eq onto z
  have inj : Function.Injective (x j ∘ f) := by
    intro z t eq
    exact (a z).symm.trans ((h.small j eq).trans (a t))
  have k := ncard_le_ncard_of_injOn (s := univ) (t := range (x j))
    (x j ∘ f) (fun z _ => ⟨f z,rfl⟩) inj.injOn
  simpa [Letter] using k

/-- At the minimum size the original experiment itself is the table.
There are no hidden copies of cells and no extra local distinctions. -/
theorem Projection.minimal (e : Experiment n μ x b) (card : Fintype.card E = 9) :
    Function.Bijective proj ∧ ∀ j w v, x j w = x j v ↔ report j (proj w) = report j (proj v) := by
  have bij := (Fintype.bijective_iff_surjective_and_card proj).2
    ⟨h.push.surjective,card.trans nine.symm⟩
  refine ⟨bij,fun j w v => ⟨fun a => h.small j a,fun a => ?_⟩⟩
  obtain ⟨t,l,r⟩ := e.rectangle w v
  cases j
  · have k : t = v := bij.1 (Prod.ext ((h.small false l).trans a) (h.small true r))
    exact l.symm.trans (congrArg _ k)
  have k : w = t := bij.1 (Prod.ext (h.small false l).symm (a.trans (h.small true r).symm))
  exact (congrArg _ k).trans r

end Ternary

/-- The lower bound applies even if the encoder may freely split each
world, since splitting cannot create a locally visible event. -/
theorem Experiment.size (e : Experiment n μ x b) (hi : star.p < n.p)
    (hit : μ.bestExcess x = optimum n) :
    9 ≤ Fintype.card E ∧ ∀ j, 3 ≤ (range (x j)).ncard := by
  obtain ⟨_,_,_,h⟩ := (e.best_iff_table hi).mp hit
  exact ⟨h.size,h.reports⟩

end Rati.Condensation.NoisyParity.Refined
