/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRefinedSolution

/-!
# Which refined experiments attain the unrestricted value?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

/-- Having the right two event probabilities on one bit value. -/
def Fits (n : Noise) (μ : Law E) (x : Bool → E → X) (b : E → Bool × Bool) :=
  ∃ i u v, Tests n μ x b i u v

variable {D : Type} [Fintype D] {ρ : Law D} {q : D → E}

private theorem extract {f : D → Bool} {i : Bool}
    (p : ρ.Push μ q) (r : Function.FactorsThrough f (x i ∘ q)) :
    ∃ u : E → Bool, Function.FactorsThrough u (x i) ∧
      markRate ρ (b ∘ q) i f = markRate μ b i u := by
  let u := Function.extend (x i ∘ q) f (fun _ => false) ∘ x i
  have eq : u ∘ q = f := r.extend_comp _
  refine ⟨u,fun _ _ e => congrArg (Function.extend (x i ∘ q) f (fun _ => false)) e,?_⟩
  rw [← eq]
  funext j
  exact congrArg (2 * ·) (p.mass (fun w => (Words.read i (b w),u w)) (j,true))

/-- Hidden splitting of a world cannot create a missing local event. -/
theorem Fits.descend (p : ρ.Push μ q)
    (h : Fits n ρ (fun i => x i ∘ q) (b ∘ q)) : Fits n μ x b := by
  obtain ⟨i,f,g,l,r,aligned⟩ := h
  obtain ⟨u,a,eq⟩ := extract (b := b) p l
  obtain ⟨v,c,hv⟩ := extract (b := b) p r
  exact ⟨i,u,v,a,c,by rwa [eq,hv] at aligned⟩

namespace Experiment
variable (e : Experiment n μ x b)
include e

/-- Minimum over all finite extensions and decodable records on this
particular experiment. -/
theorem best_lower : optimum n ≤ μ.bestExcess x := by
  obtain ⟨_,_,_,_,_,_,_,p,d,eq⟩ := minimum μ x
  exact ((e.pull p).lower d).trans_eq eq

/-- The criterion produces a deterministic realization, with at most
three different announcements and no extra randomness. -/
theorem realize (ok : n.p ≤ star.p ∨ Fits n μ x b) :
    ∃ s : E → Bool × Bool, worst μ x (raw x s) = optimum n := by
  rcases le_or_gt n.p star.p with lo|hi
  · refine ⟨fun w => (gate true (b w),false),?_⟩
    rw [raw_worst,e.optimal_iff_shared]
    exact Or.inl ⟨lo,true,by simp⟩
  obtain ⟨i,u,v,k⟩ := ok.resolve_left hi.not_ge
  refine ⟨announce u v,?_⟩
  rw [raw_worst,e.optimal_iff_shared]
  exact Or.inr ⟨hi.le,i,u,v,k,fun _ _ => Iff.rfl⟩

/-- Exact criterion on the actual observations, including cases
with different numbers of reports of the two bit values. -/
theorem best_eq_iff :
    μ.bestExcess x = optimum n ↔ n.p ≤ star.p ∨ Fits n μ x b := by
  constructor
  · intro eq
    obtain ⟨_,_,_,_,_,_,_,p,d,hit⟩ := minimum μ x
    rcases (((e.pull p).optimal_iff d).mp (hit.trans eq)).1 with
      ⟨lo,_⟩|⟨_,i,u,v,k,_⟩
    · exact Or.inl lo
    exact Or.inr (Fits.descend p ⟨i,u,v,k⟩)
  intro ok
  obtain ⟨s,cost⟩ := e.realize ok
  exact le_antisymm ((best_le (x := x) μ.push_id (raw_decodes x s)).trans_eq cost) e.best_lower

theorem strict_of_missing (hi : star.p < n.p) (missing : ¬ Fits n μ x b) :
    optimum n < μ.bestExcess x :=
  e.best_lower.lt_of_ne fun eq => missing ((e.best_eq_iff.mp eq.symm).resolve_left hi.not_ge)

end Experiment

end Rati.Condensation.NoisyParity.Refined
