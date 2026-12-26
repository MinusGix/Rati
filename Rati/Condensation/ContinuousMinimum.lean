/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SeedValue

/-!
# The optimum is continuous in the observable law

The base may change. A table entry can disappear, or split into
arbitrarily many hidden positions. Only the total probability of
each joint observation matters.
-/

noncomputable section
namespace Rati.Condensation
open Set Rati.Learning

variable {I E F : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype F]
  {X Y : I → Type} {μ : Law E} {ν : Law F} {π : F → E}

namespace Law

/-- Pulling a prescribed model on a refinement back to the coarser
problem leaves it admissible, with exactly the same score and targets. -/
theorem Push.best_le (push : ν.Push μ π) {x : (i : I) → E → X i} {y : (i : I) → F → Y i}
    (same : ∀ i j k, y i j = y i k ↔ x i (π j) = x i (π k)) :
    μ.bestExcess x ≤ ν.bestExcess y := by
  obtain ⟨D,inst,ρ,p,Z,a,_,h,d,eq⟩ := ν.bestExcess_attained y
  have law : ρ.Push μ (π ∘ p) := fun i => (h.mass π i).trans (push i)
  have dec : Decodes (fun i => x i ∘ (π ∘ p)) a := fun i j k e =>
    (same i (p j) (p k)).mp (d i e)
  have target : ν.joint y = μ.joint x := by
    funext A
    rw [← push.joint]
    apply ν.H_congr
    intro j k
    simp only [block_eq,Function.comp_apply,same]
  rw [← eq,target]
  exact dec.bestExcess_le law

theorem bestExcess_congr {x : (i : I) → E → X i} {y : (i : I) → E → Y i}
    (μ : Law E) (same : ∀ i j k, x i j = x i k ↔ y i j = y i k) :
    μ.bestExcess x = μ.bestExcess y :=
  le_antisymm (μ.push_id.best_le (fun i j k => (same i j k).symm)) (μ.push_id.best_le same)

omit [Fintype E] in
/-- The positive support of the image of any map, including maps with
several preimages for the same realized value. -/
theorem to_range [DecidableEq E] (ν : Law F) (e : F → E) :
    ∃ ρ : Law (Set.range e), ν.Push ρ (Set.rangeFactorization e) := by
  classical
  let q := Set.rangeFactorization e
  have h (u) : ν.mass q u = ν.p.map q u := by
    simp only [mass,ProbDist.map_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases eq : q i = u <;> simp [eq]
  refine ⟨⟨ν.p.map q,fun u => ?_⟩,h⟩
  rw [← h,ν.mass_pos_iff]
  obtain ⟨x,hx⟩ := u.property
  exact ⟨x,Subtype.ext hx⟩

end Law

namespace Seed
variable (obs : (i : I) → E → X i) (ν : Law F) (e : F → E)

/-- The optimum depends only on the weights of the realized positions.
Multiple preimages and unused positions are both permitted. -/
theorem value_map :
    value obs (ν.mass e) = ν.bestExcess (fun i => obs i ∘ e) := by
  classical
  obtain ⟨ρ,h⟩ := ν.to_range e
  let j : range e → E := Subtype.val
  have eq : ν.mass e = ρ.mass j := funext (h.mass j)
  have k := least obs ρ j Subtype.val_injective
  have low : ρ.bestExcess (fun i => obs i ∘ j) ≤ ν.bestExcess (fun i => obs i ∘ e) :=
    h.best_le (fun _ _ _ => Iff.rfl)
  rw [eq,value,k.csInf_eq]
  apply le_antisymm low
  obtain ⟨z,hz,g⟩ := k.1
  rw [← g,← eq]
  exact lower obs ν e hz

end Seed

theorem Law.Push.bestExcess (push : ν.Push μ π) (obs : (i : I) → E → X i) :
    ν.bestExcess (fun i => obs i ∘ π) = μ.bestExcess obs := by
  rw [← Seed.value_map obs ν π,show ν.mass π = μ.p from funext push,Seed.value_eq_full]

namespace Law
variable [∀ i, Fintype (X i)]

/-- One continuous function of the joint probability table works for
all positive supports and all hidden refinements of the observations. -/
theorem bestExcess_joint (μ : Law E) (x : (i : I) → E → X i) :
    μ.bestExcess x =
      Seed.value (fun i (t : (i : I) → X i) => t i) (μ.mass (fun w i => x i w)) :=
  (Seed.value_map (fun i (t : (i : I) → X i) => t i) μ (fun w i => x i w)).symm

omit [∀ i, Fintype (X i)] in
theorem bestExcess_eq_of_joint [∀ i, Finite (X i)] {x : (i : I) → E → X i} {y : (i : I) → F → X i}
    (same : ∀ t : (i : I) → X i, μ.mass (fun w i => x i w) t = ν.mass (fun w i => y i w) t) :
    μ.bestExcess x = ν.bestExcess y := by
  let _ := fun i => Fintype.ofFinite (X i)
  rw [μ.bestExcess_joint x,ν.bestExcess_joint y,funext same]

open Filter Topology in
omit [∀ i, Fintype (X i)] in
/-- Convergence of the joint observable law suffices. Even the underlying
world types, their sizes and the observations may vary along the filter. -/
theorem tendsto_bestExcess [∀ i, Finite (X i)] {P : Type*} {l : Filter P}
    {Ω : P → Type} [∀ k, Fintype (Ω k)] {ρ : (k : P) → Law (Ω k)}
    {y : (k : P) → (i : I) → Ω k → X i} {x : (i : I) → E → X i}
    (h : ∀ t : (i : I) → X i, Tendsto (fun k => (ρ k).mass (fun w i => y k i w) t)
      l (𝓝 (μ.mass (fun w i => x i w) t))) :
    Tendsto (fun k => (ρ k).bestExcess (y k)) l (𝓝 (μ.bestExcess x)) := by
  let _ := fun i => Fintype.ofFinite (X i)
  simp_rw [bestExcess_joint]
  exact ((Seed.continuous_value (fun i (t : (i : I) → X i) => t i)).tendsto _).comp
    (tendsto_pi_nhds.mpr h)

end Law

namespace Seed

/-- Read any point of the closed simplex as a positive law together
with an inclusion of its actual support. -/
theorem support {E : Type} [Fintype E] {w : E → ℝ} (h : w ∈ weights E) :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (e : F ↪ E), ρ.mass e = w := by
  classical
  obtain ⟨D,inst,ν,p,_,_,hp⟩ := Weighted.restrict h
  obtain ⟨ρ,r⟩ := ν.to_range p
  exact ⟨range p,inferInstance,ρ,⟨Subtype.val,Subtype.val_injective⟩,
    (funext (r.mass (Subtype.val : range p → E))).symm.trans (funext hp)⟩

end Seed

end Rati.Condensation
