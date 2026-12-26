/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskTable

/-!
# Uniform stability of the finite decision region
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E D F X J A : Type} [Fintype E] [Fintype D] [Fintype F] [Fintype J]
  {μ : Law D} {ν : Law F} {p : D → E} {q : F → E}
  {x : Bool → E → X} {loss : J → X × X → A → ℝ} {v : ℝ} {t : J → ℝ}

abbrev Domain (E J : Type) [Fintype E] [Fintype J] :=
  Seed.weights E ×ˢ (Seed.weights (Key J) ×ˢ Seed.weights (Key J))

/-- One tolerance suffices simultaneously for every possible source,
mask pair, plan, budget and loss target on these finite alphabets. -/
theorem uniform_profiles [Finite A] (x : Bool → E → X) (loss : J → X × X → A → ℝ)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ a ∈ Domain E J, ∀ b ∈ Domain E J, dist a b < δ →
      ∀ c : Plan E J A, dist (profile a.1 x loss c a.2) (profile b.1 x loss c b.2) < ε := by
  classical
  let := Fintype.ofFinite A
  let h (z : Parameters E J) (c : Plan E J A) := profile z.1 x loss c z.2
  have cont : Continuous h := continuous_pi (continuous_profile x loss)
  have compact : IsCompact (Domain E J) :=
    (Seed.weights_compact _).prod ((Seed.weights_compact _).prod (Seed.weights_compact _))
  obtain ⟨δ,b,r⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous cont.continuousOn) ε pos
  exact ⟨δ,b,fun _ ha _ hb d => (dist_pi_lt_iff pos).mp (r _ ha _ hb d)⟩

/-- With freely chosen private masks, a perturbation of the source
only needs a small increase in the budget and small changes in the
test results. The world types may differ. -/
theorem uniform_meets [Finite A] (x : Bool → E → X) (loss : J → X × X → A → ℝ)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {D F : Type} [Fintype D] [Fintype F] {μ : Law D} {ν : Law F}
      {p : D → E} {q : F → E} {v : ℝ} {t : J → ℝ},
      dist (μ.mass p) (ν.mass q) < δ → Meets μ (fun i => x i ∘ p) loss v t →
      ∃ y, Meets ν (fun i => x i ∘ q) loss (v + ε) y ∧ dist y t < ε := by
  obtain ⟨δ,b,r⟩ := uniform_profiles x loss pos
  refine ⟨δ,b,?_⟩
  intro D F _ _ μ ν p q v t d ok
  obtain ⟨w,l,h⟩ := meets_at.mp ok
  obtain ⟨c,z,m,k⟩ := mem_iUnion.mp h
  have a := r (ν.mass q,z) ⟨Seed.in_weights _ _,m⟩ (μ.mass p,z) ⟨Seed.in_weights _ _,m⟩
    (by rw [Prod.dist_eq,max_lt_iff]; exact ⟨by rwa [dist_comm],by simpa⟩) c
  change dist (profile (ν.mass q) x loss c z) (profile (μ.mass p) x loss c z) < ε at a
  rw [k,Prod.dist_eq,max_lt_iff,Real.dist_eq] at a
  refine ⟨_,meets_at.mpr ⟨_,?_,mem_iUnion.mpr ⟨c,z,m,rfl⟩⟩,a.2⟩
  change (profile (ν.mass q) x loss c z).1 ≤ v + ε
  linarith only [(abs_lt.mp a.1).2,l]

/-- Approximate *any* feasible decision profile using two prescribed
independent sources of randomness with sufficiently small atoms.
The same tolerance also allows the source table to move. The shared
label uses only the public table cell and one local bin per mask. -/
theorem uniform_round [Finite A] (x : Bool → E → X) (loss : J → X × X → A → ℝ)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {D F U V : Type} [Fintype D] [Fintype F] [Fintype U] [Fintype V]
      {μ : Law D} {ν : Law F} {p : D → E} {q : F → E} {v : ℝ} {t : J → ℝ}
      (α : Law U) (β : Law V), dist (μ.mass p) (ν.mass q) < δ →
      (∀ u, α.p u < δ) → (∀ u, β.p u < δ) →
      Meets μ (fun i => x i ∘ p) loss v t →
      ∃ (c : Plan E J A) (f : U → Key J) (g : V → Key J),
        let s := c ∘ bin q f g
        let y := masked (U := U) (V := V) (fun i => x i ∘ q)
        let ρ := ν.prod (α.prod β)
        Decodes y (raw y s) ∧ worst ρ y (raw y s) < v + ε ∧
        ∀ j, |ρ.p.expect (fun z => loss j (reports x (q z.1)) (s z).1) - t j| < ε := by
  obtain ⟨δ,b,r⟩ := uniform_profiles x loss pos
  refine ⟨δ,b,?_⟩
  intro D F U V _ _ _ _ μ ν p q v t α β d l h ok
  obtain ⟨w,le,m⟩ := meets_at.mp ok
  obtain ⟨c,z,⟨h₁,h₂⟩,k⟩ := mem_iUnion.mp m
  obtain ⟨f,hf⟩ := sample h₁ α l
  obtain ⟨g,hg⟩ := sample h₂ β h
  have a := r (ν.mass q,α.mass f,β.mass g)
    ⟨Seed.in_weights _ _,Seed.in_weights _ _,Seed.in_weights _ _⟩
    (μ.mass p,z) ⟨Seed.in_weights _ _,h₁,h₂⟩ (by
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨by rwa [dist_comm],by rw [Prod.dist_eq]; exact max_lt hf hg⟩) c
  change dist (profile (ν.mass q) x loss c (α.mass f,β.mass g))
    (profile (μ.mass p) x loss c z) < ε at a
  rw [k,Prod.dist_eq,max_lt_iff,Real.dist_eq] at a
  obtain ⟨price,test⟩ := bin_profile ν q x loss α β f g c
  refine ⟨c,f,g,raw_decodes _ _,?_,fun j => ?_⟩
  · rw [raw_worst]
    exact price.trans_lt (by linarith only [(abs_lt.mp a.1).2,le])
  rw [test]
  exact (Real.dist_eq _ _).symm.trans_lt ((dist_pi_lt_iff pos).mp a.2 j)

end Rati.Condensation.TwoReader.Private
