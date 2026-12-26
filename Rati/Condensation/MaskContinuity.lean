/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskUniform
import Rati.Condensation.MaskValue

/-!
# The private optimum is uniformly continuous in the observable law
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

open Filter Topology
variable {E D F X J A : Type} [Fintype E] [Fintype D] [Fintype F] [Fintype J]
  {μ : Law D} {ν : Law F} {p : D → E} {q : F → E}
  {x : Bool → E → X} {loss : J → X × X → A → ℝ} {v : ℝ} {t : J → ℝ}

theorem value_of_joint [Finite X] {y : Bool → D → X} {z : Bool → F → X}
    (same : μ.mass (reports y) = ν.mass (reports z)) : value μ y = value ν z := by
  apply congrArg sInf
  exact Set.ext fun v => meets_of_joint (v := v) (t := 0)
    (loss := fun (_ : Empty) _ (_ : Unit) => 0) same

/-- Uniform over all support patterns and laws on any number of hidden
worlds. Only the original alphabet and observations are fixed. -/
theorem uniform_value (x : Bool → E → X) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {D F : Type} [Fintype D] [Fintype F] {μ : Law D} {ν : Law F}
      {p : D → E} {q : F → E}, dist (μ.mass p) (ν.mass q) < δ →
      dist (value μ (fun i => x i ∘ p)) (value ν (fun i => x i ∘ q)) < ε := by
  obtain ⟨δ,b,r⟩ := uniform_meets x (fun (_ : Empty) _ (_ : Unit) => 0) (half_pos pos)
  have le {D F : Type} [Fintype D] [Fintype F] {μ : Law D} {ν : Law F}
      {p : D → E} {q : F → E} (d : dist (μ.mass p) (ν.mass q) < δ) :
      value ν (fun i => x i ∘ q) ≤ value μ (fun i => x i ∘ p) + ε / 2 := by
    obtain ⟨y,h,_⟩ := r d (attained _ _)
    rw [show y = 0 by funext j; cases j] at h
    exact (least _ _).2 h
  refine ⟨δ,b,?_⟩
  intro D F _ _ μ ν p q d
  rw [Real.dist_eq,abs_lt]
  have f := le d
  rw [dist_comm] at d
  constructor <;> linarith only [f,le d,pos]

theorem tendsto_value [Finite X] {P : Type*} {l : Filter P}
    {Ω : P → Type} [∀ k, Fintype (Ω k)] {ρ : (k : P) → Law (Ω k)}
    {z : (k : P) → Bool → Ω k → X} {y : Bool → D → X}
    (h : ∀ a, Tendsto (fun k => (ρ k).mass (reports (z k)) a) l (𝓝 (μ.mass (reports y) a))) :
    Tendsto (fun k => value (ρ k) (z k)) l (𝓝 (value μ y)) := by
  let := Fintype.ofFinite X
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨δ,b,r⟩ := uniform_value (coordinate (X := X)) pos
  have a : Tendsto (fun k => (ρ k).mass (reports (z k))) l (𝓝 (μ.mass (reports y))) :=
    tendsto_pi_nhds.mpr h
  filter_upwards [Metric.tendsto_nhds.mp a δ b] with k u
  simpa only [coordinate_reports] using r u

end Rati.Condensation.TwoReader.Private
