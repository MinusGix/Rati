/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskContinuity

/-!
# Small private atoms approximate the unrestricted finite minimum

The input support, the two private alphabets and all three laws may
vary together. No exact divisibility of the masks is required.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

open Filter Topology
variable {E D F X J A : Type} [Fintype E] [Fintype D] [Fintype F] [Fintype J]
  {μ : Law D} {ν : Law F} {p : D → E} {q : F → E}
  {x : Bool → E → X} {loss : J → X × X → A → ℝ} {v : ℝ} {t : J → ℝ}

/-- One upper bound on individual atom probabilities works on every
source on the fixed alphabet. There is no lower bound on source masses. -/
theorem small_atoms (x : Bool → E → X) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {D F U V : Type} [Fintype D] [Fintype F] [Fintype U] [Fintype V]
      {μ : Law D} {ν : Law F} {p : D → E} {q : F → E} (α : Law U) (β : Law V),
      dist (μ.mass p) (ν.mass q) < δ → (∀ u, α.p u < δ) → (∀ u, β.p u < δ) →
      (ν.prod (α.prod β)).bestExcess (masked (fun i => x i ∘ q)) <
        value μ (fun i => x i ∘ p) + ε := by
  obtain ⟨δ,b,r⟩ := uniform_round x (fun (_ : Empty) _ (_ : Unit) => 0) pos
  refine ⟨δ,b,?_⟩
  intro D F U V _ _ _ _ μ ν p q α β d a h
  obtain ⟨c,f,g,dec,lt,_⟩ := r α β d a h (attained _ _)
  exact (best_le (x := masked (fun i => x i ∘ q)) (ν.prod (α.prod β)).push_id dec).trans_lt lt

/-- Convergence of the original report table and diminishing largest
private atoms suffice. The two masks are independent, with no constraint
on relative sizes or on the number of distinct mask weights. -/
theorem tendsto_masked [Finite X] {P : Type*} {l : Filter P}
    {Ω U V : P → Type} [∀ k, Fintype (Ω k)] [∀ k, Fintype (U k)] [∀ k, Fintype (V k)]
    {ρ : (k : P) → Law (Ω k)} {z : (k : P) → Bool → Ω k → X} {y : Bool → D → X}
    (h : ∀ a, Tendsto (fun k => (ρ k).mass (reports (z k)) a) l (𝓝 (μ.mass (reports y) a)))
    {α : (k : P) → Law (U k)} {β : (k : P) → Law (V k)}
    (small : ∀ δ > (0 : ℝ), ∀ᶠ k in l, (∀ u, (α k).p u < δ) ∧ (∀ u, (β k).p u < δ)) :
    Tendsto (fun k => ((ρ k).prod ((α k).prod (β k))).bestExcess (masked (z k))) l
      (𝓝 (value μ y)) := by
  let := Fintype.ofFinite X
  have table : Tendsto (fun k => (ρ k).mass (reports (z k))) l (𝓝 (μ.mass (reports y))) :=
    tendsto_pi_nhds.mpr h
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨δ,b,r⟩ := small_atoms (coordinate (X := X)) pos
  filter_upwards [small δ b,Metric.tendsto_nhds.mp table δ b,
    Metric.tendsto_nhds.mp (tendsto_value h) ε pos] with k a d t
  rw [dist_comm] at d
  have hi := r (α k) (β k) d a.1 a.2
  rw [coordinate_reports,coordinate_reports] at hi
  rw [Real.dist_eq,abs_lt] at t ⊢
  constructor <;> linarith only [hi,t.1,le_masked (ρ k) (z k) (α k) (β k)]

theorem diffuse (μ : Law D) (y : Bool → D → X)
    {P : Type*} {l : Filter P} {U V : P → Type} [∀ k, Fintype (U k)] [∀ k, Fintype (V k)]
    {α : (k : P) → Law (U k)} {β : (k : P) → Law (V k)}
    (small : ∀ δ > (0 : ℝ), ∀ᶠ k in l, (∀ u, (α k).p u < δ) ∧ (∀ u, (β k).p u < δ)) :
    Tendsto (fun k => (μ.prod ((α k).prod (β k))).bestExcess (masked y)) l (𝓝 (value μ y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨δ,b,r⟩ := small_atoms y pos
  filter_upwards [small δ b] with k a
  have hi := r (μ := μ) (ν := μ) (p := id) (q := id) (α k) (β k)
    (by simpa) a.1 a.2
  simp only [Function.comp_id] at hi
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_masked _ _ _ _))]
  linarith only [hi]

end Rati.Condensation.TwoReader.Private
