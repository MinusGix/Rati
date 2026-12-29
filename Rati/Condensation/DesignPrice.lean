/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.RepeatedStates
import Rati.Condensation.HistogramRate

/-!
# Pricing a reference experiment on the closed simplex

The value only uses the supported states of the specified law.
Any representation by a positive law on a finite space gives
the same answer, even with repeated states.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment
variable {E F D X : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {p : F → E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v t : ℝ}

variable {G : Type} [Fintype G]

omit [Fintype E] in
theorem support_map (κ : Law G) (e : G ↪ E) (a : ν.mass p = κ.mass e) :
    ∃ u : F → G, ν.Push κ u ∧ e ∘ u = p := by
  have pos (w : F) : ∃ i, e i = p w := by
    rw [← κ.mass_pos_iff,← a]
    exact ν.mass_pos p w
  choose u eq using pos
  refine ⟨u,fun i => ?_,funext eq⟩
  rw [← κ.push_id i,show κ.mass id i = κ.mass e (e i) from
    mass_congr (fun _ => e.injective.eq_iff.symm),← a]
  exact mass_congr fun w => by rw [← eq w,e.injective.eq_iff]

variable [Nonempty D]

theorem design_value (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) (P : ProbDist E ℝ) :
    ∃ c : ℝ, ∀ {F : Type} [Fintype F] (ν : Law F) (p : F → E), ν.mass p = P.prob →
      c = minimumPrice ν (fun i => x i ∘ p) (onStates K p) t := by
  obtain ⟨G,_,κ,e,a⟩ := realize P
  refine ⟨minimumPrice κ (fun i => x i ∘ e) (onStates K e) t,?_⟩
  intro F _ ν p j
  obtain ⟨u,l,rfl⟩ := support_map κ e (j.trans a.symm)
  exact (price_repeated (fun i => x i ∘ e) (onStates K e) l t).symm

def designPrice (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) (P : ProbDist E ℝ) : ℝ :=
  Classical.choose (design_value x K t P)

theorem design_mass (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (ν : Law F) (p : F → E) {P : ProbDist E ℝ} (a : ν.mass p = P.prob) :
    designPrice x K t P = minimumPrice ν (fun i => x i ∘ p) (onStates K p) t :=
  Classical.choose_spec (design_value x K t P) ν p a

theorem design_positive (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) (μ : Law E) :
    designPrice x K t μ.p = minimumPrice μ x K t := design_mass x K t μ id (funext μ.push_id)

theorem design_empirical (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    {n : ℕ} [NeZero n] (w : Sample E n) :
    designPrice x K t (Law.empirical w) =
      minimumPrice (position n) (fun i => x i ∘ w) (onStates K w) t := by
  classical
  apply design_mass
  funext b
  simp [Law.empirical,Law.mass,position,ProbDist.map_apply]

end Rati.Condensation.TwoReader.Histogram
