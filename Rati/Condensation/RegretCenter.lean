/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.RegretPrice

/-!
# Exact cost and uniqueness of the optimum for unknown weights

The excess above each coalition's own attainable minimum
is the ordinary rate of the augmented reports. Every budget
minimizing the worst regret must have these three increments.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F G X D : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {x : Bool → E → X} {K : Channel E D ℝ} {P : ProbDist E ℝ}
    {ν : Law F} {ρ : Law G} {p : F → E} {u : G → F} {d : G → D}
    {r : Option Bool → ℝ} {t v : ℝ}

variable [Nonempty D]

omit [Nonempty D] in
theorem profiles_mono (a : r ∈ profiles x K t P) {s : Option Bool → ℝ} (l : r ≤ s) :
    s ∈ profiles x K t P := fun ν p e => budgets_mono (a ν p e) l

theorem regret_cap (x : Bool → E → X) (K : Channel E D ℝ) (P : ProbDist E ℝ) (v : ℝ) :
    floorPrice x K 0 P + (fun _ => v) ∈ profiles x K 0 P ↔ regretPrice x K P ≤ v := by
  obtain ⟨A,_,τ,z,e⟩ := realize P
  obtain ⟨B,_,ξ,u,d,h,k⟩ := τ.realize_channel (onStates K z)
  rw [profiles_mass x K 0 τ z e,floor_mass x h e k,regret_mass x h e k,← k]
  exact disclosure_center _ h d

def regretProfile (x : Bool → E → X) (K : Channel E D ℝ) (P : ProbDist E ℝ) :=
  floorPrice x K 0 P + fun _ => regretPrice x K P

theorem regret_feasible (x : Bool → E → X) (K : Channel E D ℝ) (P : ProbDist E ℝ) :
    regretProfile x K P ∈ profiles x K 0 P :=
  (regret_cap _ _ _ _).mpr le_rfl

theorem regret_minimum (x : Bool → E → X) (K : Channel E D ℝ) (P : ProbDist E ℝ) (v : ℝ) :
    (∃ r ∈ profiles x K 0 P, RegretAtMost x K 0 P r v) ↔ regretPrice x K P ≤ v := by
  rw [← regret_cap]
  constructor
  · rintro ⟨r,b,l⟩
    exact profiles_mono b ((regret_iff le_rfl).mp l)
  exact fun b => ⟨_,b,(regret_iff le_rfl).mpr le_rfl⟩

theorem regret_unique (a : r ∈ profiles x K 0 P) :
    RegretAtMost x K 0 P r (regretPrice x K P) ↔ r = regretProfile x K P := by
  rw [regret_iff le_rfl,regretProfile]
  refine ⟨fun l => ?_,fun e => e.le⟩
  obtain ⟨A,_,τ,z,e⟩ := realize P
  obtain ⟨B,_,ξ,u,d,h,k⟩ := τ.realize_channel (onStates K z)
  rw [profiles_mass x K 0 τ z e,← k] at a
  rw [floor_mass x h e k,regret_mass x h e k] at l ⊢
  exact disclosure_tied h d a l

theorem regret_zero_iff (x : Bool → E → X) (K : Channel E D ℝ) (P : ProbDist E ℝ) :
    regretPrice x K P = 0 ↔ ∃ r ∈ profiles x K 0 P,
      ∀ w : ProbDist (Option Bool) ℝ, w.expect r = weightedRate x K 0 w P := by
  have h : 0 ≤ regretPrice x K P := (rate_bounds _ _).1
  rw [show regretPrice x K P = 0 ↔ regretPrice x K P ≤ 0 from
    ⟨fun e => e.le,fun l => l.antisymm h⟩,← regret_minimum]
  simp only [RegretAtMost,add_zero]
  refine ⟨?_,fun ⟨r,a,b⟩ => ⟨r,a,fun w => (b w).le⟩⟩
  rintro ⟨r,a,b⟩
  exact ⟨r,a,fun w => (b w).antisymm ((least_rate x K le_rfl w P).2 ⟨r,a,rfl⟩)⟩

theorem regret_witness (a : r ∈ profiles x K 0 P) :
    ∃ i, regretProfile x K P i ≤ r i := by
  by_contra! b
  have e := (regret_unique a).mp ((regret_iff le_rfl).mpr fun i => (b i).le)
  exact (b none).ne (congrFun e none)

end Rati.Condensation.TwoReader.Histogram
