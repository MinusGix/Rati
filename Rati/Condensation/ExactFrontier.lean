/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactRegion
import Rati.Condensation.ExperimentFloor
import Rati.Condensation.ExactSilence

/-!
# Both boundaries of the price and error region are attained

At a fixed budget, the least one-way simulation error is also
the distance to an exactly realizable channel on the same output
alphabet, using worst-row total variation. At a fixed tolerance
the least price is approached with no increase in error.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v a : ℝ}

theorem exact_blank :
    ExactAt μ x (blank E) v ↔ singleRate μ x ≤ v := by
  rw [exact_iff_dominated,← region_zero]
  refine ⟨floor_le,fun b => ?_⟩
  obtain ⟨F,i,ν,p,q,h,o⟩ := floor_attained μ x
  exact ⟨F,Labels E,i,inferInstance,ν,p,q,h,o.trans_le b,
    Channel.simulates_zero.mpr (dominates_blank _)⟩

variable (μ x K) in
/-- Used for budgets at least the unrestricted single-letter rate. -/
def minimumError (v : ℝ) := sInf {a | Region μ x K v a}

variable (μ x K) in
/-- Used for nonnegative error budgets. -/
def minimumPrice (a : ℝ) := sInf {v | Region μ x K v a}

variable [Nonempty D]

theorem least_error (K : Channel E D ℝ) (b : singleRate μ x ≤ v) :
    IsLeast {a | Region μ x K v a} (minimumError μ x K v) := by
  have c : IsClosed {a | Region μ x K v a} :=
    (region_closed μ x K).preimage (show Continuous fun a : ℝ => (v,a) by fun_prop)
  exact c.isLeast_csInf ⟨1,region_one.mpr b⟩ ⟨0,fun _ h => (Region.nonneg h).2⟩

theorem least_price (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (b : 0 ≤ a) :
    IsLeast {v | Region μ x K v a} (minimumPrice μ x K a) := by
  classical
  have c : IsClosed {v | Region μ x K v a} :=
    (region_closed μ x K).preimage (show Continuous fun v : ℝ => (v,a) by fun_prop)
  have d : (μ.push_id.observe id).BlackwellDominates K := by
    rw [observe_state]
    exact ⟨K,Channel.comp_id K⟩
  have u : Region μ x K (price x μ.push_id id) 0 :=
    region_zero.mpr ⟨E,E,inferInstance,inferInstance,μ,id,id,μ.push_id,le_rfl,d⟩
  exact c.isLeast_csInf ⟨_,u.mono le_rfl b⟩ ⟨_,fun _ h => floor_le h⟩

theorem price_iff_error (b : singleRate μ x ≤ v) (c : 0 ≤ a) :
    minimumPrice μ x K a ≤ v ↔ minimumError μ x K v ≤ a := by
  have p := least_price μ x K c
  have e := least_error K b
  exact ⟨fun h => e.2 (Region.mono p.1 h le_rfl),fun h => p.2 (Region.mono e.1 le_rfl h)⟩

theorem price_exact :
    minimumPrice μ x K 0 ≤ v ↔ ExactAt μ x K v := by
  have p := least_price μ x K (le_refl 0)
  rw [exact_iff_dominated,← region_zero]
  exact ⟨fun b => Region.mono p.1 b le_rfl,fun b => p.2 b⟩

theorem closest (K : Channel E D ℝ) (b : singleRate μ x ≤ v) :
    ∃ L : Channel E D ℝ, ExactAt μ x L v ∧
      (∀ z, tvDist (K z) (L z) ≤ minimumError μ x K v) ∧
      L.deficiency K = minimumError μ x K v := by
  classical
  have : Nonempty E := μ.nonempty
  have l := least_error K b
  obtain ⟨L,e,g⟩ := Region.realize l.1
  refine ⟨L,e,g,le_antisymm (Channel.simulates_iff_deficiency.mp
    ⟨Channel.id,fun i => by rw [Channel.id_comp]; exact g i⟩) ?_⟩
  obtain ⟨F,B,i,j,ν,p,q,h,r,c⟩ := exact_iff_dominated.mp e
  have t := (Channel.simulates_zero.mpr c).trans (Channel.best_simulation L K).1
  rw [zero_add] at t
  exact l.2 ⟨F,B,i,j,ν,p,q,h,r,t⟩

end Rati.Condensation.TwoReader.Experiment
