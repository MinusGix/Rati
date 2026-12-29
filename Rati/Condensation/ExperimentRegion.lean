/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BudgetTables
import Rati.Condensation.ExperimentCode

/-!
# The closed cost and simulation error region for a finite target

One fixed compact set of tables suffices at every cost and
tolerance. Zero entries and entire unused columns are allowed.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Comparison

variable {E X D : Type} [Fintype E] [Fintype D] (μ : Law E) (x : Bool → E → X)
    (K : Channel E D ℝ)

/-- The asymptotic region, stated using one draw. -/
def Region (v a : ℝ) : Prop :=
  ∃ (F B : Type) (_ : Fintype F) (_ : Fintype B) (ν : Law F)
      (p : F → E) (q : F → B) (h : ν.Push μ p),
    price x h q ≤ v ∧ (h.observe q).Simulates K a

variable {μ x K} {v a b : ℝ}

theorem region_zero : Region μ x K v 0 ↔ Dominated μ x K v := by
  simp only [Region,Dominated,Channel.simulates_zero]

theorem Region.mono {w c : ℝ} (u : Region μ x K v a) (e : v ≤ w) (f : a ≤ c) :
    Region μ x K w c := by
  obtain ⟨F,B,i,j,ν,p,q,h,g,G,l⟩ := u
  exact ⟨F,B,i,j,ν,p,q,h,g.trans e,G,fun y => (l y).trans f⟩

theorem Region.nonneg (r : Region μ x K v a) : 0 ≤ v ∧ 0 ≤ a := by
  obtain ⟨_,_,_,_,ν,p,q,h,f,G,t⟩ := r
  exact ⟨(price_nonneg x h q).trans f,(tvDist_nonneg _ _).trans (t (Classical.choice μ.nonempty))⟩

theorem budgets_uniform : (fun _ => v) ∈ Budgets μ x K a ↔ Region μ x K v a := by
  simp only [budgets_design,costs_le,Region]

theorem table_price (x : Bool → E → X) {F L : Type} [Fintype F] [Fintype L] {ν : Law F}
    {w : E × L → ℝ} {e : F → E × L} (h : ν.Push μ (Prod.fst ∘ e))
    (m : ∀ i, ν.mass e i = w i) :
    tableRates μ x id w = price x h (Prod.snd ∘ e) := by
  rw [price_rates]
  simp only [tableRates,Weighted.entropy_eq m,given]
  rfl

variable [Nonempty D]

/-- A concrete feasibility problem with a fixed number of real variables. -/
theorem region_tables :
    Region μ x K v a ↔
      ∃ t : Tables μ D, tableRates μ x id t.val ≤ v ∧ (signal t).deficiency K ≤ a := by
  simp only [← budgets_uniform,budgets_tables,tableCosts_le]

/-- Closed jointly in the budget and the error. The message
alphabets in any approximating sequence may grow without bound. -/
theorem region_closed (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :
    IsClosed {z : ℝ × ℝ | Region μ x K z.1 z.2} := by
  let : CompactSpace (Tables μ D) := isCompact_iff_compactSpace.mp (Weighted.compact _ _)
  have e := continuous_table_error μ K
  have c : IsClosed {w : (ℝ × ℝ) × Tables μ D |
      tableRates μ x id w.2.val ≤ w.1.1 ∧ (signal w.2).deficiency K ≤ w.1.2} :=
    (isClosed_le ((continuous_tableRates μ x id).comp
      (continuous_subtype_val.comp continuous_snd)) continuous_fst.fst).inter
      (isClosed_le (e.comp continuous_snd) continuous_fst.snd)
  convert isClosedMap_fst_of_compactSpace _ c using 1
  ext z
  simp only [mem_ofPred_eq,region_tables,mem_image,Prod.exists,exists_and_right,exists_eq_right]

omit [Nonempty D] in
/-- At positive tolerance use the actual output of the simulator.
With this common output alphabet the same error works both ways. -/
theorem Region.via (r : Region μ x K v a) :
    ∃ L : Channel E D ℝ, Dominated μ x L v ∧ L.Simulates K a ∧ K.Simulates L a := by
  classical
  obtain ⟨F,B,i,j,ν,p,q,h,c,G,u⟩ := r
  refine ⟨G.comp (h.observe q),⟨F,B,i,j,ν,p,q,h,c,G,rfl⟩,
    ⟨Channel.id,by rw [Channel.id_comp]; exact u⟩,Channel.id,fun i => ?_⟩
  rw [Channel.id_comp,tvDist_symm]
  exact u i

end Rati.Condensation.TwoReader.Experiment
