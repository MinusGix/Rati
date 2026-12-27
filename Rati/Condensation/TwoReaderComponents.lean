/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SharedPart
import Rati.Condensation.TwoReaderMinimum

/-!
# Split shared labels along the components of the conditional support
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Function

variable {E S T X : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) (s : E → S)
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}

theorem component_costs :
    let t := sharedPart x Finset.univ s
    let c := sharedCosts μ x s
    sharedCosts μ x t = (c.1,c.2.1,c.2.2 - (μ.H t - μ.H s)) := by
  simp only [sharedCosts,μ.given_sharedPart x Finset.univ s (Finset.mem_univ _)]
  congr 2
  ring

/-- Split a label into its support components. This never raises
any budget, even when the original encoding uses extra randomness. -/
theorem components_le :
    sharedCosts μ x (sharedPart x Finset.univ s) ≤ sharedCosts μ x s := by
  rw [component_costs]
  exact ⟨le_rfl,le_rfl,sub_le_self _ (sub_nonneg.mpr (μ.H_mono (sharedPart_reads _ _ _)))⟩

/-- Among refinements with no extra singleton cost, this one
minimizes the joint cost. -/
theorem components_best (t : E → T) (h : FactorsThrough s t)
    (c : ∀ i, μ.given t (x i) ≤ μ.given s (x i)) :
    sharedCosts μ x (sharedPart x Finset.univ s) ≤ sharedCosts μ x t := by
  have k := (μ.free_maximum x Finset.univ h (fun i _ => c i)).1
  have e (i) : μ.given t (x i) = μ.given s (x i) :=
    (c i).antisymm (μ.given_refine (x i) h).1
  simp only [sharedCosts,μ.given_sharedPart x Finset.univ s (Finset.mem_univ _),e]
  exact ⟨le_rfl,le_rfl,sub_le_sub_left k _⟩

theorem components_strict :
    (sharedCosts μ x (sharedPart x Finset.univ s)).2.2 < (sharedCosts μ x s).2.2 ↔
      ¬ FactorsThrough (sharedPart x Finset.univ s) s := by
  have h := sharedPart_reads x Finset.univ s
  rw [component_costs]
  simp only [sub_lt_self_iff,sub_pos,(μ.H_mono h).lt_iff_ne,Ne,μ.H_eq_iff h]

theorem reduce_components (d : Decodes x a) :
    excesses μ x (raw x (sharedPart x Finset.univ (a Finset.univ))) ≤ excesses μ x a := by
  rw [raw_excesses]
  exact (components_le μ x _).trans (sharedCosts_le μ d)

/-- A minimum with two extra worlds and connected label classes.
This uses the original support bound without enlarging the source. -/
theorem connected_minimum :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (p : F → E) (s : F → Set F),
      Fintype.card F ≤ Fintype.card E + 2 ∧ ρ.Push μ p ∧
      sharedPart (fun i => x i ∘ p) Finset.univ s = s ∧
      worst ρ (fun i => x i ∘ p) (raw (fun i => x i ∘ p) s) = μ.bestExcess x := by
  obtain ⟨F,_,ρ,p,S,t,b,push,_,e⟩ := minimum μ x
  refine ⟨_,inferInstance,ρ,p,_,b,push,sharedPart_idem _ _ t,
    le_antisymm ?_ (best_le push (raw_decodes _ _))⟩
  rw [worst_eq_maxExcess,raw_excesses]
  rw [worst_eq_maxExcess,raw_excesses] at e
  exact (maxExcess_mono (components_le ρ _ t)).trans_eq e

end Rati.Condensation.TwoReader
