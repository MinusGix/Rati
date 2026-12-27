/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesExact
import Rati.Condensation.TwoReaderSaturation

/-!
# Optimal slots on arbitrary extensions of the common binary source
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {S E : Type} [Fintype E] {n : Noise} {μ : Law Bool} {ρ : Law E} {d : ℕ}
  {s : World Bool Bool → S} {proj : E → World Bool Bool}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}

theorem Starts.tight (h : Starts n μ s) :
    BudgetTight (raw n μ s) (value n,value n,value n) := by
  obtain ⟨i,p,m,k,r⟩ := h
  rw [raw,Local.tableCosts_congr n _ _ r]
  obtain ⟨b,f|e⟩ := exact_costs p k
  · exact .inl ⟨f.1,b⟩
  exact .inr e.2

theorem Form.tight (h : Form n μ s) :
    BudgetTight (raw n μ s) (value n,value n,value n) := by
  rcases h with l|r
  · exact l.tight
  have t := r.tight
  rw [raw,tableCosts_swap] at t
  exact t.imp And.symm id

/-- For every alphabet and extension, all nonempty slots are
determined by the original reports. In the marked phase it is
the joint budget that forbids surplus, even on an inexpensive hit. -/
theorem records_iff (push : ρ.Push (law n μ μ) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) (h : Transcript d s)
    (e : ∀ w z, a Finset.univ w = a Finset.univ z ↔ s (proj w) = s (proj z)) :
    worst ρ (fun i => obs i ∘ proj) a = value n ↔
      Form n μ s ∧ ∀ i, Function.FactorsThrough (a {i})
        (fun w => (a Finset.univ w,obs i (proj w))) := by
  apply optimal_of_saturation (x := fun i => obs i ∘ proj) dec
  · rw [objective_eq_maxExcess,Local.sharedCosts_eq push e]
    exact of_cheap h
  intro f
  rw [saturated_iff,Local.sharedCosts_eq push e]
  exact ⟨f.price,f.tight⟩

theorem compress (push : ρ.Push (law n μ μ) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) (sent : Public d proj (a Finset.univ))
    (opt : worst ρ (fun i => obs i ∘ proj) a = value n) : Public 2 proj (a Finset.univ) := by
  obtain ⟨T,s,h,e⟩ := sent
  exact ⟨T,s,((records_iff push dec h e).mp opt).1.two,e⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
