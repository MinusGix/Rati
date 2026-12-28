/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TranscendentalSupply
import Rati.Condensation.QuarticCopy

/-!
# A repeatable tag with neither a uniform draw nor self-copying

Adjoin an independent transcendental bit to the quartic example.
This destroys self-copying while preserving the entire tag
spectrum at orders two and above.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Marginal.Arithmetic

/-- A four-letter common source can supply nonconstant tags on
a positive fraction, while failing both the copy pair test and
every ordinary draw of a nontrivial rational event. -/
theorem quartic_product_gap :
    ∃ σ : Law Bool, σ.p true ∈ Ioo (328 / 1000 : ℝ) (329 / 1000) ∧
      ∀ τ : Law Bool, Transcendental ℚ (τ.p true) →
        FreeFraction (ExactCode (σ.prod τ) (fun _ => id) (withTag (σ.prod τ) id σ)) ∧
        (¬∃ n : ℕ, 0 < n ∧ Supplies (σ.prod τ) (σ.prod τ) n 2) ∧
        ∀ n : ℕ, ∀ f : (Fin n → Bool × Bool) → Bool, ∀ q : ℚ,
          (q : ℝ) ∈ Ioo (0 : ℝ) 1 → ((σ.prod τ).iid n).mass f true ≠ q := by
  obtain ⟨σ,x,z,h,_⟩ := quartic_gap
  obtain ⟨n,r,l,b,w⟩ := h.orders 1
  let F := algebraicClosure ℚ ℝ
  have m (e : Bool) : σ.p e ∈ F :=
    mem_algebraicClosure_iff.mpr ((tag_iff.mp w).algebraic l b e)
  refine ⟨σ,x,fun τ t => ⟨?_,?_,?_⟩⟩
  · obtain ⟨L,p,v⟩ := h
    exact ⟨L,p,fun n r a g => tag_iff.mpr
      ((tag_iff.mp (v n r a g)).of_factor (σ.prod_fst τ))⟩
  · rintro ⟨n,a,y⟩
    exact t ((y.map (σ.prod_snd τ)).algebraic a le_rfl true)
  intro n f q y e
  have s : Transcendental F (τ.p true) := fun g => t (g.restrictScalars ℚ)
  have a : IsAlgebraic F (((σ.prod τ).iid n).mass f true) := by
    rw [e]
    exact (show IsAlgebraic ℚ (q : ℝ) from isAlgebraic_algebraMap q).tower_top F
  exact quartic_no_event z (f ∘ fill) true y ((specialize_mass m s f true a).trans e)

end Rati.Condensation.TwoReader.Experiment
