/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FractionLimits
import Rati.Condensation.QuarticCopy

/-!
# Dense repeatable tags without any nontrivial rational event

The fixed quartic source approximates every requested finite law,
including every uniform law. All approximants are themselves exact
at a positive fraction of inspections.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Marginal.Arithmetic

theorem quartic_dense :
    ∃ σ : Law Bool, σ.p true ∈ Ioo (328 / 1000 : ℝ) (329 / 1000) ∧
      (∀ (D : Type) [Fintype D] (κ : Law D) (ε : ℝ), 0 < ε →
        ∃ τ : Law D, FreeFraction (ExactCode σ (fun _ => id) (withTag σ id τ)) ∧
          ∀ d, |τ.p d - κ.p d| < ε) ∧
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (q : ℚ),
        (q : ℝ) ∈ Ioo (0 : ℝ) 1 → (σ.iid n).mass f true ≠ q := by
  obtain ⟨σ,h,z,t,_⟩ := quartic_gap
  have a : (splitValues σ).Nonempty := ⟨_,finite_tag_split_iff.mp t true⟩
  exact ⟨σ,h,fun _ _ κ _ e => approximate_tag a e κ,fun _ f _ => quartic_no_event z f true⟩

end Rati.Condensation.TwoReader.Experiment
