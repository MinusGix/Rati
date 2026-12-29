/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalContraction
import Rati.LogicalInduction.UniversalStability

/-!
# Comparing arbitrary safe paths

The units of comparison can change with both the evidence and the
portfolio. A uniform contraction on blocks forces every safe path to
pay only a finite total relative cost to track any other safe path.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

/-- Price changes between two markets have bounded total relative cost
on some tail, tested on all portfolios with bounded range. -/
def Close (W : WorldStream World) (eval : World → Φ → R) (P Q : Market Φ R) : Prop :=
  ∃ (m : ℕ) (e : ℕ → R), FiniteCost e ∧ NearOn W eval P Q m e

/-- Halving every range in a fixed number of steps, eventually.
The number of steps cannot depend on the portfolio. -/
def Contracts (W : WorldStream World) (eval : World → Φ → R) : Prop :=
  ∃ L t : ℕ, ∀ i ≥ t, ∀ q, Spread (W.atDay i) eval q 1 →
    Spread (W.atDay (i+L)) eval q (1 / 2)

variable [Archimedean R]

theorem Close.safe_iff (h : Close W eval P Q) :
    IsLogicalInductorStream W eval Set.univ P ↔ IsLogicalInductorStream W eval Set.univ Q := by
  obtain ⟨_, _, budget, near⟩ := h
  exact near.safe_iff budget

theorem Contracts.close (c : Contracts W eval) (live : ∀ i, (W.atDay i).Nonempty)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q) : Close W eval P Q := by
  obtain ⟨L, t, shrink⟩ := c
  exact close_of_block_contraction live (by norm_num) (by norm_num) shrink psafe qsafe

theorem Contracts.safe_iff (c : Contracts W eval) (live : ∀ i, (W.atDay i).Nonempty)
    (psafe : IsLogicalInductorStream W eval Set.univ P) :
    IsLogicalInductorStream W eval Set.univ Q ↔ Close W eval P Q :=
  ⟨c.close live psafe, fun h => h.safe_iff.mp psafe⟩

end Rati.LogicalInduction.Universal
