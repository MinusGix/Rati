/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderBoolean
import Rati.LogicalInduction.EffectiveTraderPersistent
import Rati.LogicalInduction.EffectiveTraderWitness

/-!
# Effective tests for the unrestricted criterion

With computable rational prices and two recognizable payoff cuts,
computable trading schedules suffice. In a Boolean system the two
cuts together are exactly decidability of finite consistency. The
comparison concerns the output of each trader on the indicated price
path. Arbitrary additional adaptive tests can be included.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {T : Trader Φ ℚ} {allowed : ℕ → Set (Portfolio Φ ℚ)}

variable [Primcodable Φ] {A : Set (Trader Φ ℚ)}

/-- Computable schedules are already a complete family of tests.
The evidence need not have a computable enumeration of its worlds. -/
theorem all_iff (comp : Computable₂ P) (floor : Floors W eval) (win : Winners W eval)
    (includes : schedules Φ ⊆ A) :
    IsLogicalInductorStream W eval A P ↔ IsLogicalInductorStream W eval Set.univ P :=
  (searchable_of_prices (allowed := fun _ => Set.univ) comp (true_re _)
    floor win).iff_unrestricted includes

theorem schedules_iff (comp : Computable₂ P) (floor : Floors W eval) (win : Winners W eval) :
    IsLogicalInductorStream W eval (schedules Φ) P ↔ IsLogicalInductorStream W eval Set.univ P :=
  all_iff comp floor win Set.Subset.rfl

theorem Projections.iff_unrestricted (data : Projections W eval) (comp : Computable₂ P) :
    IsLogicalInductorStream W eval (schedules Φ) P ↔ IsLogicalInductorStream W eval Set.univ P :=
  schedules_iff comp data.floors data.winners

theorem boolean_iff (bits : ∀ w ∈ W.atDay 0, ∀ j, eval w j = 0 ∨ eval w j = 1)
    (test : ComputablePred fun x : ℕ × List (Φ × Bool) => Fits W eval x.1 x.2)
    (comp : Computable₂ P) :
    IsLogicalInductorStream W eval (schedules Φ) P ↔ IsLogicalInductorStream W eval Set.univ P :=
  (projections_of_boolean bits test).iff_unrestricted comp

/-- **Computable trader criterion on paths.** No a priori payoff bounds
or global nonemptiness assumption is needed. -/
theorem path_iff (comp : Computable₂ P) (floor : Floors W eval) (win : Winners W eval) :
    IsLogicalInductorStream W eval (schedules Φ) P ↔
      (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧ Depth W eval P ∧
        FiniteVariation W eval P :=
  (schedules_iff comp floor win).trans unrestricted_iff

end Rati.LogicalInduction.Universal.Effective
