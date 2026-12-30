/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchEndpointSharp
import Rati.LogicalInduction.BranchTrained

/-!
# Optimal rational pricing from an effective predictor

One additional simulation depth, chosen just from the mistake and
wealth budgets, works for *every* computable predictor. The strict
inequality is necessary even if price rules need not be computable.
-/

namespace Rati.LogicalInduction.Branching.Effective

open Odds Universal Universal.Interval

variable {d : ℕ} {G : ℚ}

/-- A numerical certificate for the extra number of simulated bits. -/
theorem sufficient_steps (small : 6 * 5 ^ d < G) :
    ∃ k : ℕ, 6 * (1 + (1/4 : ℚ)^k) * 5^d ≤ G := by
  have pos := div_pos (sub_pos.mpr small) (by positivity : 0 < (6:ℚ)*5^d)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1/4 : ℚ) < 1)
  exact ⟨k, by linarith [(lt_div_iff₀ (by positivity)).mp hk]⟩

/-- Exact worst-case budget even for one prescribed conversion from
finite bit predictors to computable finite dyadic quotes. -/
theorem compiler_iff :
    (∃ k : ℕ, ∀ g : List Bool → Bool, Computable g →
      Computable (codeAhead g k) ∧ ∀ x, (∀ n, errors (drive g) x n ≤ d) →
        WealthAt (stream ℚ x) payoff (posted ℚ (codeAhead g k) x) 0 (G - 1)) ↔
      6 * 5 ^ d < G := by
  constructor
  · rintro ⟨k, all⟩
    apply worst_rat_primrec_iff.mp
    rintro S ⟨g, prim, fits⟩
    exact ⟨_, posted_online (codeAhead g k), fun x hx =>
      (all g prim.to_comp).2 x (fits x hx)⟩
  intro small
  obtain ⟨k, lim⟩ := sufficient_steps small
  refine ⟨k, fun g comp => ⟨codeAhead_computable comp k, fun x fits => ?_⟩⟩
  rw [postedAhead]
  intro T wait n risk w hw
  exact (ahead_wealth (R := ℚ) (drive_online g) fits k T wait n risk w hw).trans
    (sub_le_sub lim le_rfl)

end Rati.LogicalInduction.Branching.Effective
