/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalStability
import Rati.LogicalInduction.UniversalAdversary
import Rati.LogicalInduction.UniversalVanishing

/-!
# Exact robustness of a market against relative price errors

All admissible perturbations of a safe market are safe precisely when
the allowed errors have bounded total on the days when some bounded
portfolio is nonconstant. If the budget fails, a bad perturbation can
have vanishing relative size and preserve every one-day depth estimate
up to arbitrarily small positive slack. It fails on overnight movement.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

/-- Every sequence of allowed quote changes is safe. No uniformity of
capital bounds across those sequences is imposed. -/
def Robust (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (g : ℕ → R) : Prop :=
  ∀ Q, (∀ i, Within (W.atDay i) eval (P i) (Q i) (g i)) →
    IsLogicalInductorStream W eval Set.univ Q

variable [Archimedean R]

/-- No nondegeneracy, boundedness, or common survivor hypothesis. -/
theorem robust_iff (nn : ∀ i, 0 ≤ g i) :
    Robust W eval P g ↔ IsLogicalInductorStream W eval Set.univ P ∧
      FiniteCost (effectiveCost W eval g) := by
  refine ⟨fun h => ⟨h P (fun i => Within.refl _ _ _ (nn i)), effective_cost_of_robust nn h⟩,
    fun ⟨safe, cost⟩ Q ok => ?_⟩
  exact NearOn.safe (m := 0) (fun i _ => (within_effective_iff (nn i)).mpr (ok i)) cost safe

theorem robust_iff_cost (moves : ∀ i, Moves (W.atDay i) eval)
    (safe : IsLogicalInductorStream W eval Set.univ P) (nn : ∀ i, 0 ≤ g i) :
    Robust W eval P g ↔ FiniteCost g :=
  ⟨cost_of_robust moves nn, fun cost _ near => NearOn.safe (m := 0)
    (fun i _ => near i) cost safe⟩

omit [Archimedean R] [IsStrictOrderedRing R] in
private theorem effective_small {u : ℕ → R} (nn : ∀ i, 0 ≤ u i)
    (less : ∀ i, u i ≤ effectiveCost W eval g i) :
    effectiveCost W eval u = u := by
  funext i
  by_cases h : Moves (W.atDay i) eval
  · exact effectiveCost_of_moves h
  rw [effectiveCost_of_static h]
  exact le_antisymm (nn i) ((less i).trans_eq (effectiveCost_of_static h))

/-- Even arbitrarily small, vanishing errors can defeat a nonsummable
budget. Here failure is witnessed specifically by unbounded variation. -/
theorem unstable (nn : ∀ i, 0 ≤ g i) (diverges : ¬ FiniteCost (effectiveCost W eval g))
    (pos : 0 < ε) (P : Market Φ R) :
    ∃ Q, (∀ i, Within (W.atDay i) eval (P i) (Q i) (min (g i) ε)) ∧
      Approaches W eval P Q ∧ ¬ FiniteVariation W eval Q := by
  obtain ⟨u, bounds, cap, vanishes, inf⟩ :=
    vanishing_minorant_capped (effectiveCost_nonneg W eval nn) diverges pos
  have positive (i) := (bounds i).1
  have eq : effectiveCost W eval u = u := effective_small positive (fun i => (bounds i).2)
  have bad : ¬ ∀ Q, (∀ i, Within (W.atDay i) eval (P i) (Q i) (u i)) →
      FiniteVariation W eval Q := by
    intro h
    exact inf (eq ▸ effective_cost_of_robust_variation positive h)
  push Not at bad
  obtain ⟨Q, near, failed⟩ := bad
  refine ⟨Q, fun i => ?_, ?_, failed⟩
  · have le : effectiveCost W eval g i ≤ g i := by
      unfold effectiveCost
      split
      · exact le_rfl
      exact nn i
    exact (near i).mono (le_min ((bounds i).2.trans le) (cap i))
  intro d positive
  obtain ⟨m, small⟩ := vanishes d positive
  exact ⟨m, fun i hi => (near i).mono (small i hi)⟩

/-- The destabilizing market can obey a prescribed relaxation of the
original depth bound on the *same* tail. -/
theorem unstable_at_depth (nn : ∀ i, 0 ≤ g i) (diverges : ¬ FiniteCost (effectiveCost W eval g))
    (hk : 0 ≤ K) (deep : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K) (lt : K < L) :
    ∃ Q, (∀ i, Within (W.atDay i) eval (P i) (Q i) (g i)) ∧ Approaches W eval P Q ∧
      (∀ i ≥ m, Centered (W.atDay i) eval (Q i) L) ∧
      ¬ IsLogicalInductorStream W eval Set.univ Q := by
  have pos : 0 < 1 / (K+1) - 1 / (L+1) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  obtain ⟨Q, near, small, bad⟩ := unstable nn diverges pos P
  exact ⟨Q, fun i => (near i).mono (min_le_left ..), small,
    fun i hi => (deep i hi).transfer hk (near i) (hk.trans lt.le)
      (le_sub_iff_add_le.mp (min_le_right ..)), fun h => bad (variation_of_li h)⟩

end Rati.LogicalInduction.Universal
