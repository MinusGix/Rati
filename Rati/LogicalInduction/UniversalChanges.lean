/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalBoundary
import Rati.LogicalInduction.UniversalConsensus

/-!
# When does a test using only observed price changes suffice?

Require the quotes eventually to respect every obvious portfolio bound.
Within this class, bounded overnight variation is an exact safety test
precisely when all safe paths approach one another in relative units.
Dropping the existence of even one safe path would invalidate this test.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

/-- Eventually no portfolio trades below a certified floor. This permits
prices on the boundary of the feasible set. -/
def Feasible (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) : Prop :=
  ∃ m, ∀ i ≥ m, Respects (W.atDay i) eval (P i)

/-- Any two safe markets must approach one another, uniformly over
all bounded trading directions on a day. -/
def Consensus (W : WorldStream World) (eval : World → Φ → R) : Prop :=
  ∀ P Q, IsLogicalInductorStream W eval Set.univ P →
    IsLogicalInductorStream W eval Set.univ Q → Approaches W eval P Q

theorem Respects.within_one (h : Respects s eval p) (k : Respects s eval p')
    (live : s.Nonempty) : Within s eval p p' 1 := by
  intro q d _ width
  have floor {u v : Φ → R} (a : Respects s eval u) (b : Respects s eval v) :
      value u q - d ≤ value v q := by
    refine b _ _ (fun w hw => ?_) live
    have lo : ∀ z ∈ s, -(d + value (eval w) q) ≤ value (eval z) (-q) := by
      intro z hz
      rw [value_neg, neg_le_neg_iff]
      exact sub_le_iff_le_add.mp (width z hz w hw)
    have lim := a _ _ lo live
    rw [value_neg] at lim
    linarith
  rw [one_mul, abs_le]
  constructor <;> linarith [floor h k, floor k h]

theorem Daily.feasible (h : Daily W eval P) : Feasible W eval P := by
  obtain ⟨m, late⟩ := h
  refine ⟨m, fun i hi q b lo live => ?_⟩
  obtain ⟨K, center⟩ := late i hi
  have nn := BooleanFrontier.centered_nonneg center live
  exact center.respects nn (Within.refl _ _ _ (by positivity)) q b lo live

variable [Archimedean R]

theorem daily_of_safe (safe : IsLogicalInductorStream W eval Set.univ P) : Daily W eval P := by
  obtain ⟨m, K, _, deep⟩ := depth_of_li safe
  exact ⟨m, fun i hi => ⟨K, deep i hi⟩⟩

/-- Once a reference market exists, a bounded finite-variation displacement
of any size is safe under consensus. -/
theorem Consensus.shift (agree : Consensus W eval) (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (dir : Direction W eval (Q - P)) : IsLogicalInductorStream W eval Set.univ Q := by
  have small := (consensus_iff_directions live safe).mp (fun _ => agree P _ safe) _ dir
  have near := approaches_sub_iff.mp small
  obtain ⟨cap, ⟨a, K, one, center⟩, var⟩ := unrestricted_iff.mp safe
  obtain ⟨n, _, depth⟩ := near.depth (zero_le_one.trans one) center
    (show K < K+1 by linarith)
  have add := var.add_smul dir.2 1
  rw [one_smul, add_sub_cancel] at add
  exact unrestricted_iff.mpr ⟨cap, ⟨n, _, by linarith, depth⟩, add⟩

/-- The price to pay for dispensing with a uniform depth estimate is that
the evidence itself has to force agreement. -/
theorem Consensus.safe_iff (agree : Consensus W eval) (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) (Q : Market Φ R) :
    IsLogicalInductorStream W eval Set.univ Q ↔ Feasible W eval Q ∧ FiniteVariation W eval Q := by
  refine ⟨fun h => ⟨(daily_of_safe h).feasible, variation_of_li h⟩, fun ⟨ok, var⟩ => ?_⟩
  obtain ⟨m, p⟩ := (daily_of_safe safe).feasible
  obtain ⟨n, q⟩ := ok
  apply agree.shift live safe
  refine ⟨⟨max m n, 1, zero_le_one, fun i hi => ?_⟩, var.sub (variation_of_li safe)⟩
  exact within_sub_iff.mpr ((p i ((le_max_left ..).trans hi)).within_one
    (q i ((le_max_right ..).trans hi)) (live i))

/-- When prices need not agree, a counterexample can pass even the
stronger test of some finite depth on each late date. -/
theorem failure_of_disagreement (live : ∀ i, (W.atDay i).Nonempty)
    (h : ¬ Consensus W eval) :
    ∃ Q, Daily W eval Q ∧ FiniteVariation W eval Q ∧
      ¬ IsLogicalInductorStream W eval Set.univ Q := by
  unfold Consensus at h
  push Not at h
  obtain ⟨P, Q, psafe, qsafe, apart⟩ := h
  exact Boundary.example_of_direction live psafe (direction_of_safe live psafe qsafe)
    (mt approaches_sub_iff.mp apart)

theorem consensus_iff_changes (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Consensus W eval ↔ ∀ Q, IsLogicalInductorStream W eval Set.univ Q ↔
      Feasible W eval Q ∧ FiniteVariation W eval Q := by
  refine ⟨fun h => h.safe_iff live safe, fun test => ?_⟩
  by_contra bad
  obtain ⟨Q, daily, var, lost⟩ := failure_of_disagreement live bad
  exact lost ((test Q).mpr ⟨daily.feasible, var⟩)

theorem consensus_iff_daily (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Consensus W eval ↔ ∀ Q, IsLogicalInductorStream W eval Set.univ Q ↔
      Daily W eval Q ∧ FiniteVariation W eval Q := by
  refine ⟨fun h Q => ⟨fun ok => ⟨daily_of_safe ok, variation_of_li ok⟩, ?_⟩, fun test => ?_⟩
  · exact fun ⟨daily, var⟩ => (h.safe_iff live safe Q).mpr ⟨daily.feasible, var⟩
  by_contra bad
  obtain ⟨Q, daily, var, lost⟩ := failure_of_disagreement live bad
  exact lost ((test Q).mpr ⟨daily, var⟩)

theorem Resolves.consensus (resolve : Resolves W eval) (live : ∀ i, (W.atDay i).Nonempty) :
    Consensus W eval := fun _ _ => resolve.approaches live

theorem consensus_iff_resolves (access : Countable Φ ∨ HasSuprema R)
    (live : ∀ i, (W.atDay i).Nonempty) (safe : IsLogicalInductorStream W eval Set.univ P) :
    Consensus W eval ↔ Resolves W eval :=
  ⟨fun agree => (resolves_iff access live safe).mpr (fun _ => agree P _ safe),
    fun h => h.consensus live⟩

end Rati.LogicalInduction.Universal
