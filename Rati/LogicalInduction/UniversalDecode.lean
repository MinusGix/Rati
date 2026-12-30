/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalProbe

/-!
# Identification versus causal reconstruction

An identifying transcript rules out persistent disagreement between
safe markets. A decoder has a stronger obligation. It must actually
publish a safe sequence from the observed replies and track the
target on all bounded positions simultaneously.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {probe : Probe Φ R} {D : (ℕ → R) → Market Φ R}

namespace Probe

/-- Even the reply on the current date may be used. -/
def Causal (D : (ℕ → R) → Market Φ R) : Prop :=
  ∀ y z i, (∀ j ≤ i, y j = z j) → D y i = D z i

/-- Each transcript compatible with a safe target must induce safe
forecasts which approach that target. -/
def Decodes (probe : Probe Φ R) (W : WorldStream World) (eval : World → Φ → R)
    (D : (ℕ → R) → Market Φ R) : Prop :=
  Causal D ∧ ∀ P, IsLogicalInductorStream W eval Set.univ P →
    ∀ y, probe.Accepts P y → IsLogicalInductorStream W eval Set.univ (D y) ∧
      Approaches W eval P (D y)

theorem Decodes.identifies (decoder : probe.Decodes W eval D) : probe.Identifies W eval :=
  fun _ _ a b y h k =>
    (decoder.2 _ a y h).2.trans (decoder.2 _ b y k).2.symm

end Probe

/-- To reconstruct a safe market it suffices to control the variation
of the output and occasionally get each individual quote right. No
common rate across claims, or prior depth bound on the output, is needed. -/
theorem reconstruct [Archimedean R] (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (bounded : ∀ x, BoundedPayoff W eval (Finsupp.single x 1))
    (finite : FiniteVariation W eval Q)
    (often : ∀ x m, ∀ ε : R, 0 < ε → ∃ i ≥ m, |P i x - Q i x| ≤ ε) :
    IsLogicalInductorStream W eval Set.univ Q ∧ Approaches W eval P Q := by
  obtain ⟨cap, ⟨a, K, one, deep⟩, var⟩ := unrestricted_iff.mp safe
  have claims (x : Φ) (ε : R) (pos : 0 < ε) : ∃ m, ∀ i ≥ m, |P i x - Q i x| ≤ ε := by
    have onClaim := often x
    simpa only [value_single, one_mul] using (bounded x).converges live var finite
      (by simpa only [value_single, one_mul] using onClaim) pos
  have same : Agree W eval P Q := by
    intro m q _ ε pos
    obtain ⟨i, h⟩ := portfolio_of_claims claims q ε pos
    exact ⟨max m i, le_max_left .., h _ (le_max_right ..)⟩
  have near := same.approaches live var finite
  obtain ⟨b, _, later⟩ := near.depth (zero_le_one.trans one) deep (lt_add_one K)
  exact ⟨unrestricted_iff.mpr ⟨cap, ⟨b, _, by linarith, later⟩, finite⟩, near⟩

end Rati.LogicalInduction.Universal
