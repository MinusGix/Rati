/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalHonor
import Rati.LogicalInduction.UniversalObservation

/-!
# Only occasional tests of each floor

A learner need not check feasibility of a whole price vector on any
single date. Check each old certified lower bound separately, to
arbitrary absolute accuracy, on its own later dates. Finite variation
and resolving evidence with persistence turn these weak tests into
uniform capital protection. The learner need not be given a reference
price sequence.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {D : R}

/-- A test can be deferred, is approximate, and refers only to the
original floor. Reapply it at any later date for repeated tests. -/
def ChecksFloors (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) : Prop :=
  ∀ i (q : Portfolio Φ R) (b : R), (∀ w ∈ W.atDay i, b ≤ value (eval w) q) →
    ∀ ε : R, 0 < ε → ∃ n ≥ i, b ≤ value (P n) q + ε

theorem Feasible.checks (ok : Feasible W eval P) (live : ∀ i, (W.atDay i).Nonempty) :
    ChecksFloors W eval P := by
  obtain ⟨m, good⟩ := ok
  intro i q b low ε pos
  have hi := le_max_right m i
  exact ⟨_, hi, (good _ (le_max_left ..) q b (fun _ hw => low _ (W.anti hi hw))
    (live _)).trans (le_add_of_nonneg_right pos.le)⟩

/-- After a sufficiently long wait the ticket demand, with any small
slack, is itself a certified floor. -/
theorem ChecksFloors.honors (check : ChecksFloors W eval P)
    (settle : Resolves W eval) (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (keep : PersistsAt W eval m D) (pos : 0 < D) : Honors W eval P m D := by
  intro t ε he
  obtain ⟨i, hi, small⟩ := settle.above (cap _) t.valid (half_pos he)
  have low (w) (hw : w ∈ W.atDay i) :
      t.demand D - ε/2 ≤ value (eval w) t.shares :=
    sub_le_iff_le_add.mpr (keep.near pos t hi small w hw)
  obtain ⟨n, hn, paid⟩ := check _ _ _ low _ (half_pos he)
  exact ⟨n, hi.trans hn, keep.live pos t.late ⟨_, t.possible⟩ (hi.trans hn), by linarith⟩

/-- Neither the comparisons nor the witnessing dates must be uniform. -/
theorem Resolves.floors_iff [Archimedean R] (settle : Resolves W eval)
    (live : ∀ i, (W.atDay i).Nonempty) :
    IsLogicalInductorStream W eval Set.univ P ↔
      (∀ i, FiniteUpside (W.atDay i) eval Set.univ) ∧ Persists W eval ∧
        ChecksFloors W eval P ∧ FiniteVariation W eval P := by
  constructor
  · intro safe
    obtain ⟨cap, keep, ok, var⟩ := settle.safe_iff.mp safe
    exact ⟨cap, keep, ok.checks live, var⟩
  rintro ⟨cap, ⟨m, D, one, keep⟩, check, var⟩
  exact honors_iff.mpr ⟨cap,
    ⟨m, D, one, check.honors settle cap keep (zero_lt_one.trans_le one)⟩, var⟩

/-- On unresolved evidence the tests still constrain any deviation
from the payoff range. -/
theorem ChecksFloors.current (check : ChecksFloors W eval Q)
    (live : ∀ n, (W.atDay n).Nonempty) (var : VariationAt W eval Q i V)
    {b : R} (low : ∀ w ∈ W.atDay i, b ≤ value (eval w) q)
    (nn : 0 ≤ d) (width : Spread (W.atDay i) eval q d) :
    b ≤ value (Q i) q + d * V := by
  by_contra! bad
  obtain ⟨n, hn, later⟩ := check i q b low _ (half_pos (sub_pos.mpr bad))
  linarith [(abs_le.mp (var.distance_nonneg hn (live n) nn width)).2]

theorem ChecksFloors.within (check : ChecksFloors W eval Q)
    (live : ∀ n, (W.atDay n).Nonempty) (var : VariationAt W eval Q i V)
    (pays : Centered (W.atDay i) eval p K) :
    Within (W.atDay i) eval p (Q i) (1+V) := by
  intro q d nn width
  have low (w) (hw : w ∈ W.atDay i) : value p q - d ≤ value (eval w) q := by
    linarith [(abs_le.mp (pays.abs_le_spread width nn w hw)).1]
  have high (w) (hw : w ∈ W.atDay i) : -value p q - d ≤ value (eval w) (-q) := by
    rw [value_neg]
    linarith [(abs_le.mp (pays.abs_le_spread width nn w hw)).2]
  have a := check.current live var low nn width
  have b := check.current live var high nn width.neg
  rw [value_neg] at b
  rw [abs_le]
  constructor <;> linarith

variable [Archimedean R]

/-- The scope of the weakened test is exactly consensus, provided
some safe market already exists. -/
theorem consensus_iff_floors (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Consensus W eval ↔ ∀ Q, IsLogicalInductorStream W eval Set.univ Q ↔
      ChecksFloors W eval Q ∧ FiniteVariation W eval Q := by
  constructor
  · intro agree Q
    refine ⟨fun h => ⟨(daily_of_safe h).feasible.checks live, variation_of_li h⟩, ?_⟩
    rintro ⟨check, var⟩
    obtain ⟨a, _, _, deep⟩ := depth_of_li safe
    obtain ⟨b, _, lim⟩ := var.small 0 zero_lt_one
    apply agree.shift live safe
    refine ⟨⟨max a b, 1+1, by norm_num, fun i hi => ?_⟩, var.sub (variation_of_li safe)⟩
    exact within_sub_iff.mpr (check.within live (lim.later ((le_max_right ..).trans hi))
      (deep i ((le_max_left ..).trans hi)))
  intro test
  by_contra bad
  obtain ⟨Q, daily, var, lost⟩ := failure_of_disagreement live bad
  exact lost ((test Q).mpr ⟨daily.feasible.checks live, var⟩)

end Rati.LogicalInduction.Universal
