/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalCardinality
import Rati.LogicalInduction.UniversalMissingRatio

/-!
# A missing rational limit observed through delayed constraints

The dyadic obstruction supplies a missing cut over the rationals.
Specialize the finite comparison solutions and their drift bounds to
the price field of the delayed language.
-/

namespace Rati.LogicalInduction.Universal.Delayed

abbrev r := Dyadic.radius ℚ

theorem r_pos (i : ℕ) : 0 < r i := MissingRatio.r_pos ℚ i

theorem r_le_one (i : ℕ) : r i ≤ 1 := MissingRatio.r_le_one ℚ i

theorem r_anti : Antitone r := MissingRatio.r_anti ℚ

private theorem gap : ¬ HasSuprema ℚ :=
  fun complete => Dyadic.no_market (Dyadic.exists_iff_complete.mpr complete)

noncomputable def c (k : ℕ) : ℚ := MissingRatio.c gap k

theorem c_bound (k : ℕ) : |c k| ≤ 1 := MissingRatio.c_bound gap k

theorem c_close {k i : ℕ} (h : k ≤ i) : |c i - c k| ≤ r k * r k / 2 :=
  MissingRatio.c_close gap h

/-- Any rational shadowing the sequence at a fixed multiple of the
dyadic radius would be a least upper bound of the cut. -/
theorem c_missing (z t : ℚ) (pos : 0 < t) : ∃ k, r k * t < |z - c k| :=
  MissingRatio.c_missing gap z t pos

noncomputable def mark (i j : ℕ) : ℚ := MissingRatio.mark gap i j

theorem mark_one (i : ℕ) : mark i 1 = 1 / 2 := MissingRatio.mark_one gap i

theorem mark_match {k i : ℕ} (h : k ≤ i) :
    mark i 0 - c k * mark i 1 - r k * mark i (k + 2) = 0 :=
  MissingRatio.mark_match gap h

theorem mark_bound (i j : ℕ) : |mark i j| ≤ 1 / 2 := MissingRatio.mark_bound gap i j

/-- Every later mark stays uniformly close, even on coordinates
first activated between the two dates. -/
theorem mark_drift {i n : ℕ} (h : i ≤ n) (j : ℕ) : |mark n j - mark i j| ≤ r i / 4 :=
  MissingRatio.mark_drift gap h j

theorem mark_step (i j : ℕ) : |mark (i + 1) j - mark i j| ≤ r i :=
  MissingRatio.mark_step gap i j

end Rati.LogicalInduction.Universal.Delayed
