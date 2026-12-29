/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRadius

/-!
# A single scale test for depth

Normalize a position to a payoff range of at most one. If risking very
little forces the range below one half, uniform depth follows once the
local upside and floor conditions hold. For the reverse direction only
the depth bound itself is needed. The argument works in incomplete fields.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
  {s : Set World} {p : Φ → R} {q : Portfolio Φ R} {d c : R}

/-- At a fixed positive risk scale, a position of range at most one
must have range at most a half if its worst loss is small enough. -/
def Narrows (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) : Prop :=
  ∃ δ : R, 0 < δ ∧ ∃ m : ℕ, ∀ i ≥ m, ∀ q, Spread (W.atDay i) eval q 1 →
    (∀ w ∈ W.atDay i, -δ ≤ value (eval w) q - value (P i) q) →
    Spread (W.atDay i) eval q (1 / 2)

theorem Depth.narrows (depth : Depth W eval P) : Narrows W eval P := by
  obtain ⟨s, K, one, deep⟩ := depth
  let δ := (1 / 2 : R) / (K + 1)
  have pos : 0 < δ := by unfold δ; positivity
  have eq : δ * (K + 1) = 1 / 2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ, pos, s, fun i hi q _ risk w hw v hv => ?_⟩
  have top := (deep i hi).bound q pos (fun u hu => by rw [profit_value]; exact risk u hu) w hw
  rw [profit_value] at top
  linarith [risk v hv]

/-- A quote respecting all lower bounds is no further from any actual
payoff than the width of the payoff interval. -/
theorem Respects.above (ok : Respects s eval p) (width : Spread s eval q d)
    (w) (hw : w ∈ s) : value (eval w) q - value p q ≤ d := by
  have low := ok q (value (eval w) q - d) (fun v hv => by
    linarith [width w hw v hv]) ⟨w, hw⟩
  linarith

private theorem bounded_width [Archimedean R] (cap : FiniteUpside s eval Set.univ)
    (risk : ∀ w ∈ s, -1 ≤ value (eval w) q - value p q) :
    ∃ n : ℕ, Spread s eval q n := by
  obtain ⟨B, high⟩ := cap q trivial (value p q - 1) (fun w hw => by linarith [risk w hw])
  obtain ⟨n, large⟩ := exists_nat_gt (B - value p q + 1)
  exact ⟨n, fun w hw v hv => by linarith [high w hw, risk v hv]⟩

/-- Use the least integral bound on a given payoff range. If it were
too large, the test at scale one would improve it by at least one. -/
theorem Narrows.depth [Archimedean R] (test : Narrows W eval P)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (respects : ∃ n, ∀ i ≥ n, Respects (W.atDay i) eval (P i)) : Depth W eval P := by
  classical
  obtain ⟨δ, pos, m, check⟩ := test
  obtain ⟨n, ok⟩ := respects
  let K := max 2 δ⁻¹
  refine ⟨max m n, K, one_le_two.trans (le_max_left ..), fun i hi q floor w hw => ?_⟩
  have risk (v) (hv : v ∈ W.atDay i) : -1 ≤ value (eval v) q - value (P i) q := by
    rw [← profit_value]
    exact floor v hv
  have ex := bounded_width (cap i) risk
  let a := Nat.find ex
  have width : Spread (W.atDay i) eval q a := Nat.find_spec ex
  rw [profit_value]
  refine ((ok i ((le_max_right ..).trans hi)).above width _ hw).trans ?_
  by_contra! big
  have two : (2 : R) < a := (le_max_left ..).trans_lt big
  have ha : (0 : R) < a := zero_lt_two.trans two
  have natural : 0 < a := Nat.cast_pos.mp ha
  have cheap (v) (hv : v ∈ W.atDay i) :
      -δ ≤ value (eval v) ((a : R)⁻¹ • q) - value (P i) ((a : R)⁻¹ • q) := by
    rw [value_smul, value_smul, ← mul_sub, inv_mul_eq_div, le_div_iff₀ ha]
    have enough := (inv_lt_iff_one_lt_mul₀ pos).mp
      (show δ⁻¹ < (a : R) from (le_max_right ..).trans_lt big)
    linarith [risk v hv]
  have cut := check i ((le_max_left ..).trans hi) _ (width.normalize ha) cheap
  refine Nat.find_min ex (Nat.sub_lt natural Nat.one_pos) ?_
  intro v hv u hu
  have bound := cut v hv u hu
  rw [value_smul, value_smul, ← mul_sub, inv_mul_eq_div, div_le_iff₀ ha] at bound
  rw [Nat.cast_sub natural, Nat.cast_one]
  linarith

end Rati.LogicalInduction.Universal
