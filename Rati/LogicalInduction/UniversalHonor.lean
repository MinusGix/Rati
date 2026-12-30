/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFixedTests
import Rati.LogicalInduction.UniversalExtension

/-!
# Deferring each lower price test to a separate date

An earlier purchase has a required price given by its payoff floor,
one possible winner and a gross factor. May one honor each obligation
on a different, later day? If remaining movement is small, the
answer is yes, at an explicit cost in capital. This gives a criterion
for a proposed path without a separate persistence check.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {D : R}

/-- Each ticket may be checked separately to any positive precision.
Its witness can cease to be possible before the test passes. -/
def Honors (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (m : ℕ) (D : R) : Prop :=
  ∀ t : Ticket W eval m, ∀ ε : R, 0 < ε → ∃ n ≥ t.day, (W.atDay n).Nonempty ∧
    t.demand D ≤ value (P n) t.shares + ε

theorem honors_of_depth (deep : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K)
    (nn : 0 ≤ K) : Honors W eval P m (K+1) := by
  intro t ε pos
  refine ⟨t.day, le_rfl, ⟨_, t.possible⟩, le_trans ?_ (le_add_of_nonneg_right pos.le)⟩
  exact (t.demand_le (by positivity)).mpr
    (centered_floor_iff.mp (deep _ t.late) _ _ t.valid _ t.possible)

/-- A deferred payment can fall short by at most the remaining
variation budget times the range of its shares. -/
theorem Honors.current (pay : Honors W eval P m D) (t : Ticket W eval m)
    (var : VariationAt W eval P t.day V) (nn : 0 ≤ d)
    (width : Spread (W.atDay t.day) eval t.shares d) :
    t.demand D ≤ value (P t.day) t.shares + d * V := by
  by_contra! bad
  obtain ⟨n, hn, live, paid⟩ := pay t _ (half_pos (sub_pos.mpr bad))
  linarith [(abs_le.mp (var.distance_nonneg hn live nn width)).2]

/-- Absorb the movement term without assuming a greatest payoff. -/
private theorem absorb_gain [Archimedean R] {s : Set R} {u A r : R}
    (cap : BddAbove s) (mem : u ∈ s) (small : r < 1)
    (step : ∀ d, d ∈ upperBounds s → ∀ v ∈ s, v ≤ A + r * d) :
    u * (1 - r) ≤ A := by
  by_contra! bad
  let δ := (u * (1 - r) - A) / 2
  have pos : 0 < δ := half_pos (sub_pos.mpr bad)
  obtain ⟨a, ha, bound⟩ := near_max ⟨u, mem⟩ cap pos
  have next := step (a + δ) bound a ha
  have le := mul_le_mul_of_nonneg_right (bound u mem) (sub_nonneg.mpr small.le)
  unfold δ at *
  linarith

/-- With a remaining budget `V` and promised gross factor `D`, the
effective gross factor is at most `D/(1-DV)`. -/
theorem Honors.center [Archimedean R] (pay : Honors W eval P m D)
    (hi : m ≤ i) (cap : FiniteUpside (W.atDay i) eval Set.univ)
    (pos : 0 < D) (var : VariationAt W eval P i V) (small : D * V < 1) :
    Centered (W.atDay i) eval (P i) (D / (1 - D * V) - 1) := by
  rw [centered_floor_iff, sub_add_cancel]
  intro q b low w hw
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr small)]
  obtain ⟨B, bound⟩ := cap q trivial b low
  let s := (fun v => value (eval v) q - b) '' W.atDay i
  have top : BddAbove s := by
    refine ⟨B-b, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact sub_le_sub (bound v hv) le_rfl
  apply absorb_gain top ⟨w, hw, rfl⟩ small
  rintro d high _ ⟨v, hv, rfl⟩
  have width : Spread (W.atDay i) eval q d := fun u hu z hz =>
    (sub_le_sub_left (low z hz) _).trans (high ⟨u, hu, rfl⟩)
  have nn := (sub_nonneg.mpr (low w hw)).trans (high ⟨w, hw, rfl⟩)
  have paid := pay.current ⟨i, hi, q, b, low, v, hv⟩ var nn width
  change b + (value (eval v) q - b) / D ≤ value (P i) q + d * V at paid
  rw [← le_sub_iff_add_le', div_le_iff₀ pos] at paid
  linarith

variable [Archimedean R]

/-- Any strictly larger factor then works simultaneously for all
tickets on a common tail, at their original dates. -/
theorem Honors.later (pay : Honors W eval P m D)
    (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (pos : 0 < D) (var : FiniteVariation W eval P) (slack : 0 < ε) :
    ∃ s ≥ m, ∀ i ≥ s, Centered (W.atDay i) eval (P i) (D + ε - 1) := by
  let v := ε / (D + ε) / D
  obtain ⟨s, sm, small⟩ := var.small m (show 0 < v by unfold v; positivity)
  have eq : D * v = ε / (D + ε) := mul_div_cancel₀ _ pos.ne'
  have lt : D * v < 1 := by rw [eq, div_lt_iff₀ (by positivity)]; linarith
  have exactFactor : D / (1 - D * v) = D + ε := by
    rw [div_eq_iff (sub_pos.mpr lt).ne', eq, mul_sub, mul_div_cancel₀ _ (by positivity)]
    ring
  refine ⟨s, sm, fun i hi => ?_⟩
  rw [← exactFactor]
  exact pay.center (sm.trans hi) (cap i) pos (small.later hi) lt

theorem honors_iff :
    IsLogicalInductorStream W eval Set.univ P ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
        (∃ m D, 1 ≤ D ∧ Honors W eval P m D) ∧ FiniteVariation W eval P := by
  rw [unrestricted_iff]
  constructor
  · rintro ⟨cap, ⟨m, K, one, deep⟩, var⟩
    exact ⟨cap, ⟨m, K+1, by linarith, honors_of_depth deep (zero_le_one.trans one)⟩, var⟩
  rintro ⟨cap, ⟨_, _, one, pay⟩, var⟩
  obtain ⟨n, _, center⟩ := pay.later cap (zero_lt_one.trans_le one) var zero_lt_one
  exact ⟨cap, ⟨n, _, by linarith, center⟩, var⟩

end Rati.LogicalInduction.Universal
