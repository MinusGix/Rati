/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderSweep
import Rati.LogicalInduction.EffectiveTraderVariation
import Rati.LogicalInduction.UniversalNarrow

/-!
# A hidden payoff advantage must disappear

Prices are computable and strict floors are recognizable. Every
sufficiently late unit-range gamble with a small worst loss must have
small payoff range at some later date. The tolerable loss and starting
date are uniform over the gambles. The later date need not be.

This recovers unrestricted safety on fixed evidence even for moving
prices. More generally it suffices that payoff ranges cannot shrink by
arbitrarily large factors on a tail.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {T : Trader Φ ℚ} {allowed : ℕ → Set (Portfolio Φ ℚ)}

/-- Daily ranges can contract by at most one finite factor over all
later dates together. The bound need only apply after some date. -/
def PersistentRange (W : WorldStream World) (eval : World → Φ → ℚ) : Prop :=
  ∃ L : ℚ, 1 ≤ L ∧ ∃ s, ∀ i ≥ s, ∀ n ≥ i, ∀ q : Portfolio Φ ℚ, ∀ d : ℚ, 0 < d →
    Spread (W.atDay n) eval q d → Spread (W.atDay i) eval q (L * d)

theorem fixed_range (s : Set World) (eval : World → Φ → ℚ) :
    PersistentRange (.const s) eval :=
  ⟨1, le_rfl, 0, fun _ _ _ _ _ _ _ width => by rwa [one_mul]⟩

/-- The range becomes small, possibly long after purchase. -/
def Shrinks (W : WorldStream World) (eval : World → Φ → ℚ) (P : Market Φ ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ ∃ s, ∀ i ≥ s, ∀ q, Spread (W.atDay i) eval q 1 →
    (∀ w ∈ W.atDay i, -δ ≤ value (eval w) q - value (P i) q) →
    ∃ n ≥ i, Spread (W.atDay n) eval q ε

variable [Primcodable Φ]

theorem Floors.shrinks (floors : Floors W eval) (comp : Computable₂ P)
    (safe : IsLogicalInductorStream W eval (schedules Φ) P) : Shrinks W eval P := by
  intro ε pos
  by_cases live : ∀ n, (W.atDay n).Nonempty
  case neg =>
    obtain ⟨n, gone⟩ := not_forall.mp live
    exact ⟨1, one_pos, n, fun i hi _ _ _ => ⟨i, le_rfl, fun w hw =>
      (gone ⟨_, W.anti hi hw⟩).elim⟩⟩
  obtain ⟨K, tryAll⟩ := sweep floors comp safe
  let c := (|K| + 1) / ε
  have large : K ≤ c * ε := by
    unfold c
    rw [div_mul_cancel₀ _ pos.ne']
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hc : 0 < c := by unfold c; positivity
  let δ := 1 / (4 * c)
  have hd : 0 < δ := by unfold δ; positivity
  have unit : 4 * c * δ = 1 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨s, _, var⟩ := (floors.consequences comp safe).2.small 0 hd
  refine ⟨δ, hd, s, fun i hi q width risk => ?_⟩
  let b := c * (value (P i) q - δ)
  have low (w) (hw : w ∈ W.atDay i) : b ≤ value (eval w) (c • q) := by
    rw [value_smul]
    exact mul_le_mul_of_nonneg_left (by linarith [risk w hw]) hc.le
  have cheap (t) (ht : i ≤ t) : value (P t) (c • q) ≤ b + 1 / 2 := by
    have change := (var.later hi).distance ht (live t) one_pos width
    rw [one_mul] at change
    rw [value_smul]
    unfold b
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp change).2 hc.le, unit]
  obtain ⟨n, late, upper⟩ := tryAll _ _ i low ⟨i, cheap⟩
  refine ⟨n, late, fun w hw v hv => (mul_le_mul_iff_right₀ hc).mp ?_⟩
  have bound := (upper w hw).trans large
  have lower := low v (W.anti late hv)
  rw [value_smul] at bound lower
  linarith only [bound, lower]

omit [Primcodable Φ] in
theorem Shrinks.narrows (small : Shrinks W eval P) (stays : PersistentRange W eval) :
    Narrows W eval P := by
  obtain ⟨L, one, a, back⟩ := stays
  have pos : 0 < L := zero_lt_one.trans_le one
  let ε := (1 / 2 : ℚ) / L
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨δ, hd, s, ok⟩ := small ε he
  refine ⟨δ, hd, max a s, fun i hi q width risk => ?_⟩
  obtain ⟨n, later, narrow⟩ := ok i ((le_max_right ..).trans hi) q width risk
  have now := back i ((le_max_left ..).trans hi) _ later q _ he narrow
  rwa [show L * ε = 1 / 2 from mul_div_cancel₀ _ pos.ne'] at now

/-- **Persistent ranges.** A recognizer of winning worlds is unnecessary
when no payoff range can lose an arbitrarily large factor. -/
theorem Floors.iff_of_persistent (floors : Floors W eval) (comp : Computable₂ P)
    (stays : PersistentRange W eval) :
    IsLogicalInductorStream W eval (schedules Φ) P ↔
      IsLogicalInductorStream W eval Set.univ P := by
  refine ⟨fun safe => (floors.safety_iff_depth comp safe).mpr ?_, fun h T _ => h T trivial⟩
  exact ((floors.shrinks comp safe).narrows stays).depth (local_upside safe)
    (floors.consequences comp safe).1

/-- The quotes may change forever, even though the evidence is fixed. -/
theorem fixed_evidence_iff {s : Set World}
    (floors : Floors (.const s) eval) (comp : Computable₂ P) :
    IsLogicalInductorStream (.const s) eval (schedules Φ) P ↔
      IsLogicalInductorStream (.const s) eval Set.univ P :=
  floors.iff_of_persistent comp (fixed_range ..)

/-- **The remaining obstruction.** After computable traders have been
ruled out, failure is equivalent to arbitrarily late positions with
arbitrarily small risk, substantial range now and arbitrarily little
range later. The very same position is compared at both dates. -/
theorem Floors.gap_iff (floors : Floors W eval) (comp : Computable₂ P)
    (safe : IsLogicalInductorStream W eval (schedules Φ) P) :
    (¬ IsLogicalInductorStream W eval Set.univ P) ↔
      ∀ δ ε : ℚ, 0 < δ → 0 < ε → ∀ m, ∃ i ≥ m, ∃ q, Spread (W.atDay i) eval q 1 ∧
        (∀ w ∈ W.atDay i, -δ ≤ value (eval w) q - value (P i) q) ∧
        ¬ Spread (W.atDay i) eval q (1 / 2) ∧
        ∃ n ≥ i, Spread (W.atDay n) eval q ε := by
  constructor
  · intro fails δ ε pos fine m
    obtain ⟨d, hd, s, next⟩ := floors.shrinks comp safe ε fine
    by_contra missing
    apply fails
    apply (floors.safety_iff_depth comp safe).mpr
    refine Narrows.depth ?_ (local_upside safe) (floors.consequences comp safe).1
    refine ⟨min δ d, lt_min pos hd, max m s, fun i hi q width risk => ?_⟩
    by_contra wide
    have left := (le_max_left ..).trans hi
    have right := (le_max_right ..).trans hi
    exact missing ⟨i, left, q, width, fun w hw =>
      (neg_le_neg (min_le_left ..)).trans (risk w hw), wide,
      next i right _ width (fun w hw => (neg_le_neg (min_le_right ..)).trans (risk w hw))⟩
  intro gaps all
  obtain ⟨δ, pos, s, check⟩ := Depth.narrows (depth_of_li all)
  obtain ⟨i, late, q, width, risk, wide, _⟩ := gaps δ 1 pos one_pos s
  exact wide (check i late q width risk)

end Rati.LogicalInduction.Universal.Effective
