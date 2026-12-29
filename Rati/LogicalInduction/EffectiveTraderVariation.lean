/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderGuarantee
import Rati.LogicalInduction.UniversalRadius

/-!
# What recognizable floors force on their own

Eventual respect for every floor and finite variation already follow
from a cap on guaranteed gains. A floor violation can be leveraged
without risk. The variation test finishes with the same profit in every
world. Neither argument requires identifying a possible winning world.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {T : Trader Φ ℚ} {allowed : ℕ → Set (Portfolio Φ ℚ)}

private theorem guaranteed_respects {i s : ℕ} {K : ℚ} (one : 1 ≤ K)
    (bound : ∀ T : Trader Φ ℚ, (∀ t < s, T t = 0) → ∀ n : ℕ,
      (∀ j ≤ n, ∀ w ∈ W.atDay j, -1 ≤ worldProfit P eval T w j) →
      ∀ d : ℚ, (∀ w ∈ W.atDay n, d ≤ worldProfit P eval T w n) → d ≤ K)
    (hi : s ≤ i) : Respects (W.atDay i) eval (P i) := by
  intro q b low _
  by_contra! cheap
  let c := (K + 1) / (b - value (P i) q)
  let T : Trader Φ ℚ := fun j => if j = i then c • q else 0
  have late (j) (hj : j < i) : T j = 0 := ite_eq_right hj.ne
  have gain (w) (hw : w ∈ W.atDay i) : K + 1 ≤ worldProfit P eval T w i := by
    rw [worldProfit, sum_range_succ, sum_eq_zero (fun j hj =>
      show dayProfit P eval T w j = 0 from by
        rw [dayProfit, late j (mem_range.mp hj), portfolioProfit_zero]), zero_add]
    change K + 1 ≤ portfolioProfit P eval (if i = i then c • q else 0) w i
    rw [ite_eq_left rfl, portfolioProfit_smul, profit_value]
    have pos := sub_pos.mpr cheap
    have eq : c * (b - value (P i) q) = K + 1 := div_mul_cancel₀ _ pos.ne'
    exact eq.symm.le.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (low _ hw) _) (by unfold c; positivity))
  refine (lt_add_one K).not_ge (bound T (fun j hj => late j (hj.trans_le hi)) i ?_ _ gain)
  intro j hj w hw
  rcases hj.eq_or_lt with rfl | before
  · exact le_trans (by linarith : -1 ≤ K + 1) (gain _ hw)
  rw [quiet late before]
  norm_num

theorem Guaranteed.consequences (bound : Guaranteed W eval P) :
    (∃ m, ∀ i ≥ m, Respects (W.atDay i) eval (P i)) ∧ FiniteVariation W eval P := by
  obtain ⟨m, K, one, cap⟩ := bound
  have ok : ∀ i ≥ m, Respects (W.atDay i) eval (P i) :=
    fun _ hi => guaranteed_respects one cap hi
  have marks (i) (hi : m ≤ i) (q) (narrow : Spread (W.atDay i) eval q 1)
      (w) (hw : w ∈ W.atDay i) : -1 ≤ value (eval w) q - value (P i) q := by
    have upper := ok i hi (-q) (-(value (eval w) q + 1)) (fun v hv => by
      rw [value_neg]
      linarith [narrow v hv w hw]) ⟨w, hw⟩
    rw [value_neg] at upper
    linarith
  refine ⟨⟨m, ok⟩, m, K, fun n hn _ H width => ?_⟩
  obtain ⟨T, late, risk, pays⟩ := variation_capture P H hn width marks
  exact cap T late n risk _ (fun w _ => (pays w).symm.le)

variable [Primcodable Φ]

theorem local_upside (safe : IsLogicalInductorStream W eval (schedules Φ) P) (n : ℕ) :
    FiniteUpside (W.atDay n) eval Set.univ :=
  finiteUpside_of_one_day (P := P) (allowed := fun _ => Set.univ)
    (fun i q _ => safe _ (one_day i q)) n

theorem Floors.consequences (floors : Floors W eval) (comp : Computable₂ P)
    (safe : IsLogicalInductorStream W eval (schedules Φ) P) :
    (∃ m, ∀ i ≥ m, Respects (W.atDay i) eval (P i)) ∧ FiniteVariation W eval P := by
  by_cases live : ∀ n, (W.atDay n).Nonempty
  · exact (guaranteed_bound live comp floors safe).consequences
  obtain ⟨n, gone⟩ := not_forall.mp live
  exact ⟨⟨n, fun _ hi _ _ _ h => (gone (h.mono (W.anti hi))).elim⟩,
    n, 0, fun _ hi h => (gone (h.mono (W.anti hi))).elim⟩

/-- With effective prices and enumerable floors, only the depth
condition can still distinguish the two safety requirements. -/
theorem Floors.safety_iff_depth (floors : Floors W eval) (comp : Computable₂ P)
    (safe : IsLogicalInductorStream W eval (schedules Φ) P) :
    IsLogicalInductorStream W eval Set.univ P ↔ Depth W eval P :=
  ⟨depth_of_li, fun depth => unrestricted_iff.mpr
    ⟨local_upside safe, depth, (floors.consequences comp safe).2⟩⟩

end Rati.LogicalInduction.Universal.Effective
