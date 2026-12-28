/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DelayedDecision

/-!
# The remaining probability of any error after a doubling time

At time `2^J` only the charges from check `J` onward can matter. They
sum to `δ / (J+1)`. This is also a bound for every later inspection,
including ones chosen from the observed data.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

open ProbDist MeasureTheory
namespace Dyadic

def remaining (δ : ℝ) (J : ℕ) := δ / ((J : ℝ)+1)

theorem remaining_limit (δ : ℝ) : Tendsto (remaining δ) atTop (𝓝 0) := by
  unfold remaining
  simpa [div_eq_mul_inv] using
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul δ

theorem hasSum_remaining {δ : ℝ} (hδ : 0 ≤ δ) (J : ℕ) :
    HasSum (fun j => budget δ (j+J)) (remaining δ J) := by
  have e (j : ℕ) : budget δ j = remaining δ j - remaining δ (j+1) := by
    unfold budget remaining
    rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
    field_simp
    ring
  have k := (hasSum_nat_add_iff' J).mpr (hasSum_budget hδ)
  have s : ∑ i ∈ Finset.range J, budget δ i = δ - remaining δ J := by
    simp_rw [e, Finset.sum_range_sub']
    simp [remaining]
  rw [s,sub_sub_cancel] at k
  exact k

variable {Θ E A : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {K : Channel Θ E ℝ} {f : Θ → A} {δ : ℝ}

/-- A tail estimate for events checked on a single observation stream. -/
theorem checks_after (p : ProbDist E ℝ) (hδ : 0 ≤ δ)
    {Q : ∀ j : ℕ, (Fin (2 ^ j) → E) → Prop}
    (h : ∀ j, (p.iid (2^j)).chance (Q j) ≤ budget δ j) (J : ℕ) :
    p.stream.real {x | ∃ j ≥ J, Q j (samplePrefix (2^j) x)} ≤ remaining δ J := by
  have hs := hasSum_remaining hδ J
  refine le_trans ?_ ((p.checks_le (sizes := fun j => 2^(j+J)) (Q := fun j => Q (j+J))
    hs.summable (fun j => h (j+J))).trans hs.tsum_eq.le)
  refine measureReal_mono ?_
  rintro x ⟨j,hj,hj'⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact ⟨i,hj'⟩

theorem safe_after {F : ∀ j : ℕ, (Fin (2 ^ j) → E) → Option A}
    (hδ : 0 ≤ δ)
    (h : ∀ θ j, ((K θ).iid (2^j)).chance
      (fun w => ∃ a, F j w = some a ∧ a ≠ f θ) ≤ budget δ j) (J : ℕ) :
    Safe K f (Decision.delay (hold none F) (2 ^ J)) (remaining δ J) := by
  intro θ
  refine le_trans ?_ (checks_after (K θ) hδ
    (Q := fun j w => ∃ a, F j w = some a ∧ a ≠ f θ) (h θ) J)
  refine measureReal_mono ?_
  rintro x ⟨n,a,ha,hne⟩
  rw [Decision.delay] at ha
  split at ha
  · rename_i hn
    rw [hold_prefix _ _ (by have := Nat.one_le_two_pow (n := J); omega)] at ha
    exact ⟨Nat.log 2 n,Nat.le_log_of_pow_le one_lt_two hn,a,ha,hne⟩
  contradiction

end Dyadic

end Rati.Learning.Classification
