/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionReuse

/-!
# A changing concept with bounded local search cost

Conditioning on loss at most 1/n gives success probability at least
exp(-1) per local query. The volume hypothesis ensures that these
regions have positive prior mass eventually. This identifies the
required resource, a cheap conditional sampler. The set alone gives
no procedure for sampling it.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open MeasureTheory Filter SingularLearningTheory Search
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S A : Set W}
  {K : W → ℝ} {l m : ℝ}

def regionAt (S : Set W) (K : W → ℝ) (n : ℕ) := S ∩ {w | K w ≤ (n:ℝ)⁻¹}

namespace Volume

variable (h : Volume μ S K l m)
include h

/-- A measurable positive-mass submarket contributes its actual
partition function to the unnormalized global evidence. -/
def restrict (h : Volume μ S K l m) (sub : A ⊆ S) (ha : MeasurableSet A) (hp : μ A ≠ 0) :
    Concept (Z μ S K) where
  mass := Z μ A K
  law := by
    have hf := ne_top_of_le_ne_top h.finite (measure_mono sub)
    have hn : ∀ w ∈ A, 0 ≤ K w := fun w hw => h.nonneg w (sub hw)
    have : NeZero (μ.restrict A) := ⟨mt Measure.restrict_eq_zero.mp hp⟩
    exact ⟨fun n => integral_exp_pos (kernel ha hf h.measurable hn (Nat.cast_nonneg n)),
      fun n => decreasing ha hf h.measurable hn (Nat.cast_nonneg n) (by exact_mod_cast n.le_succ)⟩
  part n := setIntegral_mono_set (kernel h.region h.finite h.measurable h.nonneg
    (Nat.cast_nonneg n)) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Eventually.of_forall sub)

theorem positive_region : ∀ᶠ n in atTop, μ (regionAt S K n) ≠ 0 := by
  obtain ⟨B, _, hb⟩ := h.law.2.exists_pos
  have t := (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually hb.bound, t.eventually (Ioo_mem_nhdsGT (zero_lt_one' ℝ))]
    with n hn hi
  have hl := llcScale_pos (lam := l) (theta := m) hi
  change ‖llcScale l m (n:ℝ)⁻¹‖ ≤ B * ‖sublevelVol μ S K (n:ℝ)⁻¹‖ at hn
  intro e
  change μ (S ∩ {w | K w ≤ (n:ℝ)⁻¹}) = 0 at e
  rw [sublevelVol, e, ENNReal.toReal_zero, norm_zero, mul_zero] at hn
  exact (norm_pos_iff.mpr hl.ne').not_ge hn

theorem region_budget {n : ℕ} (hp : μ (regionAt S K n) ≠ 0) :
    ∃ u : Concept (Z μ S K), u.mass = Z μ (regionAt S K n) K ∧
      effort u.mass n ≤ Real.exp 1 := by
  let T := regionAt S K n
  have ha : MeasurableSet T := h.region.inter (measurableSet_le h.measurable measurable_const)
  have sub : T ⊆ S := Set.inter_subset_left
  let u := h.restrict sub ha hp
  have hf := ne_top_of_le_ne_top h.finite (measure_mono sub)
  have hn : ∀ w ∈ T, 0 ≤ K w := fun w hw => h.nonneg w (sub hw)
  have : IsFiniteMeasure (μ.restrict T) := ⟨by simpa using hf.lt_top⟩
  refine ⟨u, rfl, ?_⟩
  have lo : ∫ _w in T, Real.exp (-1) ∂μ ≤ Z μ T K n := by
    apply setIntegral_mono_on (integrable_const _) (kernel ha hf h.measurable hn
      (Nat.cast_nonneg n)) ha
    intro w hw
    apply Real.exp_le_exp.mpr
    have z := mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have b : (n:ℝ)*(n:ℝ)⁻¹ ≤ 1 := mul_inv_le_one
    exact neg_le_neg (z.trans b)
  rw [setIntegral_const, smul_eq_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), mul_comm _ (Real.exp 1)] at lo
  rw [effort, div_le_iff₀ (u.law.pos n)]
  change Z μ T K 0 ≤ _
  rw [initial]
  exact lo

/-- The possible speedup from a native, unit-cost sampler can diverge.
This says nothing about its setup cost or the work of locating the set. -/
theorem changing (zero : (μ.restrict S) {w | K w = 0} = 0) :
    ∃ A : ℕ → Concept (Z μ S K),
      (∀ᶠ n in atTop, (A n).mass = Z μ (regionAt S K n) K ∧
        effort (A n).mass n ≤ Real.exp 1) ∧
      Tendsto (fun n => (A n).prior / (A n).share n) atTop (𝓝 0) := by
  classical
  have a (n : ℕ) : ∃ u : Concept (Z μ S K), μ (regionAt S K n) ≠ 0 →
      u.mass = Z μ (regionAt S K n) K ∧ effort u.mass n ≤ Real.exp 1 := by
    by_cases e : μ (regionAt S K n) ≠ 0
    · obtain ⟨u, hu⟩ := h.region_budget e
      exact ⟨u, fun _ => hu⟩
    · exact ⟨full h.evidence, fun k => (e k).elim⟩
  choose A hA using a
  have b := h.positive_region.mono hA
  refine ⟨A, b, ?_⟩
  have c := h.limit
  rw [Measure.real, zero, ENNReal.toReal_zero] at c
  have u := (c.div_const (Z μ S K 0)).const_mul (Real.exp 1)
  rw [zero_div, mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · exact Eventually.of_forall fun n =>
      (div_pos (A n).prior_pos ((A n).share_pos n)).le
  filter_upwards [b] with n hn
  rw [← (A n).relative, div_eq_mul_inv,
    show effort (Z μ S K) n = Z μ S K 0 / Z μ S K n by rfl, inv_div]
  exact mul_le_mul_of_nonneg_right hn.2 (div_pos (h.evidence.pos n) (h.evidence.pos 0)).le

end Volume

end Rati.SLT.Disclosure
