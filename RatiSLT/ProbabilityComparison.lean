/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.HighProbability
import RatiSLT.Empirical

/-! # Comparing a random statistic to its typical scale

An order in probability suffices to replace a random scale by a
deterministic one in a test for negligibility or divergence. The
numerator can depend arbitrarily on the same observations.
-/

noncomputable section
namespace Rati.SLT.HasRateInProbability
open MeasureTheory Rati.Learning Filter Asymptotics
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} {X : ℕ × Ω → ℝ}

theorem eventually (h : HasRateInProbability P Y r)
    {p : ℕ × Ω → Prop} (he : ∀ a > (0 : ℝ), ∀ b > (0 : ℝ),
      ∀ᶠ z in highProbability P atTop, a * r z.1 ≤ Y z.1 z.2 → Y z.1 z.2 ≤ b * r z.1 → p z) :
    ∀ᶠ z in highProbability P atTop, p z := by
  apply highProbability.of_confidence
  intro ε hε
  obtain ⟨a, ha, b, hb, hu⟩ := h ε hε
  refine ⟨fun z => a * r z.1 ≤ Y z.1 z.2 ∧ Y z.1 z.2 ≤ b * r z.1, ?_,
    (he a ha b hb).mono fun _ h' hs => h' hs.1 hs.2⟩
  filter_upwards [hu] with n hn
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le).mp hn

theorem pos (h : HasRateInProbability P Y r) (hr : ∀ᶠ n in atTop, 0 < r n) :
    ∀ᶠ z in highProbability P atTop, 0 < Y z.1 z.2 := by
  refine h.eventually fun a ha _ _ => ?_
  filter_upwards [(highProbability.fst P _).eventually hr] with z hz hlo _
  exact (mul_pos ha hz).trans_le hlo

theorem small_product (h : HasRateInProbability P Y r) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hx : ∀ᶠ z in highProbability P atTop, 0 ≤ X z)
    (ht : Tendsto (fun z => X z * r z.1) (highProbability P atTop) (𝓝 0)) :
    Tendsto (fun z => X z * Y z.1 z.2) (highProbability P atTop) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ he => ?_, fun ε hε => ?_⟩
  · filter_upwards [hx, h.pos hr] with z hz hy
    exact he.trans_le (mul_nonneg hz hy.le)
  · refine h.eventually fun _ _ b hb => ?_
    filter_upwards [hx, ht.eventually (gt_mem_nhds (div_pos hε hb))] with z hz ht' _ hhi
    refine (mul_le_mul_of_nonneg_left hhi hz).trans_lt ?_
    rw [mul_left_comm, ← lt_div_iff₀' hb]
    exact ht'

private theorem ratio_le {x y c t : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (ht : 0 < t) (h : c * t ≤ y) : x / y ≤ x / t / c := by
  rw [div_div]
  exact div_le_div_of_nonneg_left hx (by positivity) (by rwa [mul_comm])

theorem ratio_zero_iff (h : HasRateInProbability P Y r) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hx : ∀ᶠ z in highProbability P atTop, 0 ≤ X z) :
    Tendsto (fun z => X z / Y z.1 z.2) (highProbability P atTop) (𝓝 0) ↔
      Tendsto (fun z => X z / r z.1) (highProbability P atTop) (𝓝 0) := by
  have ht := (highProbability.fst P _).eventually hr
  constructor
  · intro he
    refine tendsto_order.mpr ⟨fun _ hn => ?_, fun ε hε => ?_⟩
    · filter_upwards [hx, ht] with z hz hp
      exact hn.trans_le (div_nonneg hz hp.le)
    · refine h.eventually fun _ _ b hb => ?_
      filter_upwards [hx, h.pos hr, he.eventually (gt_mem_nhds (mul_pos hε (inv_pos.mpr hb)))]
        with z hz hp he' _ hhi
      exact (ratio_le hz (inv_pos.mpr hb) hp ((inv_mul_le_iff₀ hb).mpr hhi)).trans_lt
        ((div_lt_iff₀ (inv_pos.mpr hb)).mpr he')
  · intro he
    refine tendsto_order.mpr ⟨fun _ hn => ?_, fun ε hε => ?_⟩
    · filter_upwards [hx, h.pos hr] with z hz hp
      exact hn.trans_le (div_nonneg hz hp.le)
    · refine h.eventually fun a ha _ _ => ?_
      filter_upwards [hx, ht, he.eventually (gt_mem_nhds (mul_pos hε ha))]
        with z hz hp he' hlo _
      exact (ratio_le hz ha hp hlo).trans_lt ((div_lt_iff₀ ha).mpr he')

theorem ratio_top_iff (h : HasRateInProbability P Y r) (hr : ∀ᶠ n in atTop, 0 < r n)
    (hx : ∀ᶠ z in highProbability P atTop, 0 ≤ X z) :
    Tendsto (fun z => X z / Y z.1 z.2) (highProbability P atTop) atTop ↔
      Tendsto (fun z => X z / r z.1) (highProbability P atTop) atTop := by
  have ht := (highProbability.fst P _).eventually hr
  constructor
  · intro he
    refine tendsto_atTop.mpr fun M => h.eventually fun a ha _ _ => ?_
    filter_upwards [hx, ht, he.eventually (eventually_ge_atTop (M / a))] with z hz hp he' hlo _
    exact (div_le_div_iff_of_pos_right ha).mp (he'.trans (ratio_le hz ha hp hlo))
  · intro he
    refine tendsto_atTop.mpr fun M => h.eventually fun _ _ b hb => ?_
    filter_upwards [hx, h.pos hr, he.eventually (eventually_ge_atTop (M / b⁻¹))]
      with z hz hp he' _ hhi
    exact (div_le_div_iff_of_pos_right (inv_pos.mpr hb)).mp
      (he'.trans (ratio_le hz (inv_pos.mpr hb) hp ((inv_mul_le_iff₀ hb).mpr hhi)))

end Rati.SLT.HasRateInProbability
