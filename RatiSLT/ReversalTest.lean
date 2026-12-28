/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreAgreement

/-! # Testing a proposed reversal rule

A rule works at all positive critical scales precisely when
the limsup of its selected risks is at most the harmonic mean.
At the least common cap this forces the rule itself, up to
a vanishing discrepancy in scaled odds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
open Selection
variable {B S : ℕ → ℝ} {R : ℕ → Ω → ℝ} {a b : ℝ}

theorem effective_strict : StrictMonoOn effective (Ici 0) := by
  intro x hx y hy hxy
  rw [← crossover_scale hx, ← crossover_scale hy]
  exact adaptiveScale_strict (crossover_pos hy).le (crossover_pos hx).le
    (crossover_strict hx hy hxy)

theorem effective_continuous : ContinuousOn effective (Ici 0) :=
  normalComparison.report.continuous.comp (continuousOn_id.div_const 2)
    fun _ hx => div_nonneg (mem_Ici.mp hx) two_pos.le

theorem policy_approx (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (hr : ∀ᶠ n in atTop, Allowed (B n) (R n))
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c)) :
    (∀ᶠ n in atTop, 0 < selectedRisk P D Y n (R n)) ∧
    Tendsto (fun n => ModelEffect.fraction (time (D n) * S n) (selectedRisk P D Y n (R n)) -
      policyMean P D Y n (R n) (S n)) atTop (𝓝 0) := by
  obtain ⟨h, hv⟩ := policy_bounds_along hx hd ht hb hr hs he
  refine ⟨?_, ?_⟩
  · filter_upwards [h, hr] with n hn hr'
    rw [selectedRisk_eq P D Y n (fun ω => (hr'.2 ω).1)]
    exact div_pos (mul_pos (time_pos _) hn.base) hn.mass
  refine (ModelEffect.small_error h hv).congr' ?_
  filter_upwards [hr] with n hn
  rw [selectedRisk_eq P D Y n (fun ω => (hn.2 ω).1), ModelEffect.fraction_scale _ (time_pos _)]
  rfl

private theorem compare_fraction {X Z : ℕ → ℝ}
    (hx : ∀ᶠ n in atTop, 0 < X n) (hz : ∀ᶠ n in atTop, 0 ≤ Z n)
    (hc : 0 < c) (he : Tendsto Z atTop (𝓝 c)) (ha : 0 < a) :
    (∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      ModelEffect.fraction c a + δ ≤ ModelEffect.fraction (Z n) (X n)) ↔
      ∃ b ∈ Ioo 0 a, ∀ᶠ n in atTop, X n ≤ b := by
  have ht (x : ℝ) (hp : 0 < x) : Tendsto (fun n => ModelEffect.fraction (Z n) x)
      atTop (𝓝 (ModelEffect.fraction c x)) := he.div (he.const_add _) (by positivity)
  constructor
  · rintro ⟨δ, hδ, hu⟩
    have hl : Tendsto (ModelEffect.fraction c) (𝓝[<] a) (𝓝 (ModelEffect.fraction c a)) :=
      tendsto_const_nhds.div (((show Tendsto id (𝓝[<] a) (𝓝 a) from
        tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 2).add_const c) (by positivity)
    obtain ⟨b, hb, hba, he'⟩ := (((show ∀ᶠ b in 𝓝[<] a, 0 < b from
      (lt_mem_nhds ha).filter_mono nhdsWithin_le_nhds)).and
      ((show ∀ᶠ b in 𝓝[<] a, b < a from self_mem_nhdsWithin).and
        (hl.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))))).exists
    refine ⟨b, ⟨hb, hba⟩, ?_⟩
    filter_upwards [hu, hz, (ht b hb).eventually (gt_mem_nhds he')] with n hn hn' h₁
    by_contra! hh
    exact h₁.not_ge (hn.trans (div_le_div_of_nonneg_left hn' (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_left hh.le zero_le_two) _)))
  rintro ⟨b, ⟨hb, hba⟩, hu⟩
  have hh : ModelEffect.fraction c a < ModelEffect.fraction c b :=
    div_lt_div_of_pos_left hc (by positivity) (by linarith only [hba])
  obtain ⟨d, hd, hd'⟩ := exists_between hh
  refine ⟨d - ModelEffect.fraction c a, sub_pos.mpr hd, ?_⟩
  filter_upwards [hu, hz, hx, (ht b hb).eventually (lt_mem_nhds hd')] with n hn hn' hp h₁
  rw [add_sub_cancel]
  exact h₁.le.trans (div_le_div_of_nonneg_left hn' (by positivity)
    (add_le_add_left (mul_le_mul_of_nonneg_left hn zero_le_two) _))


private theorem margin_iff {X Z U : ℕ → ℝ} (h : Tendsto X atTop (𝓝 a))
    (he : Tendsto (fun n => U n - Z n) atTop (𝓝 0)) :
    (∃ δ > (0 : ℝ), ∀ᶠ n in atTop, X n + δ ≤ Z n) ↔
      ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, a + δ ≤ U n := by
  have ht := (h.sub_const a).add he
  rw [sub_self, zero_add] at ht
  constructor
  · rintro ⟨δ, hδ, hu⟩
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    filter_upwards [hu, ht.eventually (lt_mem_nhds (neg_neg_of_pos (half_pos hδ)))]
      with n hn hn'
    linarith only [hn, show -(δ / 2) < X n - a + (U n - Z n) from hn']
  rintro ⟨δ, hδ, hu⟩
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hu, ht.eventually (gt_mem_nhds (half_pos hδ))] with n hn hn'
  linarith only [hn, show X n - a + (U n - Z n) < δ / 2 from hn']

/-- A test for a given policy, even when neither the normalized
budget nor the selected risk converges. -/
theorem reversal_test (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n) (hm : ∀ n, Measurable (R n))
    (hr : ∀ᶠ n in atTop, Allowed (B n) (R n))
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c)) :
    (∃ δ > (0 : ℝ), ∀ᶠ n in atTop,
      policyAverage P D Y n (R n) (S n) + δ ≤ policyMean P D Y n (R n) (S n)) ↔
      ∃ b ∈ Ioo 0 (effective c), ∀ᶠ n in atTop, selectedRisk P D Y n (R n) ≤ b := by
  have hi := policyAverage_limit hx hd ht hs hc he hm (hr.mono fun _ hi ω => (hi.2 ω).1)
  rw [gaussianEffect_eq] at hi
  obtain ⟨hp, hu⟩ := policy_approx hx hd ht hb hr hs he
  exact (margin_iff hi hu).trans (compare_fraction hp
    (hs.mono fun _ hn => mul_nonneg (time_pos _).le hn) hc he
      (zero_lt_one.trans (effective_mem hc.le).1))

theorem reversesAll_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n) (hm : ∀ n, Measurable (R n))
    (hr : ∀ᶠ n in atTop, Allowed (B n) (R n)) :
    ReversesAll P D Y B R ↔
      ∀ b > effective 0, ∀ᶠ n in atTop, selectedRisk P D Y n (R n) < b := by
  constructor
  · intro h b hb'
    have hl := (effective_continuous 0 self_mem_Ici).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    obtain ⟨c, hc, hca⟩ := ((show ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c from self_mem_nhdsWithin).and
      (hl.eventually (gt_mem_nhds hb'))).exists
    have he : Tendsto (fun n => time (D n) * (c / time (D n))) atTop (𝓝 c) :=
      tendsto_const_nhds.congr fun n => (mul_div_cancel₀ _ (time_pos _).ne').symm
    have hs : ∀ᶠ n in atTop, 0 ≤ c / time (D n) :=
      Eventually.of_forall fun _ => (div_pos hc (time_pos _)).le
    obtain ⟨d, hd', hu⟩ := (reversal_test hx hd ht hb hm hr hs hc he).mp (h.2.2 c hc _ hs he)
    exact hu.mono fun _ hn => hn.trans_lt (hd'.2.trans hca)
  intro h
  refine ⟨hm, hr, fun c hc S hs he => (reversal_test hx hd ht hb hm hr hs hc he).mpr ?_⟩
  obtain ⟨b, hb', hbc⟩ := exists_between (effective_strict self_mem_Ici hc.le hc)
  exact ⟨b, ⟨(zero_lt_one.trans (effective_mem le_rfl).1).trans hb', hbc⟩,
    (h b hb').mono fun _ hn => hn.le⟩

theorem boundary_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n) (hm : ∀ n, Measurable (R n))
    (hr : ∀ᶠ n in atTop, Allowed (B n) (R n))
    (hw : Tendsto (fun n => root (D n) * B n) atTop (𝓝 (crossover 0))) :
    ReversesAll P D Y B R ↔ AgreesWithScore P D Y B (crossover 0) R := by
  have ha := (crossover_pos (c := 0) le_rfl).le
  rw [reversesAll_iff hx hd ht hb hm hr, ← score_agreement hx hd ht hb ha hw hr,
    crossover_scale le_rfl]
  refine ⟨fun h => tendsto_order.mpr ⟨fun a h' => ?_, h⟩,
    fun h b hb' => h.eventually (gt_mem_nhds hb')⟩
  have hu : ∀ᶠ n in atTop, 0 ≤ root (D n) * B n :=
    hb.mono fun _ hi => mul_nonneg (root_pos _).le hi
  have hl := minimumRisk_along hx hd ht hu
    ((adaptiveScale_continuous _ ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hw, hu⟩))
  rw [crossover_scale le_rfl] at hl
  filter_upwards [hb, hr, hl.eventually (lt_mem_nhds h')] with n hn hr' hi
  exact hi.trans_le (minimumRisk_le (hx n) hn hr')

end Rati.SLT.DiscountProbe.Local
