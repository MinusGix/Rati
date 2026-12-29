/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LocallyRare
import Rati.Learning.OccupationMeasure

/-! # Ordinary averages when information grows slowly

If a report changes little on every bounded interval of the clock,
and multiplying the sample size by a constant gains bounded clock
time, almost all earlier reports are close to the current one.
This is a pathwise condition. No independence or stationarity of
the reports is required.
-/

noncomputable section
namespace Rati.Learning.Tube
open MeasureTheory Filter Set Occupation
open scoped Topology

variable {E F : Type*} [MetricSpace E] [MetricSpace F] {T : ℕ → ℝ}
  {X Y : ℕ → E} {f : E → F} {a : E} {p : ℕ → Prop} {ε : ℝ}

/-- Vanishing oscillation on every interval of bounded clock length. -/
def Stable (T : ℕ → ℝ) (X : ℕ → E) :=
  ∀ C : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + C →
    dist (X n) (X i) < ε

namespace Stable
variable (h : Stable T X)
include h

theorem transfer (he : Tendsto (fun n => dist (Y n) (X n)) atTop (𝓝 0)) :
    Stable T Y := by
  intro C ε hε
  have hp := div_pos hε (by norm_num : (0 : ℝ) < 3)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds hp))
  filter_upwards [h C _ hp, eventually_ge_atTop N] with i hi hi' n hn hu
  apply lt_of_le_of_lt (dist_triangle (Y n) (X n) (Y i))
  have hd := dist_triangle (X n) (X i) (Y i)
  rw [dist_comm (X i)] at hd
  linarith only [hd, hi n hn hu, hN i hi', hN n (hi'.trans hn)]

theorem mapOn {s : Set E} (hx : ∀ i, X i ∈ s) (hf : UniformContinuousOn f s) :
    Stable T (f ∘ X) := by
  intro C ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hf ε hε
  filter_upwards [h C δ hδ] with i hi n hn hu using hd _ (hx n) _ (hx i) (hi n hn hu)

theorem map (hf : UniformContinuous f) : Stable T (f ∘ X) :=
  h.mapOn (fun _ => mem_univ _) hf.uniformContinuousOn

theorem dwell (ha : MapClusterPt a atTop X)
    (hs : ∃ s ∈ 𝓝 a, ∀ᶠ i in atTop, X i ∈ s → p i) : Dwell T p := by
  obtain ⟨s, hs, hp⟩ := hs
  obtain ⟨ε, he, hh⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨j, hj⟩ := eventually_atTop.mp hp
  intro C
  have hf := mapClusterPt_iff_frequently.mp ha _ (Metric.ball_mem_nhds a (half_pos he))
  refine (hf.and_eventually ((h C _ (half_pos he)).and (eventually_ge_atTop j))).mono
    fun i hi n hn hu => ?_
  exact hj _ (hi.2.2.trans hn) (hh (Metric.mem_ball.mpr ((dist_triangle _ (X i) _).trans_lt
    ((add_lt_add (hi.2.1 n hn hu) (Metric.mem_ball.mp hi.1)).trans_eq (add_halves ε)))))

variable (hc : Clock T) (hg : BoundedGain T)
include hc hg

theorem recent (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ i ≤ n, (i : ℝ) ≤ n * δ ∧
      ∀ j ∈ Ico i n, dist (X j) (X n) < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have h₀ := (one_div_pos.mpr hδ).trans hK
  have hk : 0 < K := by exact_mod_cast h₀
  have hv : Tendsto (fun n : ℕ => n / K) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b * K)] with n hn using (Nat.le_div_iff_mul_le hk).mpr hn
  obtain ⟨C, hC⟩ := hg (K + 1)
  obtain ⟨j, hj⟩ := eventually_atTop.mp (h C _ hε)
  filter_upwards [hv.eventually hC, hv.eventually (eventually_ge_atTop (max j K))] with n hn hi
  let i := n / K
  have hni : n ≤ (K + 1) * i := by
    rw [add_mul, one_mul]
    have hh := Nat.lt_mul_div_succ n hk
    rw [mul_add, mul_one] at hh
    exact hh.le.trans (Nat.add_le_add_left (le_trans (le_max_right _ _) hi) _)
  refine ⟨i, Nat.div_le_self _ _, Nat.cast_div_le.trans ?_, fun m hm => ?_⟩
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ h₀).mpr
      ((div_lt_iff₀' hδ).mp hK)).le (Nat.cast_nonneg _)
  rw [dist_comm]
  exact hj m (((le_max_left _ _).trans hi).trans hm.1) n hm.2.le
    (((hc.mono hni).trans hn).trans (add_le_add (hc.mono hm.1) le_rfl))

theorem exceptional (hε : 0 < ε) :
    Tendsto (fun n => fraction count (fun i => ε ≤ dist (X i) (X n)) n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (fraction_mem count_weights.nonneg _ n).1, fun b hb => ?_⟩
  filter_upwards [h.recent hc hg hε (half_pos hb), eventually_gt_atTop (0 : ℕ)] with n hn hp
  obtain ⟨i, hi, he, hh⟩ := hn
  refine (fraction_off count_weights.nonneg hi
    (p := fun j => ε ≤ dist (X j) (X n)) (fun j hj => (hh j hj).not_ge)).trans_lt ?_
  rw [mass_count, mass_count, div_lt_iff₀' (Nat.cast_pos.mpr hp)]
  exact he.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hb) (Nat.cast_pos.mpr hp))

omit h in
theorem tracking {Z : ℕ → ℝ} (hz : Stable T Z)
    (hb : ∃ C, ∀ i j, dist (Z i) (Z j) ≤ C) :
    Tendsto (fun n => mean count Z n - Z n) atTop (𝓝 0) := by
  classical
  obtain ⟨B, hb⟩ := hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := (hz.exceptional hc hg (half_pos hε)).const_mul B
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε)),
    count_weights.positive] with n hh hn
  let p := fun j => ε / 2 ≤ dist (Z j) (Z n)
  have hl : |mean count Z n - Z n| ≤ ε / 2 + B * fraction count p n := by
    have hc' (v : ℝ) : mean count (fun _ => v) n = v := by
      rw [mean, ← Finset.sum_mul, ← mass, mul_div_cancel_left₀ _ hn.ne']
    conv_lhs => rw [← hc' (Z n), ← mean_sub]
    conv_rhs => rw [← hc' (ε / 2)]
    unfold fraction mean
    rw [abs_div, abs_of_pos hn, ← mul_div_assoc, ← add_div, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ hn.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simp only [count, one_mul, ← Real.dist_eq]
    split
    · rw [mul_one]
      exact (hb _ _).trans (le_add_of_nonneg_left (half_pos hε).le)
    · next h' => rw [mul_zero, add_zero]; exact le_of_not_ge h'
  rw [Real.dist_eq, sub_zero]
  exact hl.trans_lt ((add_lt_add_right hh _).trans_eq (add_halves ε))

/-- Any decision that is locally constant with opposite values at two
cluster points has every possible subsequential frequency by count. -/
theorem all {b : E} {P : E → Prop} (ha : MapClusterPt a atTop X) (hb : MapClusterPt b atTop X)
    (hp : ∀ᶠ x in 𝓝 a, P x) (hn : ∀ᶠ x in 𝓝 b, ¬ P x) :
    AllFrequencies count (fun i => P (X i)) :=
  (h.dwell ha ⟨_, hp, Eventually.of_forall fun _ hh => hh⟩).all
    (h.dwell hb ⟨_, hn, Eventually.of_forall fun _ hh => hh⟩) hc hg

theorem off {φ : ℕ → ℕ} {P : E → Prop} (ht : Tendsto φ atTop atTop)
    (ha : Tendsto (X ∘ φ) atTop (𝓝 a)) (hp : ∀ᶠ x in 𝓝 a, ¬ P x) :
    Tendsto (fraction count (fun i => P (X i)) ∘ φ) atTop (𝓝 0) := by
  obtain ⟨ε, he, hh⟩ := Metric.mem_nhds_iff.mp hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((h.exceptional hc hg (half_pos he)).comp ht)
    (Eventually.of_forall fun _ => (fraction_mem count_weights.nonneg _ _).1) ?_
  filter_upwards [Metric.tendsto_nhds.mp ha _ (half_pos he)] with n hn
  refine fraction_mono count_weights.nonneg (fun i hi => le_of_not_gt fun hd => ?_) _
  exact hh (Metric.mem_ball.mpr ((dist_triangle _ (X (φ n)) _).trans_lt
    ((add_lt_add hd hn).trans_eq (add_halves ε)))) hi

theorem on {φ : ℕ → ℕ} {P : E → Prop} (ht : Tendsto φ atTop atTop)
    (ha : Tendsto (X ∘ φ) atTop (𝓝 a)) (hp : ∀ᶠ x in 𝓝 a, P x) :
    Tendsto (fraction count (fun i => P (X i)) ∘ φ) atTop (𝓝 1) := by
  have hn := h.off hc hg (P := fun x => ¬ P x) ht ha (hp.mono fun _ hx => not_not.mpr hx)
  have he := hn.const_sub 1
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [ht.eventually count_weights.positive] with n hn
  rw [Function.comp_apply, Function.comp_apply, fraction_compl hn, sub_sub_cancel]

end Stable

variable [MeasurableSpace E]

def countLaw (X : ℕ → E) (n : ℕ) : ProbabilityMeasure E :=
  ⟨(sample count n).map X, inferInstance⟩

def pointLaw (a : E) : ProbabilityMeasure E := ⟨Measure.dirac a, inferInstance⟩

/-- Along any subsequence where the current report converges, its entire
empirical distribution converges weakly to the point mass there. -/
theorem Stable.law [BorelSpace E] (h : Stable T X) (hc : Clock T) (hg : BoundedGain T)
    {φ : ℕ → ℕ} (ht : Tendsto φ atTop atTop) (ha : Tendsto (X ∘ φ) atTop (𝓝 a)) :
    Tendsto (countLaw X ∘ φ) atTop (𝓝 (pointLaw a)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨B, hb⟩ ⟨K, hk⟩
  have he := (h.map hk.uniformContinuous).tracking hc hg
    ⟨B, fun _ _ => hb _ _⟩
  have hh := (he.comp ht).add ((hk.continuous.tendsto a).comp ha)
  rw [zero_add] at hh
  change Tendsto (fun n => ∫ x, f x ∂(sample count (φ n)).map X) atTop
    (𝓝 (∫ x, f x ∂Measure.dirac a))
  rw [integral_dirac]
  refine hh.congr' ?_
  filter_upwards [ht.eventually count_weights.positive] with n hn
  rw [integral_map Measurable.of_discrete.aemeasurable hk.continuous.aestronglyMeasurable,
    sample_integral count_weights hn]
  exact sub_add_cancel _ _

end Rati.Learning.Tube
