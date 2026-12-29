/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountTracking
import Rati.Learning.ClockWeights

/-! # Common limits at the ends of long blocks

If a report remains near one value throughout a block and nearly
all prior weight lies in that block, the current report and its
weighted empirical law have a common limit. The choice of blocks is
separate from the weighting, so the results apply simultaneously to
many time scales and many reports.
-/

noncomputable section
namespace Rati.Learning.Occupation
open MeasureTheory Filter Set Tube
open scoped ENNReal Topology

variable {w : ℕ → ℝ} {p : ℕ → Prop} {E F : Type*} [MetricSpace E] [MetricSpace F]
  {X : ℕ → E} {Y : ℕ → F} {a : E} {b : F} {f : E → F} {ε : ℝ}

theorem AllFrequencies.of_clusters (hw : Weights w) (hb : ∀ i, w i ≤ 1)
    (h₀ : MapClusterPt 0 atTop (fraction w p)) (h₁ : MapClusterPt 1 atTop (fraction w p)) :
    AllFrequencies w p :=
  ⟨hw, hb, ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (fraction_mem hw.nonneg _ _).1,
    fun _ h => h₀.frequently (gt_mem_nhds h)⟩,
    ⟨fun _ h => Eventually.of_forall fun _ => (fraction_mem hw.nonneg _ _).2.trans_lt h,
    fun _ h => h₁.frequently (lt_mem_nhds h)⟩⟩

/-- An empirical law with arbitrary nonnegative weights. -/
def weightedLaw [MeasurableSpace E] (w : ℕ → ℝ) (X : ℕ → E) (n : ℕ) : ProbabilityMeasure E :=
  ⟨(sample w n).map X, inferInstance⟩

structure Blocks where
  start : ℕ → ℕ
  finish : ℕ → ℕ
  ordered : ∀ j, start j ≤ finish j
  strict : StrictMono finish

namespace Blocks
variable {B : Blocks}

/-- The report at finish is included. The average up to that time
uses the preceding half-open interval. -/
def Near (B : Blocks) (X : ℕ → E) (a : E) :=
  ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ n ∈ Icc (B.start j) (B.finish j), dist (X n) a < ε

structure Dominates (B : Blocks) (w : ℕ → ℝ) : Prop where
  weights : Weights w
  ratio : Tendsto (fun j => mass w (B.start j) / mass w (B.finish j)) atTop (𝓝 0)

namespace Near
variable (h : B.Near X a)
include h

theorem current : Tendsto (X ∘ B.finish) atTop (𝓝 a) :=
  Metric.tendsto_nhds.mpr fun _ he => (h _ he).mono fun j hj =>
    hj _ (right_mem_Icc.mpr (B.ordered j))

theorem eventually {P : E → Prop} (hp : ∀ᶠ x in 𝓝 a, P x) :
    ∀ᶠ j in atTop, ∀ n ∈ Icc (B.start j) (B.finish j), P (X n) := by
  obtain ⟨δ, hd, hh⟩ := Metric.mem_nhds_iff.mp hp
  exact (h _ hd).mono fun _ hj n hn => hh (Metric.mem_ball.mpr (hj n hn))

theorem map (hf : ContinuousAt f a) : B.Near (f ∘ X) (f a) :=
  fun ε he => h.eventually (P := fun x => dist (f x) (f a) < ε)
    (hf.eventually (Metric.ball_mem_nhds _ he))

theorem prod (hy : B.Near Y b) : B.Near (fun n => (X n, Y n)) (a, b) := by
  intro ε he
  filter_upwards [h ε he, hy ε he] with j hx hy' n hn
  rw [Prod.dist_eq]
  exact max_lt (hx n hn) (hy' n hn)

end Near

namespace Dominates
variable (hw : B.Dominates w)
include hw

theorem off (hp : ∀ᶠ j in atTop, ∀ n ∈ Ico (B.start j) (B.finish j), ¬p n) :
    Tendsto (fraction w p ∘ B.finish) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw.ratio
    (Eventually.of_forall fun _ => (fraction_mem hw.weights.nonneg _ _).1) ?_
  exact hp.mono fun j hj => fraction_off hw.weights.nonneg (B.ordered j) hj

theorem on (hp : ∀ᶠ j in atTop, ∀ n ∈ Ico (B.start j) (B.finish j), p n) :
    Tendsto (fraction w p ∘ B.finish) atTop (𝓝 1) := by
  have hh := (hw.off (p := fun n => ¬p n)
    (hp.mono fun _ hj n hn => not_not.mpr (hj n hn))).const_sub 1
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [B.strict.tendsto_atTop.eventually hw.weights.positive] with j hj
  rw [Function.comp_apply, Function.comp_apply, fraction_compl hj, sub_sub_cancel]

theorem decision (h : B.Near X a) {P : E → Prop} (hp : ∀ᶠ x in 𝓝 a, P x) :
    Tendsto (fraction w (fun n => P (X n)) ∘ B.finish) atTop (𝓝 1) :=
  hw.on ((h.eventually hp).mono fun _ hj n hn => hj n (Ico_subset_Icc_self hn))

theorem average {Z : ℕ → ℝ} {y C : ℝ} (h : B.Near Z y) (hb : ∀ n, dist (Z n) y ≤ C) :
    Tendsto (mean w Z ∘ B.finish) atTop (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let p := fun n => ε / 2 ≤ dist (Z n) y
  have ht := (hw.off (p := p) ((h _ (half_pos he)).mono fun _ hj n hn =>
    (hj n (Ico_subset_Icc_self hn)).not_ge)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he)),
    B.strict.tendsto_atTop.eventually hw.weights.positive] with j hj hn
  let k := B.finish j
  have hc (v : ℝ) : mean w (fun _ => v) k = v := by
    rw [mean, ← Finset.sum_mul, ← mass, mul_div_cancel_left₀ _ hn.ne']
  have hh : |mean w Z k - y| ≤ ε / 2 + C * fraction w p k := by
    conv_lhs => rw [← hc y, ← mean_sub]
    conv_rhs => rw [← hc (ε / 2)]
    unfold fraction mean
    rw [abs_div, abs_of_pos hn, ← mul_div_assoc, ← add_div, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ hn.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw.weights.nonneg i), ← Real.dist_eq, mul_left_comm C,
      ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw.weights.nonneg i)
    dsimp only
    split
    · rw [mul_one]
      exact (hb _).trans (le_add_of_nonneg_left (half_pos he).le)
    · next hp => rw [mul_zero, add_zero]; exact le_of_not_ge hp
  rw [Real.dist_eq]
  exact hh.trans_lt ((add_lt_add_right hj _).trans_eq (add_halves _))

theorem law [MeasurableSpace E] [BorelSpace E] (h : B.Near X a) :
    Tendsto (weightedLaw w X ∘ B.finish) atTop (𝓝 (pointLaw a)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C, hc⟩ ⟨K, hk⟩
  have hh := hw.average (h.map hk.continuous.continuousAt) (C := C) (fun _ => hc _ _)
  change Tendsto (fun j => ∫ x, f x ∂(sample w (B.finish j)).map X) atTop
    (𝓝 (∫ x, f x ∂Measure.dirac a))
  rw [integral_dirac]
  refine hh.congr' ?_
  filter_upwards [B.strict.tendsto_atTop.eventually hw.weights.positive] with j hj
  rw [integral_map Measurable.of_discrete.aemeasurable hk.continuous.aestronglyMeasurable,
    sample_integral hw.weights hj]
  rfl

end Dominates
variable {φ : ℕ → ℕ}

/-- Restriction to a subsequence preserves every domination estimate. -/
def select (B : Blocks) (hφ : StrictMono φ) : Blocks :=
  ⟨B.start ∘ φ, B.finish ∘ φ, fun _ => B.ordered _, B.strict.comp hφ⟩

theorem Dominates.select (h : B.Dominates w) (hφ : StrictMono φ) :
    (B.select hφ).Dominates w :=
  ⟨h.weights, h.ratio.comp hφ.tendsto_atTop⟩

theorem Near.select (h : B.Near X a) (hφ : StrictMono φ) : (B.select hφ).Near X a :=
  fun ε he => hφ.tendsto_atTop.eventually (h ε he)

theorem Dominates.crossing {B' : Blocks} (hw : B.Dominates w) (hw' : B'.Dominates w)
    (hb : ∀ i, w i ≤ 1)
    (ho : ∀ᶠ j in atTop, ∀ n ∈ Ico (B.start j) (B.finish j), ¬p n)
    (hy : ∀ᶠ j in atTop, ∀ n ∈ Ico (B'.start j) (B'.finish j), p n) :
    AllFrequencies w p :=
  AllFrequencies.of_clusters hw.weights hb
    (MapClusterPt.of_comp B.strict.tendsto_atTop (hw.off ho).mapClusterPt)
    (MapClusterPt.of_comp B'.strict.tendsto_atTop (hw'.on hy).mapClusterPt)


/-- The mean distance from a randomly chosen earlier report to the
current one. The index law is proportional to the given weights. -/
theorem Dominates.deviation {C : ℝ} (hw : B.Dominates w) (h : B.Near X a)
    (hb : ∀ n, dist (X n) a ≤ C) :
    Tendsto ((fun n => mean w (fun i => dist (X i) (X n)) n) ∘ B.finish) atTop (𝓝 0) := by
  have hc : Continuous (fun x => dist x a) := by fun_prop
  have hs := hw.average (h.map (hc.continuousAt (x := a))) (C := C) fun n => by
    simpa only [Function.comp_apply, dist_self, Real.dist_eq, sub_zero, abs_dist] using hb n
  rw [dist_self] at hs
  have he := h.current.dist (tendsto_const_nhds (x := a))
  rw [dist_self] at he
  have ht := hs.add he
  rw [zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun j => div_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw.weights.nonneg i) dist_nonneg)
    (mass_nonneg hw.weights.nonneg _)) ?_ ht
  filter_upwards [B.strict.tendsto_atTop.eventually hw.weights.positive] with j hj
  let n := B.finish j
  have hh : mean w (fun _ => dist (X n) a) n = dist (X n) a := by
    rw [mean, ← Finset.sum_mul, ← mass, mul_div_cancel_left₀ _ hj.ne']
  refine (mean_mono hw.weights.nonneg (fun i => dist_triangle_right (X i) (X n) a) n).trans_eq ?_
  change mean w (fun i => dist (X i) a + dist (X n) a) n =
    mean w (fun i => dist (X i) a) n + dist (X n) a
  conv_rhs => rhs; rw [← hh]
  simp only [mean, mul_add, Finset.sum_add_distrib, add_div]

end Blocks
end Rati.Learning.Occupation
