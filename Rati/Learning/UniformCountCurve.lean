/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ShareLimits
import Rati.Learning.QuantileCurve

/-! # Uniform limits of decisions with a threshold at each observation

Any tie convention produces a monotone empirical curve. If the frequency
of ties vanishes at each fixed threshold, every uniform limit is continuous.
The two tails are forced because each finite record has finite thresholds.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}
variable {R : ℕ → ℝ} {C K L t u d s : ℝ} {f : ℝ → ℝ}
open Occupation
variable {δ : ℝ} {n i j m : ℕ}
variable {F : ℝ → ℝ} {s : Finset ℝ}
variable {φ : ℕ → ℕ} {D : ℕ → ℝ → ℝ}
variable {Z : ℕ → ℝ} {d : ℝ → ℕ → Prop}

/-- The action can be chosen arbitrarily when the threshold equals the price. -/
structure CutRule (Z : ℕ → ℝ) (d : ℝ → ℕ → Prop) : Prop where
  yes : ∀ b i, Z i < b → d b i
  le : ∀ b i, d b i → Z i ≤ b

structure ContinuousShare (F : ℝ → ℝ) : Prop where
  share : ShareCurve F
  continuous : Continuous F
  low : Tendsto F atBot (𝓝 0)
  high : Tendsto F atTop (𝓝 1)

theorem ContinuousShare.onto (h : ContinuousShare F) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ x, F x = y := by
  obtain ⟨a, ha⟩ := (h.low.eventually (gt_mem_nhds hy.1)).exists
  obtain ⟨b, hb⟩ := (h.high.eventually (lt_mem_nhds hy.2)).exists
  exact intermediate_value_univ a b h.continuous ⟨ha.le, hb.le⟩

def UniformLimit (A : ℕ → ℝ → ℝ) (φ : ℕ → ℕ) (F : ℝ → ℝ) :=
  TendstoUniformly (fun k => A (φ k)) F atTop

theorem UniformLimit.pointwise (h : UniformLimit D φ F) : CurveLimit D φ F := by
  intro b
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε he] with k hk
  rw [dist_comm]
  exact hk b

private theorem sub_count (h : ∀ i < n, p i → ¬q i → Z i = b) :
    fraction Occupation.count p n - fraction Occupation.count q n ≤
      fraction Occupation.count (fun i => Z i = b) n := by
  rw [fraction, fraction, fraction, ← mean_sub]
  apply div_le_div_of_nonneg_right _ (mass_nonneg count_weights.nonneg n)
  refine Finset.sum_le_sum fun i hi => ?_
  have hh := h i (Finset.mem_range.mp hi)
  rw [Occupation.count, one_mul, one_mul]
  dsimp only
  split_ifs <;> norm_num
  grind

namespace CutRule
variable (h : CutRule Z d)
include h

theorem mono (n : ℕ) : Monotone (countCurve d n) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact le_rfl
  exact fraction_mono count_weights.nonneg
    (fun i hp => h.yes y i ((h.le x i hp).trans_lt hxy')) n

theorem tails (hn : 0 < n) :
    (∀ᶠ b in atBot, countCurve d n b = 0) ∧ (∀ᶠ b in atTop, countCurve d n b = 1) := by
  classical
  have hl : ∀ᶠ b in atBot, ∀ i < n, ¬d b i :=
    (eventually_all_finite (finite_Iio n)).mpr fun i _ =>
      (eventually_lt_atBot (Z i)).mono fun _ hi hh => hi.not_ge (h.le _ _ hh)
  have hu : ∀ᶠ b in atTop, ∀ i < n, d b i :=
    (eventually_all_finite (finite_Iio n)).mpr fun i _ =>
      (eventually_gt_atTop (Z i)).mono fun _ => h.yes _ _
  constructor
  · filter_upwards [hl] with b hb
    rw [countCurve, fraction_eq, amount, Finset.sum_eq_zero
      (fun i hi => by simp [hb i (Finset.mem_range.mp hi)]), zero_div]
  filter_upwards [hu] with b hb
  have he : amount Occupation.count (d b) n = mass Occupation.count n :=
    Finset.sum_congr rfl fun i hi => by simp [hb i (Finset.mem_range.mp hi)]
  rw [countCurve, fraction_eq, he, mass_count, div_self (by positivity)]

theorem near (n : ℕ) (b : ℝ) :
    ∀ᶠ x in 𝓝 b, |countCurve d n x - countCurve d n b| ≤
      fraction Occupation.count (fun i => Z i = b) n := by
  have hh : ∀ᶠ x in 𝓝 b, ∀ i < n, Z i ≠ b → (d x i ↔ d b i) := by
    apply (eventually_all_finite (finite_Iio n)).mpr
    intro i _
    rcases lt_trichotomy (Z i) b with hi | hi | hi
    · exact (lt_mem_nhds hi).mono fun x hx _ =>
        iff_of_true (h.yes _ _ hx) (h.yes _ _ hi)
    · exact Eventually.of_forall fun _ he => False.elim (he hi)
    exact (gt_mem_nhds hi).mono fun x hx _ =>
      iff_of_false (fun he => hx.not_ge (h.le _ _ he)) (fun he => hi.not_ge (h.le _ _ he))
  filter_upwards [hh] with x hx
  rw [abs_sub_le_iff]
  exact ⟨sub_count fun i hi hp hq => by_contra fun he => hq ((hx i hi he).mp hp),
    sub_count fun i hi hp hq => by_contra fun he => hq ((hx i hi he).mpr hp)⟩

theorem uniform (hf : ContinuousShare F) (he : CurveLimit (countCurve d) φ F) :
    UniformLimit (countCurve d) φ F := by
  have hh : QuantileCurve atTop (fun k => countCurve d (φ k)) F univ := by
    refine ⟨Eventually.of_forall fun k => ⟨(h.mono _).monotoneOn _, fun _ _ =>
      fraction_mem count_weights.nonneg _ _⟩, hf.share.1.monotoneOn _,
      fun x _ => hf.share.2 x, fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := hf.onto hy
    exact ⟨x, mem_univ _, hx, he x⟩
  exact tendstoUniformlyOn_univ.mp hh.uniform

theorem necessary (hp : StrictMono φ) (hu : UniformLimit (countCurve d) φ F)
    (ht : ∀ x, Tendsto (fraction Occupation.count (fun i => Z i = x)) atTop (𝓝 0)) :
    ContinuousShare F := by
  have hl := hu.pointwise
  have he (ε : ℝ) (hε : 0 < ε) : ∃ k, 0 < φ k ∧ ∀ b, dist (F b) (countCurve d (φ k) b) < ε :=
    ((hp.tendsto_atTop.eventually (eventually_gt_atTop 0)).and
      (Metric.tendstoUniformly_iff.mp hu ε hε)).exists
  refine ⟨⟨fun x y hxy => le_of_tendsto_of_tendsto' (hl x) (hl y)
    (fun k => h.mono (φ k) hxy), fun b => isClosed_Icc.mem_of_tendsto (hl b)
      (Eventually.of_forall fun k => fraction_mem count_weights.nonneg _ _)⟩, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun b =>
      Metric.continuousAt_iff'.mpr fun ε hε => ?_
    have hd : 0 < ε / 3 := by positivity
    obtain ⟨k, hk, hb⟩ := ((Metric.tendstoUniformly_iff.mp hu _ hd).and
      (((ht b).comp hp.tendsto_atTop).eventually (gt_mem_nhds hd))).exists
    filter_upwards [h.near (φ k) b] with x hx
    have hv := hx.trans_lt hb
    rw [← Real.dist_eq] at hv
    exact (dist_triangle (F x) (countCurve d (φ k) x) (F b)).trans_lt (by
      linarith only [hk x, hv, hk b, dist_triangle_right
        (countCurve d (φ k) x) (F b) (countCurve d (φ k) b)])
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨k, hk, hh⟩ := he ε hε
    filter_upwards [(h.tails hk).1] with b hb using hb ▸ hh b
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk, hh⟩ := he ε hε
  filter_upwards [(h.tails hk).2] with b hb using hb ▸ hh b

end CutRule
end Rati.Learning.Tube
