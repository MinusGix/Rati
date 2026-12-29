/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalTube
import Rati.Learning.TubeTargets

/-! # Support of centered score paths on a predictable clock

Every continuous curve from zero is approximated infinitely often.
The same probability-one event works for all target curves. No
deterministic rate of growth is assumed for the comparison clock.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open Tube LogEpoch
variable {J G : ProbePlan} {C K R a b ε δ : ℝ} {f : ℝ → ℝ} {k : ℕ}

theorem contrast_since (H G : ProbePlan) (u : ℝ)
    (hi : Hit (fun n => J.timePath X n ω) l i) (hn : i ≤ n) (hr : J.timePath X n ω < r) :
    H.contrastPath u (J.restrictTo l r G) X n ω =
      H.contrastPath u G X n ω - H.contrastPath u G X i ω := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sub_self, contrast_eq]
    refine Finset.sum_eq_zero fun k hk => ?_
    have he : J.clock k (history X k ω) < l := hi.2 k (Finset.mem_range.mp hk)
    simp [restrictTo, he.not_ge]
  | succ n hn ih =>
    have ht := (J.time_mono X ω (Nat.le_succ n)).trans_lt hr
    have he : (J.restrictTo l r G).pick n (history X n ω) = G.pick n (history X n ω) :=
      ite_eq_left ⟨hi.1.trans (J.time_mono X ω hn), ht⟩
    simp only [contrast_eq, Finset.sum_range_succ, he] at ih ⊢
    linarith only [ih ht]

theorem attempt_path (hp : 0 < a)
    (h : ∀ n, 0 < H.attempt u G J f R a j n (history X n ω))
    (hi : Hit (fun n => J.timePath X n ω) (start j) i)
    (hk : Hit (fun n => J.timePath X n ω) (start (j + 1)) k)
    (hin : i ≤ n) (hn : J.timePath X n ω < start (j + 1)) :
    |(H.contrastPath u G X n ω - H.contrastPath u G X i ω) / start j -
      f ((J.timePath X n ω - J.timePath X i ω) / start j ^ 2)| < 1 / a := by
  have hnk := (hk.before (J.time_mono X ω) n).mp hn
  have hu := block_prefix (start_strict (Nat.lt_succ_self j)) hi hk n
  dsimp only at hu
  rw [min_eq_left hnk.le, max_eq_right hin] at hu
  rw [← hu.1, ← contrast_since H G u hi hin hn]
  exact inside hp (h n)

theorem attempt_shadows (hb : J.Bounded) (hf : Curve K f) (ht : J.Growing X ω)
    (he : 0 < δ) (ha : 0 < a) (ha' : 1 / a < δ)
    (h : ∀ n, 0 < H.attempt u G J f R a j n (history X n ω))
    (hs : ∀ i, J.timePath X i ω ≤ start j + 1 → |H.contrastPath u G X i ω / start j| < δ)
    (hd : ∀ x t, 0 ≤ t → t ≤ start j + 1 →
      |f ((x - t) / start j ^ 2) - f (x / start j ^ 2)| < δ) :
    Shadows (fun i => H.contrastPath u G X i ω) (fun i => J.timePath X i ω)
      f (3 * δ) (start j) := by
  obtain ⟨i, hi⟩ := exists_hit ht (start j)
  obtain ⟨k, hk⟩ := exists_hit ht (start (j + 1))
  intro n hn
  have hp := hb.overshoot (start_ge _) hi
  have hu (m) := zero_le_two.trans (J.time_ge X m ω)
  rcases le_total n i with hni | hni
  · have hm := (J.time_mono X ω hni).trans hp
    apply absorb (hs n hm) (hd _ _ (hu n) hm)
    simpa only [sub_self, zero_div, hf.zero, abs_zero] using he
  rw [← start_sq] at hn
  exact absorb (hs i hp) (hd _ _ (hu i) hp) ((attempt_path ha h hi hk hni hn).trans ha')

theorem ContrastClock.early (hc : ContrastClock G J C)
    (he : 0 < δ)
    (hb : ∀ i, H.contrastPath u G X i ω ^ 2 ≤
      G.timePath X i ω * (b + 3 * log (log (G.timePath X i ω)))) :
    ∀ᶠ j in atTop, ∀ i, J.timePath X i ω ≤ start j + 1 →
      |H.contrastPath u G X i ω / start j| < δ := by
  have hp := zero_lt_one.trans_le hc.factor
  have hC : 0 < 2 * C ^ 2 := by positivity
  filter_upwards [(start_top.const_mul_atTop hC).eventually (Tube.early b (div_pos he hC))]
    with j hj i hi
  have hr := zero_lt_two.trans_le (start_ge j)
  have hs : G.timePath X i ω ≤ 2 * C ^ 2 * start j + 1 := by
    refine (hc.time_le X i ω).trans ?_
    have hh := hi.trans (show start j + 1 ≤ 2 * start j by linarith only [start_ge j])
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg C)]
  have hh := hj _ _ (G.time_ge X i ω) hs (hb i)
  rw [mul_comm (2 * C ^ 2), ← div_div, abs_div, abs_of_pos hC] at hh
  exact (div_lt_div_iff_of_pos_right hC).mp hh

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_contrast_visits (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1)
    (hc : ContrastClock G J C) (hf : Curve K f) :
    ∀ᵐ ω ∂P, J.Growing X ω →
      Visits (fun n => H.contrastPath u G X n ω) (fun n => J.timePath X n ω) f := by
  have he := ae_all_iff.mpr fun m : ℕ => hx.ae_contrast_tube hb hu hc hf
    (show 1 ≤ (m : ℝ) + 1 from le_add_of_nonneg_left (by positivity))
  filter_upwards [he, (hx.contrast_bound G).ae_bound (G.time_ge X)
    (by norm_num : (2 : ℝ) < 3)] with ω hω hC ht ε hε
  obtain ⟨b, _, hs⟩ := hC
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  have hd := start_top.eventually (hf.early_shift hδ)
  refine ((hω m).and_eventually ((hc.early hδ hs).and hd)).mono fun j hj => ?_
  have hh := attempt_shadows hc.bounded hf ht hδ (by positivity) hm hj.1 hj.2.1 hj.2.2
  rwa [show 3 * (ε / 3) = ε by ring] at hh

/-- The predictable contrast, normalized by the square root of its
comparison clock, has full continuous path support on growing histories. -/
theorem Follows.ae_contrast_support (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1)
    (hc : ContrastClock G J C) :
    ∀ᵐ ω ∂P, J.Growing X ω →
      Tube.Universal (fun n => H.contrastPath u G X n ω) (fun n => J.timePath X n ω) := by
  obtain ⟨A, B, he, ha⟩ := Tube.tests
  have hall := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    hx.ae_contrast_visits hb hu hc (he i j)
  filter_upwards [hall] with ω hω ht f hf h₀
  refine visit_of_approx (fun n => zero_le_two.trans (J.time_ge X n ω)) fun δ hd => ?_
  obtain ⟨i, j, hh⟩ := ha f hf h₀ δ hd
  exact ⟨A i j, hω i j ht, hh⟩

theorem Follows.ae_score_support (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      Tube.Universal (fun n => H.scorePath u X n ω) (fun n => H.timePath X n ω) :=
  hx.ae_contrast_support hb hu hb.self_clock

end Rati.SLT.DiscountProbe.ProbePlan
