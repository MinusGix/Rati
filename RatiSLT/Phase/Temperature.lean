/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Basin
import Mathlib.Analysis.Convex.Continuous

/-!
# Uniform control of a random temperature crossing

A fixed-temperature expansion alone says nothing about a data-dependent
temperature. Free energy, however, is concave in inverse temperature.
Subtracting its affine part preserves concavity. Secant slopes on either
side of a compact interval give a tight Lipschitz bound throughout it
using just four fixed-temperature expansions.

Consequently, when the extensive advantage diverges and the predicted
critical inverse temperature lies in the interior, the *actual* log
odds have a unique crossing with high probability. The theorem also
locates the random root to first order and gives the whole local odds
curve on bounded rescaled intervals. No independence of the correction
terms or joint weak convergence is assumed.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Topology Real Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace Tight

variable {U V : ℕ × Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem neg (h : Tight P U) : Tight P (fun x => -U x) := by
  simpa only [Tight, abs_neg] using h

theorem add (h : Tight P U) (k : Tight P V) : Tight P (fun x => U x + V x) := by
  simpa only [sub_neg_eq_add] using h.sub k.neg

omit [IsProbabilityMeasure P] in
theorem abs (h : Tight P U) : Tight P (fun x => |U x|) := by
  simpa only [Tight, abs_abs] using h

omit [IsProbabilityMeasure P] in
theorem div_const (h : Tight P U) {a : ℝ} (ha : 0 < a) :
    Tight P (fun x => U x / a) := by
  intro ε hε
  obtain ⟨K, hK⟩ := h _ hε
  exact ⟨K / a, by simpa only [abs_div, abs_of_pos ha, div_lt_div_iff_of_pos_right ha] using hK⟩

/-- Stochastic boundedness times convergence to zero in probability. -/
theorem mul_vanishing (h : Tight P U) (hv : Tendsto V (inProbability P) (𝓝 0)) :
    Tendsto (fun x => U x * V x) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_inProbability.mpr fun ε hε => ?_
  obtain ⟨K, hK⟩ := h _ (half_pos hε)
  let B := |K| + 1
  have hb : 0 < B := by unfold B; positivity
  have he := (Metric.tendsto_nhds.mp hv) _ (div_pos hδ hb)
  filter_upwards [hK, eventually_inProbability.mp he _ (half_pos hε)] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (add_halves ε)))
  intro ω hω
  by_contra hbad
  simp only [Set.mem_union, Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_mul, not_or,
    not_lt, not_le] at hbad hω
  have hu : |U (n, ω)| ≤ B := hbad.1.trans
    ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
  exact (not_lt.mpr hω) ((mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans_lt
    ((lt_div_iff₀' hb).mp hbad.2))

theorem of_tendsto_zero (h : Tendsto U (inProbability P) (𝓝 0)) : Tight P U := by
  intro ε hε
  have he := Metric.tendsto_nhds.mp h 1 one_pos
  refine ⟨1, ?_⟩
  filter_upwards [eventually_inProbability.mp he _ hε] with n hn
  refine (measureReal_mono ?_).trans hn
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt]
  exact le_of_lt hω

end Tight

/-- A random family concave in inverse temperature, tight pointwise
at every fixed positive inverse temperature. -/
structure ConcaveRemainder (P : Measure Ω) [IsProbabilityMeasure P]
    (R : ℝ → ℕ × Ω → ℝ) : Prop where
  tight : ∀ b : ℝ, 0 < b → Tight P (R b)
  concave : ∀ᶠ x in inProbability P, ConcaveOn ℝ univ (fun b => R b x)

variable {a b c : ℝ} {R S : ℝ → ℕ × Ω → ℝ}

private theorem secant {f : ℝ → ℝ} (hf : ConcaveOn ℝ univ f)
    {u v x y : ℝ} (hu : u < v) (hv : v ≤ x) (hx : x < y) :
    (f y - f x) / (y - x) ≤ (f v - f u) / (v - u) := by
  rcases hv.eq_or_lt with rfl | h
  · exact hf.slope_anti_adjacent (mem_univ _) (mem_univ _) hu hx
  · exact (hf.slope_anti_adjacent (mem_univ _) (mem_univ _) h hx).trans
      (hf.slope_anti_adjacent (mem_univ _) (mem_univ _) hu h)

private theorem secant_bound {f : ℝ → ℝ} (hf : ConcaveOn ℝ univ f)
    (ha : 0 < a) (hb : 0 < b) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y - f x| ≤
      (|(f a - f (a / 2)) / (a - a / 2)| + |(f (2 * b) - f b) / (2 * b - b)|) * |y - x| := by
  have H {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
      |f y - f x| ≤
        (|(f a - f (a / 2)) / (a - a / 2)| + |(f (2 * b) - f b) / (2 * b - b)|) *
          |y - x| := by
    have ht := sub_pos.mpr hxy
    have h₁ := secant hf (half_lt_self ha) hx.1 hxy
    have h₂ := secant hf hxy hy.2 (show b < 2 * b by linarith)
    rw [abs_of_pos ht, ← div_le_iff₀ ht, ← abs_of_pos ht, ← abs_div]
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le ((f (2 * b) - f b) / (2 * b - b)),
      abs_nonneg ((f a - f (a / 2)) / (a - a / 2))],
      by linarith [le_abs_self ((f a - f (a / 2)) / (a - a / 2)),
        abs_nonneg ((f (2 * b) - f b) / (2 * b - b))]⟩
  rcases lt_trichotomy x y with h | rfl | h
  · exact H hx hy h
  · simp
  · rw [abs_sub_comm, abs_sub_comm y x]
    exact H hy hx h

/-- A single random Lipschitz bound holds simultaneously on the whole
interval. It is tight because four fixed evaluations suffice. -/
theorem ConcaveRemainder.lipschitz (h : ConcaveRemainder P R)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ K : ℕ × Ω → ℝ, Tight P K ∧ ∀ᶠ x in inProbability P,
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |R v x - R u x| ≤ K x * |v - u| := by
  have hl := ((h.tight a ha).sub (h.tight _ (half_pos ha))).div_const
    (sub_pos.mpr (half_lt_self ha))
  have hr := ((h.tight (2 * b) (by positivity)).sub (h.tight b hb)).div_const
    (show 0 < 2 * b - b by linarith)
  refine ⟨_, hl.abs.add hr.abs, ?_⟩
  filter_upwards [h.concave] with x hx u hu v hv
  exact secant_bound hx ha hb hu hv

/-- Pointwise tight concave families are locally uniformly tight.
The exceptional probability is outer probability, so no measurable
choice of the temperature is needed. -/
theorem ConcaveRemainder.uniform (h : ConcaveRemainder P R)
    (ha : 0 < a) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ᶠ n in atTop,
      P.real {ω | ¬ ∀ u ∈ Icc a b, |R u (n, ω)| ≤ M} ≤ ε := by
  have hb := ha.trans_le hab
  obtain ⟨K, hk, he⟩ := h.lipschitz ha hb
  have hd := hk.abs.div_const (inv_pos.mpr hb)
  simp only [div_inv_eq_mul] at hd
  obtain ⟨M, hm⟩ := (hd.add (h.tight a ha).abs) _ (half_pos hε)
  refine ⟨M, ?_⟩
  filter_upwards [hm, eventually_inProbability.mp he _ (half_pos hε)] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (add_halves ε)))
  intro ω hω
  by_contra hbad
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_not] at hbad
  apply hω
  intro u hu
  have hle := hbad.2 a (left_mem_Icc.mpr hab) u hu
  have hd' : |u - a| ≤ b := by rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]
  refine le_trans ?_ ((le_abs_self _).trans hbad.1)
  calc
    _ ≤ |R u (n, ω) - R a (n, ω)| + |R a (n, ω)| := by
      simpa only [sub_add_cancel] using abs_add_le (R u (n, ω) - R a (n, ω)) (R a (n, ω))
    _ ≤ _ := add_le_add_left (hle.trans
      (mul_le_mul (le_abs_self _) hd' (abs_nonneg _) (abs_nonneg _))) _

/-- The temperatures may depend arbitrarily on the sample within a
fixed compact subinterval of positive inverse temperatures. -/
theorem ConcaveRemainder.eval_tight_of_mem (h : ConcaveRemainder P R)
    (ha : 0 < a) (hab : a ≤ b) {u : ℕ × Ω → ℝ}
    (hu : ∀ᶠ x in inProbability P, u x ∈ Icc a b) :
    Tight P (fun x => R (u x) x) := by
  intro ε hε
  obtain ⟨M, hm⟩ := h.uniform ha hab (half_pos hε)
  refine ⟨M, ?_⟩
  filter_upwards [hm, eventually_inProbability.mp hu _ (half_pos hε)] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (add_halves ε)))
  intro ω hω
  exact or_iff_not_imp_right.mpr fun hx he => not_le.mpr hω (he _ (not_not.mp hx))

/-- Evaluating the correction at any consistent random temperature
changes it by a term tending to zero in probability. -/
theorem ConcaveRemainder.eval_sub (h : ConcaveRemainder P R) {u : ℕ × Ω → ℝ}
    (hc : 0 < c) (hu : Tendsto u (inProbability P) (𝓝 c)) :
    Tendsto (fun x => R (u x) x - R c x) (inProbability P) (𝓝 0) := by
  obtain ⟨K, hk, he⟩ := h.lipschitz (half_pos hc) (show 0 < 2 * c by positivity)
  have h₀ := (hu.sub_const c).abs
  rw [sub_self, abs_zero] at h₀
  have hc' : c ∈ Ioo (c / 2) (2 * c) := ⟨half_lt_self hc, by linarith⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [he, hu.eventually (isOpen_Ioo.mem_nhds hc'),
    (hk.mul_vanishing h₀).eventually (gt_mem_nhds hε)] with x hx hv hw
  rw [Real.dist_eq, sub_zero]
  exact (hx c (Ioo_subset_Icc_self hc') _ (Ioo_subset_Icc_self hv)).trans_lt hw

theorem ConcaveRemainder.eval_tight (h : ConcaveRemainder P R) {u : ℕ × Ω → ℝ}
    (hc : 0 < c) (hu : Tendsto u (inProbability P) (𝓝 c)) :
    Tight P (fun x => R (u x) x) := by
  simpa only [sub_add_cancel] using
    (Tight.of_tendsto_zero (h.eval_sub hc hu)).add (h.tight c hc)

/-- Lipschitz control for a *difference* of free energy corrections
even when the difference is not concave. -/
theorem ConcaveRemainder.gap_lipschitz (h : ConcaveRemainder P R)
    (h' : ConcaveRemainder P S) (ha : 0 < a) (hb : 0 < b) :
    ∃ K : ℕ × Ω → ℝ, Tight P K ∧ ∀ᶠ x in inProbability P,
      0 ≤ K x ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
        |(R v x - S v x) - (R u x - S u x)| ≤ K x * |v - u| := by
  obtain ⟨K, hk, he⟩ := h.lipschitz ha hb
  obtain ⟨L, hl, he'⟩ := h'.lipschitz ha hb
  refine ⟨_, (hk.add hl).abs, ?_⟩
  filter_upwards [he, he'] with x hx hx'
  refine ⟨abs_nonneg _, fun u hu v hv => ?_⟩
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (hx _ hu _ hv) (hx' _ hu _ hv)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)

/-- A sample-specific root with strict separation on either side. -/
structure Crossing (a b : ℝ) (f : ℝ → ℝ) (z : ℝ) : Prop where
  interior : z ∈ Ioo a b
  zero : f z = 0
  increasing : StrictMonoOn f (Icc a b)

namespace Crossing

variable {f : ℝ → ℝ} {z u : ℝ}

theorem pos_iff (h : Crossing a b f z) (hu : u ∈ Icc a b) : 0 < f u ↔ z < u := by
  rw [← h.zero]
  exact h.increasing.lt_iff_lt (Ioo_subset_Icc_self h.interior) hu

theorem neg_iff (h : Crossing a b f z) (hu : u ∈ Icc a b) : f u < 0 ↔ u < z := by
  rw [← h.zero]
  exact h.increasing.lt_iff_lt hu (Ioo_subset_Icc_self h.interior)

theorem unique (h : Crossing a b f z) (hu : u ∈ Icc a b) : f u = 0 ↔ u = z := by
  rw [← h.zero]
  exact h.increasing.eq_iff_eq hu (Ioo_subset_Icc_self h.interior)

end Crossing

variable {G : ℝ → ℕ × Ω → ℝ} {d t : ℕ × Ω → ℝ}

/-- A log odds curve after subtracting the target log odds. The
advantage `d` and complexity gap `t` may themselves be random. -/
structure TemperatureGap (P : Measure Ω) [IsProbabilityMeasure P]
    (G : ℝ → ℕ × Ω → ℝ) (d t : ℕ × Ω → ℝ)
    (R S : ℝ → ℕ × Ω → ℝ) : Prop where
  left : ConcaveRemainder P R
  right : ConcaveRemainder P S
  decompose : ∀ᶠ x in inProbability P, ∀ β > 0,
    G β x = β * d x - t x + (R β x - S β x)

namespace TemperatureGap

variable (h : TemperatureGap P G d t R S) (hd : Tendsto d (inProbability P) atTop)
  (ht : Tendsto (fun x => t x / d x) (inProbability P) (𝓝 c))

include h hd in
/-- The affine term eventually dominates the slope of the *difference*
of the two concave remainders throughout the interval. -/
theorem monotone (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x in inProbability P, StrictMonoOn (fun β => G β x) (Icc a b) := by
  obtain ⟨K, hk, he⟩ := h.left.gap_lipschitz h.right ha hb
  filter_upwards [h.decompose, he, (hk.neg.add_atTop hd).eventually_gt_atTop 0]
    with x hx hx' hk' u hu v hv huv
  have h₁ := (abs_le.mp (hx'.2 _ hu _ hv)).1
  rw [abs_of_pos (sub_pos.mpr huv)] at h₁
  change G u x < G v x
  rw [hx u (ha.trans_le hu.1), hx v (ha.trans_le hv.1)]
  linarith [mul_pos hk' (sub_pos.mpr huv)]

include h in
theorem continuous (ha : 0 < a) (b : ℝ) :
    ∀ᶠ x in inProbability P, ContinuousOn (fun β => G β x) (Icc a b) := by
  filter_upwards [h.left.concave, h.right.concave, h.decompose] with x hr hs hx
  have hf : ContinuousOn (fun β => β * d x - t x + (R β x - S β x)) univ :=
    ((continuousOn_id.mul continuousOn_const).sub continuousOn_const).add
      ((ConcaveOn.continuousOn isOpen_univ hr).sub (ConcaveOn.continuousOn isOpen_univ hs))
  exact (hf.mono (subset_univ _)).congr fun β hβ => hx β (ha.trans_le hβ.1)

include h hd ht

theorem normalized {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x => G β x / d x) (inProbability P) (𝓝 (β - c)) := by
  have hr := (h.left.tight _ hβ).sub (h.right.tight _ hβ)
  have hm := hr.mul_vanishing (tendsto_inv_atTop_zero.comp hd)
  have he := ((tendsto_const_nhds (x := β)).sub ht).add hm
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [h.decompose, hd.eventually_gt_atTop 0] with x hx hx'
  rw [hx β hβ, add_div, sub_div, mul_div_cancel_right₀ _ hx'.ne']
  rfl

theorem negative {β : ℝ} (hβ : 0 < β) (hb : β < c) :
    ∀ᶠ x in inProbability P, G β x < 0 := by
  filter_upwards [(h.normalized hd ht hβ).eventually (gt_mem_nhds (sub_neg.mpr hb)),
    hd.eventually_gt_atTop 0] with x hx hx'
  simpa only [zero_mul] using (div_lt_iff₀ hx').mp hx

theorem positive {β : ℝ} (hβ : 0 < β) (hb : c < β) :
    ∀ᶠ x in inProbability P, 0 < G β x := by
  filter_upwards [(h.normalized hd ht hβ).eventually (lt_mem_nhds (sub_pos.mpr hb)),
    hd.eventually_gt_atTop 0] with x hx hx'
  exact (div_pos_iff_of_pos_right hx').mp hx

/-- **Unique random inverse-temperature threshold.** For any compact
positive interval containing the limiting threshold in its interior,
with probability tending to one the sample has exactly one crossing
on that interval, with the correct signs throughout. -/
theorem crossing (ha : 0 < a) (hc : c ∈ Ioo a b) :
    ∀ᶠ x in inProbability P, ∃ z, Crossing a b (fun β => G β x) z := by
  have hab := hc.1.trans hc.2
  filter_upwards [h.monotone hd ha (ha.trans hab), h.continuous ha b,
    h.negative hd ht ha hc.1, h.positive hd ht (ha.trans hab) hc.2]
    with x hm he hl hr
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc hab.le he (show 0 ∈ Icc _ _ from ⟨hl.le, hr.le⟩)
  exact ⟨z, ⟨hz.1.lt_of_ne fun h => hl.ne (h.symm ▸ heq),
    hz.2.lt_of_ne fun h => hr.ne' (h ▸ heq)⟩, heq, hm⟩

omit h hd ht in
/-- Select the unique root where it exists. The fallback value on the
exceptional event does not affect convergence in probability. -/
def root (a b : ℝ) (G : ℝ → ℕ × Ω → ℝ) (x : ℕ × Ω) : ℝ := by
  classical
  exact if he : ∃ z, Crossing a b (fun β => G β x) z then he.choose else 0

theorem root_spec (ha : 0 < a) (hc : c ∈ Ioo a b) :
    ∀ᶠ x in inProbability P, Crossing a b (fun β => G β x) (root a b G x) := by
  filter_upwards [h.crossing hd ht ha hc] with x hx
  simpa only [root, dite_eq_left hx] using hx.choose_spec

theorem root_tendsto (ha : 0 < a) (hc : c ∈ Ioo a b) :
    Tendsto (root a b G) (inProbability P) (𝓝 c) := by
  have he := h.root_spec hd ht ha hc
  refine tendsto_order.mpr ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := exists_between (max_lt hc.1 hy)
    have hu₀ := (max_lt_iff.mp hu).1
    filter_upwards [he, h.negative hd ht (ha.trans hu₀) hu'] with x hx hx'
    exact (max_lt_iff.mp hu).2.trans ((hx.neg_iff ⟨hu₀.le, (hu'.trans hc.2).le⟩).mp hx')
  · obtain ⟨u, hu, hu'⟩ := exists_between (lt_min hc.2 hy)
    have hu₀ := (lt_min_iff.mp hu').1
    filter_upwards [he, h.positive hd ht ((ha.trans hc.1).trans hu) hu] with x hx hx'
    exact ((hx.pos_iff ⟨(hc.1.trans hu).le, hu₀.le⟩).mp hx').trans (lt_min_iff.mp hu').2

/-- **First-order random location.** The root differs from `t/d`
by the correction at the limiting temperature divided by `d`, up to
a remainder of order `oₚ(1/d)`. -/
theorem root_expansion (ha : 0 < a) (hc : c ∈ Ioo a b) :
    Tendsto (fun x => root a b G x * d x - t x + (R c x - S c x))
      (inProbability P) (𝓝 0) := by
  obtain ⟨K, hk, he⟩ := h.left.gap_lipschitz h.right ha (ha.trans (hc.1.trans hc.2))
  have h₀ := ((h.root_tendsto hd ht ha hc).sub_const c).abs
  rw [sub_self, abs_zero] at h₀
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.root_spec hd ht ha hc, h.decompose, he,
    (hk.mul_vanishing h₀).eventually (gt_mem_nhds hε)] with x hx hx' hl hu
  have hz : G (root a b G x) x = 0 := hx.zero
  rw [hx' _ (ha.trans hx.interior.1)] at hz
  rw [Real.dist_eq, sub_zero,
    show root a b G x * d x - t x + (R c x - S c x) =
      (R c x - S c x) - (R (root a b G x) x - S (root a b G x) x) by linarith, abs_sub_comm]
  exact (hl.2 c (Ioo_subset_Icc_self hc) _ (Ioo_subset_Icc_self hx.interior)).trans_lt hu

/-- **The whole local curve.** Center the temperature on the observed
crossing and rescale by the extensive advantage. Uniformly over any
bounded window in that coordinate, log odds above the target approach
the identity. In a two-basin problem this is the logistic transition. -/
theorem local_curve (ha : 0 < a) (hc : c ∈ Ioo a b) (M : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ y : ℝ, |y| ≤ M →
      |G (root a b G x + y / d x) x - y| < ε := by
  obtain ⟨K, hk, he⟩ := h.left.gap_lipschitz h.right ha (ha.trans (hc.1.trans hc.2))
  have h₀ : Tendsto (fun x => M / d x) (inProbability P) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hd).const_mul M
  have ht' := h.root_tendsto hd ht ha hc
  have hL := ht'.sub h₀
  have hU := ht'.add h₀
  rw [sub_zero] at hL
  rw [add_zero] at hU
  filter_upwards [h.root_spec hd ht ha hc, hd.eventually_gt_atTop 0, h.decompose, he,
    (hk.mul_vanishing h₀).eventually (gt_mem_nhds hε),
    hL.eventually (lt_mem_nhds hc.1), hU.eventually (gt_mem_nhds hc.2)]
    with x hx hx' hg hl hu hlo hhi y hy
  let z := root a b G x
  have hδ : |y / d x| ≤ M / d x := by
    rw [abs_div, abs_of_pos hx']
    exact div_le_div_of_nonneg_right hy hx'.le
  have hm : z + y / d x ∈ Icc a b := by
    obtain ⟨hl, hr⟩ := abs_le.mp hδ
    change a < z - M / d x at hlo
    change z + M / d x < b at hhi
    constructor <;> linarith
  have hz : G z x = 0 := hx.zero
  rw [hg _ (ha.trans hx.interior.1)] at hz
  rw [hg _ (ha.trans_le hm.1), show (root a b G x + y / d x) * d x = z * d x + y by
    rw [add_mul, div_mul_cancel₀ _ hx'.ne']]
  have hdif := hl.2 z (Ioo_subset_Icc_self hx.interior) _ hm
  rw [add_sub_cancel_left] at hdif
  have hb := hdif.trans_lt ((mul_le_mul_of_nonneg_left hδ hl.1).trans_lt hu)
  dsimp only [z] at hz hb ⊢
  rw [abs_lt] at hb ⊢
  constructor <;> linarith [hb.1, hb.2]

/-- For a fixed rescaled displacement the local log odds converge
in probability. -/
theorem local_limit (ha : 0 < a) (hc : c ∈ Ioo a b) (y : ℝ) :
    Tendsto (fun x => G (root a b G x + y / d x) x) (inProbability P) (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.local_curve hd ht ha hc |y| hε] with x hx
  rw [Real.dist_eq]
  exact hx y le_rfl

end TemperatureGap

section Pair

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Log odds of the initially more complex `j` over `i`, relative to
the specified target odds `exp r`. -/
def oddsGap (F : ℝ → ℕ × Ω → I → ℝ) (i j : I) (r β : ℝ) (x : ℕ × Ω) :=
  log (posterior (F β x) j / posterior (F β x) i) - r

/-- Posterior probability of `j` conditional on the pair `{i,j}` when
the two indices are distinct. -/
def share (E : I → ℝ) (i j : I) :=
  posterior E j / (posterior E i + posterior E j)

theorem share_eq (E : I → ℝ) (i j : I) :
    share E i j = (1 + exp (-log (posterior E j / posterior E i)))⁻¹ := by
  have hj := (posterior_pos E j).ne'
  rw [exp_neg, exp_log (div_pos (posterior_pos E j) (posterior_pos E i)), inv_div,
    ← div_self hj, ← add_div, inv_div, add_comm]
  rfl

/-- The full softmax has the same limit as the binary conditional
probability when every third basin is separated from the reference.
The number of competitors and their relative ordering are immaterial. -/
theorem posterior_logistic {α : Type*} {l : Filter α} {F : α → I → ℝ}
    {i j : I} {y : ℝ} (hij : i ≠ j)
    (h : Tendsto (fun x => F x i - F x j) l (𝓝 y))
    (ho : ∀ k, k ≠ i → k ≠ j → Tendsto (fun x => F x k - F x i) l atTop) :
    Tendsto (fun x => posterior (F x) j) l (𝓝 (1 + exp (-y))⁻¹) := by
  classical
  let r (k : I) := (if k = j then (1 : ℝ) else 0) + if k = i then exp (-y) else 0
  have hs : ∑ k, r k = 1 + exp (-y) := by simp [r, Finset.sum_add_distrib]
  rw [← hs]
  refine posterior_tendsto_of_ratios F j r (fun k => ?_) (by rw [hs]; positivity)
  by_cases hk : k = j
  · simp [hk, r, Ne.symm hij, tendsto_const_nhds]
  by_cases hk' : k = i
  · subst k
    simpa only [r, ite_eq_right hij, ite_true, zero_add, neg_sub] using h.neg.rexp
  have ht : Tendsto (fun x => F x k - F x j) l atTop :=
    ((ho k hk' hk).atTop_add h).congr fun x => by ring
  have hl := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  simpa only [Function.comp_def, neg_sub, r, ite_eq_right hk, ite_eq_right hk', add_zero] using hl

/-- **Logistic posterior at the random transition.** The competing
models need not exhaust the full space. Other basins divide out exactly. -/
theorem TemperatureGap.logistic {F : ℝ → ℕ × Ω → I → ℝ} {i j : I} {r : ℝ}
    (h : TemperatureGap P (oddsGap F i j r) d t R S)
    (hd : Tendsto d (inProbability P) atTop)
    (ht : Tendsto (fun x => t x / d x) (inProbability P) (𝓝 c))
    (ha : 0 < a) (hc : c ∈ Ioo a b) (y : ℝ) :
    Tendsto (fun x => share (F (root a b (oddsGap F i j r) x + y / d x) x) i j)
      (inProbability P) (𝓝 (1 + exp (-(y + r)))⁻¹) := by
  have he := (h.local_limit hd ht ha hc y).add_const r
  have ht' := ((he.neg.rexp).const_add 1).inv₀ (by positivity)
  simpa only [share_eq, oddsGap, sub_add_cancel] using ht'

end Pair

namespace Basin

open SingularLearningTheory

variable {X : Type*} [MeasurableSpace X] {q : Measure X} (B : Basin q)

/-- The temperature-independent part of the local profile. -/
def penalty (n : ℕ) := B.lam * log n - ((B.m : ℝ) - 1) * log (log n)

omit [MeasurableSpace Ω] in
theorem energy_eq (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    B.energy β Xs x = β * (x.1 * B.fit Xs x) + B.penalty x.1 + B.residual β Xs x := by
  unfold residual noise profile Profile.basin Profile.score penalty
  ring

/-- Concavity on a common event and tightness at each fixed
temperature suffice to control sample-dependent temperatures. -/
theorem concaveRemainder_of_tight {Xs : ℕ → Ω → X} (hiid : IsIIDSample q Xs P)
    (h : ∀ β > 0, Tight P (B.residual β Xs)) :
    ConcaveRemainder P (fun β => B.residual β Xs) :=
  ⟨h, eventually_of_ae (Eventually.of_forall (B.ae_concave_residual hiid))⟩

variable {I : Type*} [Fintype I] [Nonempty I] (D : I → Basin q)
  {Xs : ℕ → Ω → X}

/-- The empirical reference fit and the exact singularity penalty.
This can fluctuate on a much larger scale than a deterministic profile. -/
def empiricalScores (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (i : I) :=
  β * (x.1 * (D i).fit Xs x) + (D i).penalty x.1

/-- A simultaneous two-sided estimate for the full normalized posterior.
The multiplicative factor works for all positive prior reweightings,
observables and inverse temperatures in the given compact interval. -/
theorem uniform_posterior_of_tight
    (h : ∀ i, ConcaveRemainder P (fun β => (D i).residual β Xs))
    (ha : 0 < a) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, P.real {ω | ¬ ∀ β ∈ Icc a b,
      PosteriorBounds C (energies D β Xs (n, ω)) (empiricalScores D β Xs (n, ω))} ≤ ε := by
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  let δ := ε / Fintype.card I
  have hδ : 0 < δ := div_pos hε hc
  choose M hM using fun i => (h i).uniform ha hab hδ
  let K := ∑ i, |M i|
  refine ⟨exp (K + K), exp_pos _, ?_⟩
  filter_upwards [eventually_all.mpr hM] with n hn
  let bad (i : I) := {ω | ¬ ∀ β ∈ Icc a b, |(D i).residual β Xs (n, ω)| ≤ M i}
  have hb : P.real (⋃ i, bad i) ≤ ε := calc
    _ ≤ ∑ i, P.real (bad i) := measureReal_iUnion_fintype_le bad
    _ ≤ ∑ _i : I, δ := Finset.sum_le_sum fun i _ => hn i
    _ = ε := by simp [δ, mul_div_cancel₀ _ hc.ne']
  refine (measureReal_mono ?_).trans hb
  intro ω hω
  by_contra hbad
  simp only [bad, mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hbad
  apply hω
  intro β hβ
  have hu (i : I) : |(D i).residual β Xs (n, ω)| ≤ K :=
    (hbad i β hβ).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |M k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)))
  apply posterior_bounds
  intro i j
  rw [energies, energies, energy_eq, energy_eq, empiricalScores, empiricalScores,
    add_sub_add_comm, add_sub_cancel_left]
  exact (abs_sub _ _).trans (add_le_add (hu i) (hu j))

/-- An arbitrary data-dependent temperature in a fixed compact interval
and arbitrary additive charges on the basins. The posterior concentrates
iff the *empirical* score gaps diverge, with no loss integrability
assumption and no restriction on cross-basin ties. -/
theorem empirical_selection_iff_of_tight
    (h : ∀ i, ConcaveRemainder P (fun β => (D i).residual β Xs))
    (ha : 0 < a) (hab : a ≤ b) {u : ℕ × Ω → ℝ}
    (hu : ∀ᶠ x in inProbability P, u x ∈ Icc a b) (w : ℕ × Ω → I → ℝ) (i : I) :
    TendstoInMeasure P (fun n ω => posterior
      (energies D (u (n, ω)) Xs (n, ω) + w (n, ω)) i) atTop (fun _ => 1) ↔
      ∀ j, j ≠ i → Tendsto (fun x => (empiricalScores D (u x) Xs x + w x) j -
        (empiricalScores D (u x) Xs x + w x) i) (inProbability P) atTop := by
  rw [← tendsto_inProbability_iff
    (f := fun x => posterior (energies D (u x) Xs x + w x) i), posterior_tendsto_one_iff]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  have hr := ((h j).eval_tight_of_mem ha hab hu).sub ((h i).eval_tight_of_mem ha hab hu)
  constructor
  · intro hh
    refine (hr.neg.add_atTop hh).congr fun x => ?_
    simp only [Pi.add_apply, energies, energy_eq, empiricalScores]
    ring
  · intro hh
    refine (hr.add_atTop hh).congr fun x => ?_
    simp only [Pi.add_apply, energies, energy_eq, empiricalScores]
    ring

end Basin

end Rati.SLT.Phase
