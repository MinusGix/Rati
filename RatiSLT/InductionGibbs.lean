/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionBlocks
import RatiSLT.RescaledVolumes

/-!
# Every regular Gibbs curve admits the same efficient short seller

The cost need not have its own sublevel exponents. Its unnormalized
posterior numerator is decreasing. The original volume law bounds
the relative change of the denominator over a fixed dilation. Together
they rule out large upward spikes of the discount.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Filter MeasureTheory SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {K g : W → ℝ}
  {l m r : ℝ}

structure Volume (μ : Measure W) (S : Set W) (K : W → ℝ) (l m : ℝ) : Prop where
  law : HasLLCExponentsOn μ S K l m
  region : MeasurableSet S
  finite : μ S ≠ ⊤
  measurable : Measurable K
  nonneg : ∀ w ∈ S, 0 ≤ K w

structure Cost (μ : Measure W) (S : Set W) (g : W → ℝ) : Prop where
  measurable : Measurable g
  nonneg : ∀ w ∈ S, 0 ≤ g w
  finite : weightedPrior μ g S ≠ ⊤

/-- Calendar n has accumulated information nʳ. -/
def curve (μ : Measure W) (S : Set W) (g K : W → ℝ) (r : ℝ) : Pay :=
  fun n => gibbsCost μ S g K ((n:ℝ)^r)

theorem laplace_ge (μ : Measure W) (S : Set W) (K : W → ℝ) (s : ℝ) :
    0 ≤ laplaceIntegral μ S K s := integral_nonneg fun _ => (Real.exp_pos _).le

theorem kernel {s : ℝ} (hS : MeasurableSet S) (hf : μ S ≠ ⊤) (hk : Measurable K)
    (hn : ∀ w ∈ S, 0 ≤ K w) (hs : 0 ≤ s) :
    IntegrableOn (fun w => Real.exp (-(s * K w))) S μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hf.lt_top⟩
  refine (integrable_const (μ := μ.restrict S) (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem hS] with w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg hs (hn w hw)

theorem decreasing {s t : ℝ} (hS : MeasurableSet S) (hf : μ S ≠ ⊤) (hk : Measurable K)
    (hn : ∀ w ∈ S, 0 ≤ K w) (hs : 0 ≤ s) (hst : s ≤ t) :
    laplaceIntegral μ S K t ≤ laplaceIntegral μ S K s :=
  setIntegral_mono_on (kernel hS hf hk hn (hs.trans hst)) (kernel hS hf hk hn hs) hS
    fun w hw => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hst (hn w hw)))

namespace Volume

variable (h : Volume μ S K l m)
include h

theorem positive {s : ℝ} (hs : 0 ≤ s) : 0 < laplaceIntegral μ S K s := by
  obtain ⟨a, ha, _, _, hl⟩ := uniform_laplace_bounds h.law h.region h.finite h.measurable h.nonneg
  let t := max 2 s
  have ht : 2 ≤ t := le_max_left ..
  have hpos := laplaceScale_pos (lam := l) (theta := m) (by linarith : 1 < t)
  exact ((mul_pos ha hpos).trans_le (hl t ht).1).trans_le
    (decreasing h.region h.finite h.measurable h.nonneg hs (le_max_right ..))

theorem dilation {D : ℝ} (hD : 0 < D) :
    ∃ C > (0:ℝ), ∀ᶠ s in atTop, laplaceIntegral μ S K s ≤ C * laplaceIntegral μ S K (D*s) := by
  obtain ⟨a, ha, b, hb, hl⟩ := uniform_laplace_bounds h.law h.region h.finite h.measurable h.nonneg
  have hd := Real.rpow_pos_of_pos hD (-l)
  let η := D ^ (-l) / 2
  have he : 0 < η := half_pos hd
  refine ⟨b / (a * η), by positivity, ?_⟩
  filter_upwards [(laplaceScale_dilation l m hD).eventually (lt_mem_nhds (half_lt_self hd)),
    eventually_ge_atTop (2:ℝ), (tendsto_id.const_mul_atTop hD).eventually_ge_atTop 2]
    with s H hs ht
  have hpos := laplaceScale_pos (lam := l) (theta := m) (by linarith : 1 < s)
  have e : η * laplaceScale l m s ≤ laplaceScale l m (D*s) :=
    ((lt_div_iff₀ hpos).mp H).le
  refine (hl s hs).2.trans ?_
  calc
    _ = b / (a * η) * (a * (η * laplaceScale l m s)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left e ha.le).trans (hl _ ht).1) (by positivity)

theorem curve_ge (c : Cost μ S g) (r : ℝ) (n : ℕ) : 0 ≤ curve μ S g K r n := by
  rw [curve, gibbsCost_eq_ratio h.region c.measurable c.nonneg]
  exact div_nonneg (laplace_ge ..) (laplace_ge ..)

theorem regular (c : Cost μ S g) (hr : 0 < r) : NoSpike (curve μ S g K r) := by
  obtain ⟨C, hc, hD⟩ := h.dilation (D := (8:ℝ)^r) (by positivity)
  have hT : Tendsto (fun n : ℕ => (n:ℝ)^r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hn⟩ := eventually_atTop.mp (hT.eventually hD)
  refine ⟨C, hc, N, fun i hi j hij hj => ?_⟩
  have le : (i:ℝ)^r ≤ (j:ℝ)^r := Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hij) hr.le
  have up : (j:ℝ)^r ≤ (8:ℝ)^r * (i:ℝ)^r := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hj) hr.le
  have a := decreasing h.region c.finite h.measurable h.nonneg (by positivity) le
  have b := (hn i hi).trans (mul_le_mul_of_nonneg_left
    (decreasing h.region h.finite h.measurable h.nonneg (by positivity) up) hc.le)
  simp only [curve, gibbsCost_eq_ratio h.region c.measurable c.nonneg]
  rw [← mul_div_assoc, div_le_div_iff₀ (h.positive (by positivity)) (h.positive (by positivity))]
  refine (mul_le_mul a b (laplace_ge ..) (laplace_ge ..)).trans_eq ?_
  ring

theorem exploits (c : Cost μ S g) (hr : 0 < r) : Exploit (curve μ S g K r) blind :=
  blind_exploits (h.curve_ge c r) (h.regular c hr)

end Volume

end Rati.SLT.Disclosure
