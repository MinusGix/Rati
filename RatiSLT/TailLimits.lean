/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TailError

/-! # Transferring prior tail limits to posteriors

The only convergence required of the likelihoods is that their
posterior square costs approach the largest feasible square. They
can come from different experiments.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {a b c x y u l r t ε : ℝ}
  {L : ℕ → ℝ → ℝ} {n : ℕ}

/-- A sequence of signal likelihoods with maximal limiting square cost. -/
structure AtRadius (μ : Measure ℝ) (L : ℕ → ℝ → ℝ) : Prop where
  nonzero : μ unitInterval ≠ 0
  radius : 0 < priorRadius μ
  cont : ∀ n, Continuous (L n)
  pos : ∀ n x, 0 < L n x
  cost : Tendsto (fun n => priorCost μ (slice (L n))) atTop (𝓝 (priorRadius μ ^ 2))

theorem RadialSelection.atRadius [IsFiniteMeasure μ] (h : RadialSelection L r)
    (hμ : μ unitInterval ≠ 0) (hp : 0 < priorRadius μ) (hr : priorRadius μ ≤ r) :
    AtRadius μ L :=
  ⟨hμ, hp, h.cont, h.pos, h.cost hμ hr⟩

namespace AtRadius
variable [IsFiniteMeasure μ] (h : AtRadius μ L) {d e : ℝ}
  (hg : AEStronglyMeasurable g (μ.restrict unitInterval))
  (hb : ∀ᵐ x ∂μ.restrict unitInterval, g x ∈ Icc d e) (hde : d ≤ e)
include h hg hb hde

theorem eventually_between
    (ht : ∀ᶠ a in 𝓝[<] (priorRadius μ), Tail.mean μ a g ∈ Icc l u) (he : 0 < ε) :
    ∀ᶠ n in atTop, posteriorMean μ unitInterval g (slice (L n)) ∈ Ioo (l - ε) (u + ε) := by
  obtain ⟨a, ha, hh⟩ := (nhdsLT_basis_Ico _).eventually_iff.mp ht
  have ha' : max 0 a ∈ Ico 0 (priorRadius μ) := ⟨le_max_left _ _, max_lt h.radius ha⟩
  have hv := ((h.cost.const_sub (priorRadius μ ^ 2)).div_const
    (priorRadius μ ^ 2 - max 0 a ^ 2)).const_mul (e - d)
  rw [sub_self, zero_div, mul_zero] at hv
  filter_upwards [hv.eventually (gt_mem_nhds he)] with n hn
  have hx := Tail.envelope h.nonzero ha' (h.cont n) (h.pos n) hg hb hde
    (l := l) (u := u) (fun t h₁ => hh (Ico_subset_Ico_left (le_max_right _ _) h₁))
  exact ⟨(sub_lt_sub_left hn _).trans_le hx.1, hx.2.trans_lt (add_lt_add_right hn _)⟩

theorem cluster_between
    (ht : ∀ᶠ a in 𝓝[<] (priorRadius μ), Tail.mean μ a g ∈ Icc l u)
    (hc : MapClusterPt c atTop (fun n => posteriorMean μ unitInterval g (slice (L n)))) :
    c ∈ Icc l u := by
  obtain ⟨φ, hφ, he⟩ := hc.tendsto_subseq
  have hh (ε : ℝ) (hp : 0 < ε) : c ∈ Icc (l - ε) (u + ε) :=
    isClosed_Icc.mem_of_tendsto he
      ((hφ.tendsto_atTop.eventually (h.eventually_between hg hb hde ht hp)).mono
        fun _ hn => Ioo_subset_Icc_self hn)
  constructor
  · by_contra! hx
    linarith only [hx, (hh _ (half_pos (sub_pos.mpr hx))).1]
  by_contra! hx
  linarith only [hx, (hh _ (half_pos (sub_pos.mpr hx))).2]

theorem payoff
    (ht : Tendsto (fun a => Tail.mean μ a g) (𝓝[<] (priorRadius μ)) (𝓝 c)) :
    Tendsto (fun n => posteriorMean μ unitInterval g (slice (L n))) atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht' : ∀ᶠ a in 𝓝[<] (priorRadius μ), Tail.mean μ a g ∈ Icc (c - ε / 2) (c + ε / 2) :=
    ht.eventually (Icc_mem_nhds (sub_lt_self _ (half_pos he)) (lt_add_of_pos_right _ (half_pos he)))
  filter_upwards [h.eventually_between hg hb hde ht' (half_pos he)] with n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hn.1, hn.2]

end AtRadius

theorem Tail.near_radius [IsFiniteMeasure μ] (hμ : μ unitInterval ≠ 0) (hg : Continuous g)
    (he : ∀ x ∈ (μ.restrict unitInterval).support, |x| = priorRadius μ → g x = c) :
    Tendsto (fun a => Tail.mean μ a g) (𝓝[<] (priorRadius μ)) (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a, ha, hh⟩ := (reward_compact hμ).near_max continuous_abs hg he (half_pos hε)
  filter_upwards [Ioo_mem_nhdsLT ha] with t ht
  have hp := (Tail.mass_pos hμ).mpr ht.2
  let ν := μ.restrict unitInterval
  have hi : Integrable g ν := hg.integrableOn_Icc
  have hb : ∀ᵐ x ∂ν, x ∈ outside t → |g x - c| ≤ ε / 2 :=
    (show ∀ᵐ x ∂ν, x ∈ ν.support from Measure.support_mem_ae).mono fun x hx h =>
      (hh _ hx (ht.1.trans h)).le
  have hl := setIntegral_mono_on_ae (hi.sub (integrable_const c)).abs.integrableOn
    (integrable_const (ε / 2)) (outside_measurable t) hb
  simp only [Pi.sub_apply, setIntegral_const, smul_eq_mul] at hl
  rw [Real.dist_eq, Tail.mean, Tail.value, div_sub' hp.ne', abs_div, abs_of_pos hp,
    div_lt_iff₀ hp, Tail.mass, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub hi.integrableOn (integrable_const c)]
  exact (abs_integral_le_integral_abs.trans hl).trans_lt
    (by rw [mul_comm]; exact mul_lt_mul_of_pos_right (half_lt_self hε) hp)

theorem AtRadius.continuous_limit [IsFiniteMeasure μ] (h : AtRadius μ L) (hg : Continuous g)
    (ht : Tendsto (fun a => Tail.mean μ a g) (𝓝[<] (priorRadius μ)) (𝓝 c)) :
    Tendsto (fun n => posteriorMean μ unitInterval g (slice (L n))) atTop (𝓝 c) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hg.abs.continuousOn
    (f := fun x => |g x|)
  have hm := (abs_nonneg (g 0)).trans (hM (mem_image_of_mem _ (by norm_num)))
  exact h.payoff hg.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono
    (fun _ hx => abs_le.mp (hM (mem_image_of_mem _ hx)))) (neg_le_self hm) ht

theorem AtRadius.at_maximum [IsFiniteMeasure μ] (h : AtRadius μ L) (hg : Continuous g)
    (he : ∀ x ∈ (μ.restrict unitInterval).support, |x| = priorRadius μ → g x = c) :
    Tendsto (fun n => posteriorMean μ unitInterval g (slice (L n))) atTop (𝓝 c) :=
  h.continuous_limit hg (Tail.near_radius h.nonzero hg he)

end Rati.SLT.ProductModel
