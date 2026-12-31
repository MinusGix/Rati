/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Uniform

/-!
# Weighting the prior by a power of the loss

A positive learning coefficient puts a fixed fraction of each small
sublevel volume in an outer shell. On that shell the power weight is
comparable to the same power of the threshold. This raises the power
exponent by exactly r and preserves the multiplicity.
-/

noncomputable section
namespace Rati.SLT

open SingularLearningTheory MeasureTheory Filter Set Asymptotics
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {K g : W → ℝ} {l m c r : ℝ}

theorem weightedPrior_le (hS : MeasurableSet S) (hg : ∀ w ∈ S, g w ≤ c) :
    weightedPrior μ g S ≤ ENNReal.ofReal c * μ S := by
  rw [weightedPrior, withDensity_apply _ hS, ← setLIntegral_const]
  exact setLIntegral_mono' hS fun w hw => ENNReal.ofReal_le_ofReal (hg w hw)

theorem weightedPrior_finite (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hg : ∀ w ∈ S, g w ≤ c) : weightedPrior μ g S ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ) (weightedPrior_le hS hg)

/-- At least half the sublevel mass lies between ε/c and ε, for one c
independent of ε. The hypothesis l>0 is essential. -/
theorem sublevel_outer_shell (h : HasLLCExponentsOn μ S K l m) (hl : 0 < l) :
    ∃ c ≥ (1 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      sublevelVol μ S K (ε/c) ≤ sublevelVol μ S K ε / 2 := by
  obtain ⟨A, hA, hu⟩ := h.1.exists_pos
  obtain ⟨B, hB, hd⟩ := h.2.exists_pos
  obtain ⟨c, hc, hsmall⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_neg_atTop hl).eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < (2 * A * B)⁻¹)))).exists
  have hc' : 0 < c := by linarith
  have hs := (tendsto_llcScale_div_const_ratio (lam := l) (theta := m) hc').eventually
    (gt_mem_nhds hsmall)
  have he := tendsto_div_const_nhdsGT_zero hc'
  have hp := llcScale_eventually_pos (lam := l) (theta := m)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hs, he.eventually hu.bound, hd.bound, hp, he.eventually hp] with ε hr h₁ h₂ h₃ h₄
  simp only [Real.norm_eq_abs, abs_of_nonneg (sublevelVol_nonneg _ _ _ _),
    abs_of_pos h₃, abs_of_pos h₄] at h₁ h₂
  have hr' := (div_lt_iff₀ h₃).mp hr
  rw [inv_mul_eq_div, lt_div_iff₀ (by positivity)] at hr'
  apply (mul_le_mul_iff_left₀ hB).mp
  linarith only [mul_le_mul_of_nonneg_left h₁ hB.le, h₂, hr']

/-- Any monotone weight of the loss can be estimated by retaining
just the outer shell for the lower bound. -/
theorem shell_bounds {g : ℝ → ℝ} (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hp : ∀ x > 0, 0 ≤ g x) (hg : MonotoneOn g (Ici 0))
    (hc : 1 ≤ c) {ε : ℝ} (hε : 0 < ε) :
    let V := sublevelVol μ S K
    let U := sublevelVol (weightedPrior μ (fun w => g (K w))) S K
    g (ε / c) * (V ε - V (ε / c)) ≤ U ε ∧ U ε ≤ g ε * V ε := by
  let D (t : ℝ) := S ∩ {w | K w ≤ t}
  let ν := weightedPrior μ (fun w => g (K w))
  have hD (t) : MeasurableSet (D t) := hS.inter (measurableSet_le hK measurable_const)
  have hfin : μ (D ε) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hμ
  have hc' := zero_lt_one.trans_le hc
  have hsub : D (ε / c) ⊆ D ε := fun w hw =>
    ⟨hw.1, hw.2.trans (div_le_self hε.le hc)⟩
  have hub : ν (D ε) ≤ ENNReal.ofReal (g ε) * μ (D ε) :=
    weightedPrior_le (hD ε) fun w hw => hg (h₀ w hw.1) hε.le hw.2
  have hnt := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := g ε)) hfin
  have hlb : ENNReal.ofReal (g (ε / c)) * μ (D ε \ D (ε/c)) ≤ ν (D ε) := by
    refine le_trans ?_ (measure_mono (μ := ν) (sdiff_subset (t := D (ε/c))))
    have hm := (hD ε).diff (hD (ε/c))
    unfold ν weightedPrior
    rw [← setLIntegral_const, withDensity_apply _ hm]
    refine setLIntegral_mono' hm fun w hw => ENNReal.ofReal_le_ofReal
      (hg (div_pos hε hc').le (h₀ w hw.1.1) ?_)
    exact le_of_not_ge fun h => hw.2 ⟨hw.1.1, h⟩
  have h₁ := ENNReal.toReal_mono (ne_top_of_le_ne_top hnt hub) hlb
  have h₂ := ENNReal.toReal_mono hnt hub
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp _ (div_pos hε hc')),
    ← measureReal_def, measureReal_sdiff hsub (hD _) hfin] at h₁
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp _ hε)] at h₂
  exact ⟨h₁, h₂⟩

/-- Weighting by K^r raises the exponent by r without a new geometric
calculation. This includes singular losses with arbitrary multiplicity. -/
theorem weightedPrior_loss_power (h : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hr : 0 ≤ r) :
    HasLLCExponentsOn (weightedPrior μ (fun w => K w ^ r)) S K (l + r) m := by
  obtain ⟨c, hc, hs⟩ := sublevel_outer_shell h hl
  obtain ⟨A, hA, hu⟩ := h.1.exists_pos
  obtain ⟨B, hB, hd⟩ := h.2.exists_pos
  let V := sublevelVol μ S K
  let U := sublevelVol (weightedPrior μ (fun w => K w ^ r)) S K
  have hc' : 0 < c := by linarith
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ‖U ε‖ ≤ A * ‖llcScale (l+r) m ε‖ ∧
      ‖llcScale (l+r) m ε‖ ≤ (2 * B * c ^ r) * ‖U ε‖ := by
    filter_upwards [hs, hu.bound, hd.bound, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hs' hu' hd' hε
    have hp : 0 < ε := hε.1
    have hl' := llcScale_pos (lam := l) (theta := m) hε
    have hn := llcScale_pos (lam := l+r) (theta := m) hε
    have hv : 0 ≤ V ε := sublevelVol_nonneg _ _ _ _
    have hw : 0 ≤ U ε := sublevelVol_nonneg _ _ _ _
    change ‖V ε‖ ≤ _ at hu'
    change _ ≤ B * ‖V ε‖ at hd'
    change V (ε/c) ≤ V ε / 2 at hs'
    obtain ⟨h₁, h₂⟩ := shell_bounds (g := fun x => x ^ r) hS hμ hK h₀
      (fun _ hx => Real.rpow_nonneg hx.le _)
      (fun _ hx _ _ h => Real.rpow_le_rpow hx h hr) hc hp
    have heq : llcScale (l + r) m ε = ε ^ r * llcScale l m ε := by
      rw [llcScale, llcScale, Real.rpow_add hp]
      ring
    simp only [Real.norm_eq_abs, abs_of_nonneg hv, abs_of_nonneg hw, abs_of_pos hn,
      abs_of_pos hl'] at hu' hd' ⊢
    rw [heq]
    constructor
    · exact h₂.trans ((mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ ε ^ r)).trans_eq
        (mul_left_comm _ _ _))
    · have hlower : ε ^ r * (V ε / 2) ≤ c ^ r * U ε := by
        rw [← div_le_iff₀' (by positivity), ← div_mul_eq_mul_div, ← Real.div_rpow hp.le hc'.le]
        exact (mul_le_mul_of_nonneg_left (by linarith only [hs'] : V ε / 2 ≤ V ε - V (ε/c))
          (by positivity)).trans h₁
      refine (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ ε ^ r)).trans ?_
      linarith only [mul_le_mul_of_nonneg_left hlower hB.le]
  exact ⟨isBigO_iff.mpr ⟨A, he.mono fun _ he' => he'.1⟩,
    isBigO_iff.mpr ⟨2 * B * c ^ r, he.mono fun _ he' => he'.2⟩⟩

theorem weightedPrior_loss (h : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) :
    HasLLCExponentsOn (weightedPrior μ K) S K (l + 1) m := by
  simpa only [Real.rpow_one] using weightedPrior_loss_power h hl hS hμ hK h₀ zero_le_one

end Rati.SLT
