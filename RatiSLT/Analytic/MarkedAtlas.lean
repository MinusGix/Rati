/-
Copyright (c) 2026 Rati Contributors, Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors, Rohan Hitchcock
-/
import RatiSLT.Analytic.Risk
import SLT.Resolution.AtlasDataExists
import SLT.Resolution.Outer
import SLT.Geometry.Manifold.Cutoff
import SLT.Resolution.Factorisation

/-!
# A common resolution for analytic observables

A named nonnegative analytic cost can be added to a semianalytic
description of the parameter region without changing that region.
By recording the names in the resolution construction we get the
monomial of every cost on every chart, with a smooth positive unit.
The chart maps, cutoff, optimizer and observation law are shared.

This permits simultaneous variation of analytic priors. The germ
condition is only imposed at the zeros of the excess loss.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ContDiff ENNReal

namespace MarkedAtlas

variable {d : ℕ} {K φ : (Fin d → ℝ) → ℝ} {W : Set (Fin d → ℝ)}

/-- An analytic cost can vanish at every minimizer. Its germ
must be nonzero there, as required of the new prior in Wat09. -/
structure Admissible (K : (Fin d → ℝ) → ℝ) (W : Set (Fin d → ℝ))
    (u : (Fin d → ℝ) → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ u W
  nonneg : ∀ w ∈ W, 0 ≤ u w
  germ : ∀ w ∈ W, K w = 0 → ¬ u =ᶠ[𝓝 w] 0

/-- Preserve the chosen defining functions as named chart factors.
Adapted from Rohan Hitchcock's proof of
`SingularLearningTheory.exists_atlasData_of_factor` in
`SLT.Resolution.AtlasDataExists` (Apache 2.0). The ordinary
existential statement forgets the list after normalizing it. Here
we only require nonzero germs on the zero fibre. -/
private theorem assemble (hW : IsCompact W)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hWU : W ⊆ U) (hKa : AnalyticOnNhd ℝ K U)
    (hK : ∀ w ∈ W, 0 ≤ K w) {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ W) (hK₀ : K w₀ = 0)
    (hKg : ∀ w ∈ W, K w = 0 → ¬ K =ᶠ[𝓝 w] 0)
    (hφg : ∀ w ∈ W, K w = 0 → ¬ φ =ᶠ[𝓝 w] 0)
    {U₂ : Set (Fin d → ℝ)} (hU₂ : IsOpen U₂) (hWU₂ : W ⊆ U₂)
    {φ₁ φ₂ : (Fin d → ℝ) → ℝ} (hφ₁ : ∀ w ∈ U₂, 0 < φ₁ w)
    (hφ₁s : ContDiffOn ℝ ∞ φ₁ U₂) (hφ₂ : ∀ w ∈ W, 0 ≤ φ₂ w)
    (hφ₂a : AnalyticOnNhd ℝ φ₂ U₂) (hφ : ∀ w ∈ U₂, φ w = φ₁ w * φ₂ w)
    {N : ℕ} {H : Fin N → (Fin d → ℝ) → ℝ}
    (hH : ∀ i, AnalyticOnNhd ℝ (H i) U)
    (hHg : ∀ i, ∀ w ∈ W, K w = 0 → ¬ H i =ᶠ[𝓝 w] 0)
    (hWH₀ : ∀ w ∈ U, (w ∈ W ↔ ∀ i, 0 ≤ H i w)) :
    ∃ A : AtlasData K φ W, ∀ i, ∃ j, A.H j = H i := by
  classical
  let U' := U ∩ U₂
  have hU' : IsOpen U' := hU.inter hU₂
  have hWU' : W ⊆ U' := subset_inter hWU hWU₂
  have hU'U₂ : U' ⊆ U₂ := inter_subset_right
  have hKa' : AnalyticOnNhd ℝ K U' := hKa.mono inter_subset_left
  have hφ₂a' : AnalyticOnNhd ℝ φ₂ U' := hφ₂a.mono hU'U₂
  have hHa : ∀ i, AnalyticOnNhd ℝ (H i) U' := fun i => (hH i).mono inter_subset_left
  have hWH : ∀ w ∈ U', (w ∈ W ↔ ∀ i, 0 ≤ H i w) := fun w hw => hWH₀ w hw.1
  have hHprod : ∀ w ∈ U', AnalyticAt ℝ (fun w ↦ ∏ i, H i w) w := fun w hw ↦
    Finset.analyticAt_fun_prod _ fun i _ ↦ hHa i w hw
  have hFa : AnalyticOnNhd ℝ (fun w ↦ K w * φ₂ w * ∏ i, H i w) U' := fun w hw ↦
    ((hKa' w hw).mul (hφ₂a' w hw)).mul (hHprod w hw)
  -- The zero set `W₀`.
  set W₀ : Set (Fin d → ℝ) := {w | w ∈ W ∧ K w = 0} with hW₀def
  have hKc : ContinuousOn K W := hKa.continuousOn.mono hWU
  have hW₀c : IsCompact W₀ := by
    have : W₀ = W ∩ K ⁻¹' {0} := by
      ext w
      simp [W₀]
    rw [this]
    exact hW.of_isClosed_subset
      (hKc.preimage_isClosed_of_isClosed hW.isClosed isClosed_singleton) inter_subset_left
  have hW₀U' : W₀ ⊆ U' := fun w hw ↦ hWU' hw.1
  have hgerm : ∀ w ∈ W₀, ¬ ((fun w ↦ K w * φ₂ w * ∏ i, H i w) =ᶠ[𝓝 w] 0) := by
    intro w hw hF
    have hKw : AnalyticAt ℝ K w := hKa w (hWU hw.1)
    have hφw : AnalyticAt ℝ φ₂ w := hφ₂a w (hWU₂ hw.1)
    rcases (hKw.mul hφw).eventuallyEq_zero_or_of_mul (hHprod w (hW₀U' hw)) hF with h | h
    · rcases hKw.eventuallyEq_zero_or_of_mul hφw h with h | h
      · exact hKg w hw.1 hw.2 h
      · exact not_eventuallyEq_zero_of_mul hU₂ (hWU₂ hw.1) hφ (hφg w hw.1 hw.2) h
    · obtain ⟨i, -, hi⟩ :=
        Finset.eventuallyEq_zero_of_prod Finset.univ (fun i _ ↦ hHa i w (hW₀U' hw)) h
      exact hHg i w hw.1 hw.2 hi
  -- The cover by resolutions.
  obtain ⟨RC⟩ :=
    exists_resolutionCover hU' hFa hW₀c hW₀U' hgerm ⟨w₀, hw₀, hK₀⟩
  -- The chart covers of the fibres over `T σ = W₀ ∩ closure (E σ)`.
  have hT : ∀ σ, IsCompact (W₀ ∩ closure (RC.E σ)) := fun σ ↦
    hW₀c.inter_right isClosed_closure
  have hTV : ∀ σ, W₀ ∩ closure (RC.E σ) ⊆ (RC.resolution σ).U := fun σ w hw ↦
    RC.closure_E_subset σ hw.2
  have hVU : ∀ σ, (RC.resolution σ).U ⊆ U' := RC.U_subset
  have hC : ∀ σ, Nonempty (ChartCover K φ₂ H (RC.resolution σ).π (W₀ ∩ closure (RC.E σ))) := fun σ ↦
    (RC.resolution σ).exists_chartCover (fun _ _ ↦ rfl) (hKa'.mono (hVU σ))
      (hφ₂a'.mono (hVU σ)) (fun i ↦ (hHa i).mono (hVU σ)) (hT σ) (hTV σ)
      fun w hw ↦ hw.1.2
  obtain ⟨C⟩ :
      Nonempty ((σ : RC.ι) → ChartCover K φ₂ H (RC.resolution σ).π (W₀ ∩ closure (RC.E σ))) :=
    ⟨fun σ ↦ Classical.choice (hC σ)⟩
  -- The compact base sets `Bcl σ = closure (B σ)` inside the saturated open sets.
  have hAo : ∀ σ, IsOpen ((C σ).saturated ((RC.resolution σ).U)) := fun σ ↦
    (C σ).isOpen_saturated
  have hTA : ∀ σ, W₀ ∩ closure (RC.E σ) ⊆ (C σ).saturated ((RC.resolution σ).U) := fun σ ↦
    (C σ).subset_saturated (hTV σ) (C σ).cover
  have hB : ∀ σ, ∃ B : Set (Fin d → ℝ), IsOpen B ∧ W₀ ∩ closure (RC.E σ) ⊆ B ∧
      closure B ⊆ (C σ).saturated ((RC.resolution σ).U) ∧ IsCompact (closure B) := fun σ ↦
    exists_open_between_and_isCompact_closure (hT σ) (hAo σ) (hTA σ)
  choose B hBo hTB hBA hBc using hB
  have hBV : ∀ σ, closure (B σ) ⊆ (RC.resolution σ).U := fun σ ↦
    (hBA σ).trans ((C σ).saturated_subset _)
  have hBO : ∀ σ, (RC.resolution σ).π ⁻¹' closure (B σ) ⊆ (C σ).smallUnion := fun σ ↦
    (preimage_mono (hBA σ)).trans ((C σ).preimage_saturated_subset _)
  have hPT : ∀ σ i, (RC.resolution σ).π ((C σ).P i) ∈ W₀ ∩ closure (RC.E σ) := fun σ i ↦
    (C σ).P_mem i
  have hPB : ∀ σ i, (RC.resolution σ).π ((C σ).P i) ∈ closure (B σ) := fun σ i ↦
    subset_closure (hTB σ (hPT σ i))
  -- The inner partitions of unity.
  have hρ : ∀ σ, Nonempty (ChartCover.InnerPartition (C σ) (closure (B σ))) := fun σ ↦
    (C σ).exists_innerPartition (hBc σ) (hBV σ) (hBO σ) (hPB σ)
  obtain ⟨ρ⟩ : Nonempty ((σ : RC.ι) → ChartCover.InnerPartition (C σ) (closure (B σ))) :=
    ⟨fun σ ↦ Classical.choice (hρ σ)⟩
  -- The threshold and the outer partition of unity.
  have hW₀Bu : ∀ w ∈ W, K w = 0 → w ∈ ⋃ σ, B σ := by
    intro w hw hK0
    obtain ⟨σ, hσ⟩ := mem_iUnion.mp (RC.cover ⟨hw, hK0⟩)
    exact mem_iUnion.mpr ⟨σ, hTB σ ⟨⟨hw, hK0⟩, subset_closure hσ⟩⟩
  obtain ⟨δ, hδ, hδB⟩ := IsCompact.exists_delta hW hKc hK (isOpen_iUnion hBo) hW₀Bu
  have hTδ : IsCompact {w | w ∈ W ∧ K w ≤ δ} := by
    have : {w | w ∈ W ∧ K w ≤ δ} = W ∩ K ⁻¹' Iic δ := by
      ext w
      simp
    rw [this]
    exact hW.of_isClosed_subset
      (hKc.preimage_isClosed_of_isClosed hW.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨ρO, hρOs, hρOnn, hρOsupp, hsum1, hsumle, hρOpos⟩ :=
    exists_smooth_partition hBo hTδ fun w hw ↦ hδB w hw.1 hw.2
  refine ⟨⟨hW, U', hU', hWU', N, H, hHa, hWH, hKa', hK, φ₁, φ₂, fun w hw ↦ hφ₁ w (hU'U₂ hw),
    hφ₁s.mono hU'U₂, hφ₂, hφ₂a', fun w hw ↦ hφ w (hU'U₂ hw), RC, C,
    fun σ ↦ closure (B σ), hBc, hBV, hBO, ρ, ρO, hρOs, hρOnn,
    fun σ w h ↦ subset_closure (hρOsupp σ w h), fun σ i ↦ ?_, δ, hδ,
    fun w hw hK ↦ hsum1 w ⟨hw, hK.le⟩, hsumle⟩, fun i => ⟨i,rfl⟩⟩
  refine hρOpos σ _ ⟨⟨(hPT σ i).1.1, ?_⟩, hTB σ (hPT σ i)⟩
  rw [(hPT σ i).1.2]
  exact hδ.le

variable {I : Type*} [Finite I] {u : I → (Fin d → ℝ) → ℝ}

/-- Append the costs as redundant domain inequalities. None of
the old boundary hypotheses are needed on a new function except
analyticity, nonnegativity on W and the fibre condition. -/
theorem data (hW : IsCompact W) (II : FundamentalConditionII φ W)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hWU : W ⊆ U) (hKa : AnalyticOnNhd ℝ K U)
    (hK : ∀ w ∈ W, 0 ≤ K w) {w₀ : Fin d → ℝ} (hw₀ : w₀ ∈ W) (hK₀ : K w₀ = 0)
    (hZ : ZeroSetConditions K φ W) (hu : ∀ i, Admissible K W (u i)) :
    ∃ A : AtlasData K φ W, ∀ i, ∃ j, A.H j = u i := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨U₀,N,H₀,hU₀,hWU₀,hH₀,hW_eq⟩ := II.semianalytic
  obtain ⟨H,hHa,hHg,hHW⟩ := exists_normalized_semianalytic hU₀ hH₀
  obtain ⟨U₂,hU₂,hWU₂,φ₁,φ₂,hφ₁,hφ₁s,hφ₂,hφ₂a,hφ⟩ := II.factor
  let V := U ∩ U₀ ∩ ⋂ i, {x | AnalyticAt ℝ (u i) x}
  have ho : IsOpen V :=
    (hU.inter hU₀).inter (isOpen_iInter_of_finite fun i => isOpen_analyticAt ℝ (u i))
  have hV : W ⊆ V := fun w hw => ⟨⟨hWU hw,hWU₀ hw⟩,
    mem_iInter.mpr fun i => (hu i).analytic w hw⟩
  let e := Fintype.equivFin (I ⊕ Fin N)
  let f := Sum.elim u H
  let J := f ∘ e.symm
  have hf (i) : AnalyticOnNhd ℝ (f i) V := by
    cases i with
    | inl i => exact fun w hw => mem_iInter.mp hw.2 i
    | inr i => exact (hHa i).mono fun w hw => hw.1.2
  have hg (i) (w) (hw : w ∈ W) (hz : K w = 0) : ¬ f i =ᶠ[𝓝 w] 0 := by
    cases i with
    | inl i => exact (hu i).germ w hw hz
    | inr i => exact hHg i w (hWU₀ hw)
  have he (w) (hw : w ∈ V) : w ∈ W ↔ ∀ i, 0 ≤ J i w := by
    have hh := (hW_eq w hw.1.2).trans (hHW w hw.1.2)
    constructor
    · intro h i
      change 0 ≤ f (e.symm i) w
      cases e.symm i with
      | inl i => exact (hu i).nonneg w h
      | inr i => exact hh.mp h i
    · intro h
      refine hh.mpr fun i => ?_
      simpa only [J,comp_apply,e.symm_apply_apply,f,Sum.elim_inr] using h (e (.inr i))
  obtain ⟨A,hA⟩ := assemble hW ho hV (hKa.mono fun _ hw => hw.1.1) hK hw₀ hK₀
    hZ.loss_germ hZ.prior_germ hU₂ hWU₂ hφ₁ hφ₁s hφ₂ hφ₂a hφ
    (H := J) (fun i => hf (e.symm i)) (fun i => hg (e.symm i)) he
  refine ⟨A,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hA (e (.inl i))
  exact ⟨j,by simpa only [J,comp_apply,e.symm_apply_apply,f,Sum.elim_inl] using hj⟩

/-- Simultaneous principalization in the coordinates of a fixed
resolution of the original learning problem. -/
structure Factor (R : ResolutionAtlas K φ W) (v : (Fin d → ℝ) → ℝ) where
  order : R.ι → Fin d → ℕ
  unit : R.ι → (Fin d → ℝ) → ℝ
  pos : ∀ a, ∀ x ∈ cube d (R.b a), 0 < unit a x
  smooth : ∀ a, ContDiffOn ℝ 1 (unit a) (cube d (R.b a))
  eq : ∀ a, ∀ x ∈ cube d (R.b a),
    v (R.g a x) = (∏ j, x j ^ order a j) * unit a x

/-- Every named nonnegative inequality yields a positive smooth
unit on each closed cube, including on the exceptional faces.
Taking absolute values absorbs all orthant signs at once. -/
def factor (A : AtlasData K φ W) [Nonempty A.ι] (i : Fin A.N)
    (hi : ∀ w ∈ W, 0 ≤ A.H i w) : Factor A.toResolutionAtlas (A.H i) where
  order a j := 2 * ((A.C a.1).ch a.2.1).kH i j
  unit a x :=
    let c := (A.C a.1).ch a.2.1
    |c.cH i (orthantSq a.2.2.1 x) * (∏ j, orthantSign a.2.2.1 j ^ c.kH i j)|
  pos a x hx := by
    let c := (A.C a.1).ch a.2.1
    have h := c.cube_subset_obox ((A.C a.1).cube_subset _ hx)
    exact abs_pos.mpr (mul_ne_zero (c.cH_ne i _ (c.orthantSq_mem_O _ h))
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (orthantSign_ne_zero _ j)))
  smooth a x hx := by
    let c := (A.C a.1).ch a.2.1
    let ε := a.2.2.1
    have h := c.cube_subset_obox ((A.C a.1).cube_subset _ hx)
    have ho := c.orthantSq_mem_O ε h
    have ha := AnalyticAt.comp (f := orthantSq ε) (c.cH_analytic i _ ho)
      (analyticOnNhd_orthantSq ε x (mem_univ _))
    have hsign : (∏ j, orthantSign ε j ^ c.kH i j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (orthantSign_ne_zero ε j)
    exact ((ha.mul (analyticAt_const
      (v := ∏ j, orthantSign ε j ^ c.kH i j))).contDiffAt.abs (n := 1)
        (mul_ne_zero (c.cH_ne i _ ho) hsign)).contDiffWithinAt
  eq a x hx := by
    let c := (A.C a.1).ch a.2.1
    let ε := a.2.2.1
    have h := c.cube_subset_obox ((A.C a.1).cube_subset _ hx)
    change A.H i (c.chartMap ε x) = _
    have hp : 0 ≤ A.H i (c.chartMap ε x) := hi _ (A.chartMap_mapsTo a hx)
    rw [← abs_of_nonneg hp,c.H_chartMap i ε h,abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun j _ => pow_nonneg (mem_cube.mp hx j).1 _),
      mul_comm]

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]

/-- A single atlas for an arbitrary finite family of cost functions.
Strict positivity at chart origins is preserved for the unmarked prior. -/
theorem simultaneous (B : Basin q) {v : I → (Fin B.d → ℝ) → ℝ}
    (hv : ∀ i, Admissible (excessLoss q B.p B.w₀) B.W (v i)) :
    ∃ R : ResolutionAtlas (excessLoss q B.p B.w₀) B.φ B.W,
      (∀ a, 0 < R.weight a 0) ∧ Nonempty (∀ i, Factor R (v i)) := by
  obtain ⟨U,ho,hw,hK⟩ := B.standing.analyticOnNhd_excessLoss
  obtain ⟨A,hA⟩ := data B.standing.compact B.prior ho hw hK
    B.standing.rfv.excessLoss_nonneg B.standing.mem (excessLoss_self q B.p B.w₀) B.zeroSet hv
  let := A.nonempty_ι B.zeroSet.sublevel_mass
  refine ⟨A.toResolutionAtlas,A.weight_pos,⟨fun i => ?_⟩⟩
  exact (hA i).choose_spec ▸ factor A (hA i).choose
    (by rw [(hA i).choose_spec]; exact (hv i).nonneg)

variable {J : Type*} [Fintype J] {v : J → (Fin d → ℝ) → ℝ}
  {R : ResolutionAtlas K φ W}

/-- Multi-index of powers on a family of analytic marks. -/
def product (v : J → (Fin d → ℝ) → ℝ) (n : J → ℕ) (w : Fin d → ℝ) : ℝ :=
  ∏ i, v i w ^ n i

theorem Admissible.pow {f : (Fin d → ℝ) → ℝ} (hf : Admissible K W f) (n : ℕ) :
    Admissible K W (fun w => f w ^ n) where
  analytic w hw := (hf.analytic w hw).pow n
  nonneg w hw := pow_nonneg (hf.nonneg w hw) _
  germ w hw hK he := by
    apply hf.germ w hw hK
    filter_upwards [he] with z hz
    exact eq_zero_of_pow_eq_zero (show f z ^ n = 0 from hz)

/-- Multi-indices include zero powers and the empty family. -/
theorem Admissible.product (hv : ∀ i, Admissible K W (v i)) (n : J → ℕ) :
    Admissible K W (MarkedAtlas.product v n) where
  analytic w hw := Finset.analyticAt_fun_prod _ fun i _ => ((hv i).pow (n i)).analytic w hw
  nonneg w hw := Finset.prod_nonneg fun i _ => pow_nonneg ((hv i).nonneg w hw) _
  germ w hw hK he := by
    obtain ⟨i,_,hi⟩ := Finset.eventuallyEq_zero_of_prod Finset.univ
      (fun i _ => ((hv i).pow (n i)).analytic w hw) he
    exact ((hv i).pow (n i)).germ w hw hK hi

/-- Every order is linear in the powers, even across a change of
minimizing chart or of multiplicity. -/
def Factor.product (F : ∀ i, Factor R (v i)) (n : J → ℕ) :
    Factor R (MarkedAtlas.product v n) where
  order a j := ∑ i, n i * (F i).order a j
  unit a x := ∏ i, (F i).unit a x ^ n i
  pos a x hx := Finset.prod_pos fun i _ => pow_pos ((F i).pos a x hx) _
  smooth a := contDiffOn_prod (f := fun i x => (F i).unit a x ^ n i)
    fun i _ => ((F i).smooth a).pow _
  eq a x hx := by
    simp only [MarkedAtlas.product,fun i => (F i).eq a x hx,mul_pow,
      Finset.prod_mul_distrib,← Finset.prod_pow,← pow_mul]
    rw [Finset.prod_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm (n i)]

end MarkedAtlas

end Rati.SLT.Phase.Basin
