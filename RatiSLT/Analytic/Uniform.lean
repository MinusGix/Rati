/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import SLT.FreeEnergy
import SLT.EmpiricalProcess

/-!
# Uniform integrability at the second moment endpoint

The empirical process of Wat09 Theorem 5.9 has a uniformly
integrable **squared** sup norm under the same local summable L²
expansions that give weak convergence. No L⁴ expansion is required.

For a scalar coefficient, truncate the observation, apply the fourth
moment estimate only to the bounded part, and control the tail by
the L² contraction of centered iid sums. On one patch sum the
restricted norms by Minkowski. The coefficient budget from the
expansion dominates this series uniformly in the event and sample
size. Finish with a finite cover, then pass from uniform integrability
in mathlib to the expectation theorem of the vendored library.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter MeasureTheory Topology Set Real ProbabilityTheory SingularLearningTheory
open scoped ENNReal

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {Xs : ℕ → Ω → X}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- A scalar centered empirical process in square-root units. -/
def Response.statistic (q : Measure X) (Xs : ℕ → Ω → X) (g : X → ℝ) (n : ℕ) (ω : Ω) :=
  (√n)⁻¹ * ∑ k ∈ Finset.range n, (g (Xs k ω) - ∫ x, g x ∂q)

namespace Uniform

open Response
variable {g : X → ℝ}

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
private theorem meas (hiid : IsIIDSample q Xs P) (hm : Measurable g) (n : ℕ) :
    Measurable (statistic q Xs g n) := by
  unfold statistic
  refine measurable_const.mul (Finset.measurable_fun_sum (Finset.range n) fun k _ => ?_)
  exact (hm.comp (hiid.measurePreserving k).measurable).sub measurable_const

private theorem two (hiid : IsIIDSample q Xs P) (hm : Measurable g) (hg : MemLp g 2 q) (n : ℕ) :
    eLpNorm (statistic q Xs g n) 2 P ≤ eLpNorm g 2 q := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (meas hiid hm n).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  exact rpow_lintegral_enorm_sq_empiricalSum_le (fun i => (hiid.measurePreserving i).measurable)
    (fun i => (hiid.measurePreserving i).map_eq) hiid.indep hm hg n

private theorem four (hiid : IsIIDSample q Xs P) (hm : Measurable g)
    (hg : MemLp g (2 * (2 : ℕ) : ℝ≥0∞) q) (n : ℕ) :
    eLpNorm (statistic q Xs g n) 4 P ≤ 2 ^ (2 + 1) * eLpNorm g 4 q := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top (meas hiid hm n).aestronglyMeasurable]
  have h := rpow_lintegral_enorm_pow_empiricalSum_le
    (fun i => (hiid.measurePreserving i).measurable)
    (fun i => (hiid.measurePreserving i).map_eq) hiid.indep hm (m := 2) (by norm_num) hg n
  norm_num [statistic, ENNReal.rpow_ofNat] at h ⊢
  exact h

/-- Uniform integrability of squared scalar fluctuations, including
unbounded observations with only a second moment. -/
theorem statistic_ui (hiid : IsIIDSample q Xs P) (hm : Measurable g) (hg : MemLp g 2 q) :
    UniformIntegrable (statistic q Xs g) 2 P := by
  refine ⟨unifIntegrable_iff.mpr ?_, (iSup_le (two hiid hm hg)).trans_lt hg.eLpNorm_lt_top⟩
  intro ε hε
  have hε' : 0 < ε / 2 := ε.half_pos hε.ne'
  obtain ⟨M, hM, ht⟩ := hg.eLpNorm_indicator_norm_ge_pos_le hε'
  let S := {x | M ≤ ‖g x‖}
  have hs : MeasurableSet S := measurableSet_le measurable_const hm.norm
  let b := S.indicator g
  let a := g - b
  have hbm : Measurable b := hm.indicator hs
  have hb : MemLp b 2 q := hg.indicator hs.nullMeasurableSet
  have ham : Measurable a := hm.sub hbm
  have ha : MemLp a 4 q := by
    apply MemLp.of_bound ham.aestronglyMeasurable M
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S
    · simpa [a, b, hx] using hM.le
    simpa [a, b, hx] using (le_of_not_ge (show ¬ M ≤ ‖g x‖ from hx))
  have he (n) : statistic q Xs g n = statistic q Xs b n + statistic q Xs a n := by
    funext ω
    simp only [statistic, a, integral_sub (hg.integrable (by norm_num))
      (hb.integrable (by norm_num)), Pi.sub_apply, Finset.sum_sub_distrib, Pi.add_apply,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hC : (2:ℝ≥0∞) ^ (2 + 1) * eLpNorm a 4 q ≠ ∞ :=
    ENNReal.mul_ne_top (by finiteness) ha.eLpNorm_ne_top
  have hl := ENNReal.Tendsto.const_mul
    (tendsto_id (x := 𝓝 (0 : ℝ≥0∞)) |>.ennrpow_const (1/2 - 1/4)) (Or.inr hC)
  rw [ENNReal.zero_rpow_of_pos (by norm_num), mul_zero] at hl
  obtain ⟨δ, hδ, hu⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.mp
    (ENNReal.tendsto_nhds_zero.mp hl _ hε')
  refine ⟨δ, hδ, fun n s h => ?_⟩
  rw [he]
  refine (eLpNorm_add_le one_le_two).trans
    ((add_le_add ?_ ?_).trans_eq (ENNReal.add_halves ε))
  · exact ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (two hiid hbm hb n)).trans ht
  · refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞) ≤ 4)
      (meas hiid ham n).aestronglyMeasurable).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]
    have hu' := (eLpNorm_mono_measure _ (Measure.restrict_le_self (μ := P) (s := s))).trans
      (four hiid ham (by norm_num; exact ha) n)
    exact (mul_le_mul_left hu' _).trans (hu h)

/-! ## Restricted second moments on patches -/

/-- Worst-case restricted norm over all samples and small events. -/
private def modulus (P : Measure Ω) (Y : ℕ → Ω → ℝ) (r : ℝ≥0∞) :=
  ⨆ (n : ℕ) (s : Set Ω) (_ : P s ≤ r), eLpNorm (Y n) 2 (P.restrict s)

private theorem modulus_le (hiid : IsIIDSample q Xs P) (hm : Measurable g) (hg : MemLp g 2 q)
    (r : ℝ≥0∞) : modulus P (statistic q Xs g) r ≤ eLpNorm g 2 q :=
  iSup_le fun n => iSup_le fun _ => iSup_le fun _ =>
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (two hiid hm hg n)

variable {U : Type*} [MetricSpace U] {f : X → U → ℝ} {B : Set U}
  (F : L2Expansion q f B)

private def budget (Xs : ℕ → Ω → X) (P : Measure Ω) (r : ℝ≥0∞) :=
  ∑' i, ENNReal.ofReal (F.c i) * modulus P (F.coefficientProcess Xs i) r

private theorem budget_finite (hiid : IsIIDSample q Xs P) (r : ℝ≥0∞) :
    budget F Xs P r ≠ ∞ :=
  ne_top_of_le_ne_top (F.tsum_ofReal_mul_eLpNorm_ne_top F.c_nonneg F.summable_c)
    (tsum_le_tsum fun i => mul_le_mul_right
      (modulus_le hiid (F.b_measurable i) (F.b_memLp i) r) _)

private theorem budget_limit (hiid : IsIIDSample q Xs P) :
    Tendsto (budget F Xs P) (𝓝 0) (𝓝 0) := by
  let : MeasurableSpace F.ι := ⊤
  let : MeasurableSingletonClass F.ι := ⟨fun _ => trivial⟩
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := Measure.count)
    (l := 𝓝 (0 : ℝ≥0∞)) (f := fun _ => 0)
    (F := fun r i => ENNReal.ofReal (F.c i) * modulus P (F.coefficientProcess Xs i) r)
    (fun i => ENNReal.ofReal (F.c i) * eLpNorm (F.b i) 2 q)
    (Eventually.of_forall fun _ => measurable_of_countable _)
    (Eventually.of_forall fun r => Eventually.of_forall fun i =>
      mul_le_mul_right (modulus_le hiid (F.b_measurable i) (F.b_memLp i) r) _)
    (by rw [lintegral_count]; exact F.tsum_ofReal_mul_eLpNorm_ne_top F.c_nonneg F.summable_c)
    (Eventually.of_forall fun i => by
      have hh : Tendsto (modulus P (F.coefficientProcess Xs i)) (𝓝 0) (𝓝 0) :=
        (statistic_ui hiid (F.b_measurable i) (F.b_memLp i)).unifIntegrable
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (F.c i))
        hh (Or.inr ENNReal.ofReal_ne_top))
  simp only [lintegral_count, tsum_zero] at h
  exact h

private theorem root_sq (a : ℝ≥0∞) : (a ^ 2) ^ (1/2:ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((2:ℕ):ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
private theorem patch (hiid : IsIIDSample q Xs P) (n : ℕ) {s : Set Ω} {r : ℝ≥0∞}
    (hs : P s ≤ r) :
    (∫⁻ ω in s, (∑' i, ENNReal.ofReal (F.c i) * ‖F.coefficientProcess Xs i n ω‖ₑ) ^ 2 ∂P)
      ^ (1 / 2 : ℝ) ≤ budget F Xs P r := by
  have hX i := (hiid.measurePreserving i).measurable
  have hm := F.measurable_coefficientProcess Xs hX
  have h := lintegral_tsum_sq_le (P := P.restrict s)
    (g := fun i ω => ENNReal.ofReal (F.c i) * ‖F.coefficientProcess Xs i n ω‖ₑ)
    (fun i => measurable_const.mul (hm i n).eNorm)
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [root_sq]
  refine tsum_le_tsum fun i => ?_
  simp_rw [mul_pow]
  rw [lintegral_const_mul _ ((hm i n).eNorm.pow_const _), ENNReal.mul_rpow_of_nonneg _ _
    (by norm_num), root_sq]
  refine mul_le_mul_right (le_trans ?_ (le_iSup_of_le n (le_iSup_of_le s (le_iSup_of_le hs
    le_rfl)))) _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (hm i n).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_two, le_refl]

/-- At the minimal square-integrable exponent, even the squared
maximum of the field is uniformly integrable. The statement holds
for any continuous version with the specified empirical evaluations. -/
theorem process [CompactSpace U] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] (E : EmpiricalProcessLimit q f Xs P Q)
    (hiid : IsIIDSample q Xs P) (hc : ∀ᵐ x ∂q, Continuous (f x))
    (hloc : ∀ u, ∃ B, IsOpen B ∧ u ∈ B ∧ Nonempty (L2Expansion q f B)) :
    UniformIntegrable (fun n ω => ‖E.Ψ n ω‖ ^ 2) 1 P := by
  classical
  choose A ho ha hF using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover A ho fun u _ =>
    mem_iUnion.mpr ⟨u, ha u⟩
  have cover (u) : ∃ i : t, u ∈ A i := by
    simpa [Subtype.exists] using ht (mem_univ u)
  let G (i : t) := (hF i).some
  let H (i : t) := (G i).patchMajorants Xs (fun k => (hiid.measurePreserving k).measurable)
    (fun k => (hiid.measurePreserving k).map_eq) hiid.indep
    (TopologicalSpace.IsSeparable.of_separableSpace _) (hc.mono fun _ h => h.continuousOn)
    E.Ψ_ae_eq
  let D r := (∑ i : t, budget (G i) Xs P r) ^ 2
  have bound (n) (s : Set Ω) {r} (hs : P s ≤ r) :
      eLpNorm (fun ω => ‖E.Ψ n ω‖ ^ 2) 1 (P.restrict s) ≤ D r := by
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((E.Ψ_measurable n).norm.pow_const (2 : ℕ)).aestronglyMeasurable]
    simp only [eNorm_pow, eNorm_norm, ContinuousMap.eNorm_eq_iSup_eNorm]
    calc
      _ ≤ (∫⁻ ω in s, (∑ i : t, (H i).S n ω) ^ 2 ∂P) := by
        refine lintegral_mono_ae ?_
        filter_upwards [(ae_all_iff.mpr fun i : t => (H i).enorm_le n).filter_mono
          ae_restrict_le] with ω hw
        gcongr
        refine iSup_le fun u => ?_
        obtain ⟨i, hi⟩ := cover u
        exact (hw i u hi).trans (Finset.single_le_sum
          (f := fun j : t => (H j).S n ω) (fun _ _ => zero_le) (Finset.mem_univ i))
      _ ≤ _ := by
        refine (lintegral_sum_sq_le (fun i => (H i).S_measurable n) Finset.univ).trans ?_
        exact pow_le_pow_left₀ zero_le (Finset.sum_le_sum fun i _ => patch (G i) hiid n hs) _
  constructor
  · have hl := (tendsto_finsetSum Finset.univ fun i _ => budget_limit (G i) hiid).ennrpow_const 2
    simp only [ENNReal.rpow_two, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hl
    refine tendsto_nhds_bot_mono hl (Eventually.of_forall fun r =>
      iSup_le fun n => iSup_le fun s => iSup_le fun hs => bound n s hs)
  · have hD : D ∞ ≠ ∞ :=
      ENNReal.pow_ne_top (ENNReal.sum_ne_top.mpr fun i _ => budget_finite (G i) hiid ∞)
    refine (iSup_le (a := D ∞) fun n => ?_).trans_lt hD.lt_top
    simpa only [Measure.restrict_univ] using bound n univ le_top

/-- Apply the process bound to an L²-analytic likelihood, including
the normalized tail in Watanabe's resolution. -/
theorem analytic {d : ℕ} {W : Set (Fin d → ℝ)} (hW : IsCompact W)
    {g : X → (Fin d → ℝ) → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q]
    (E : EmpiricalProcessLimit q (fun x (w : W) => g x w) Xs P Q)
    (hiid : IsIIDSample q Xs P) (hc : ∀ᵐ x ∂q, ContinuousOn (g x) W)
    (hg : LsValuedAnalytic 2 q g W) :
    letI : CompactSpace W := isCompact_iff_compactSpace.mp hW
    UniformIntegrable (fun n ω => ‖E.Ψ n ω‖ ^ 2) 1 P := by
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  refine process E hiid ?_ fun u => ?_
  · filter_upwards [hc] with x hx
    exact continuousOn_iff_continuous_domRestrict.mp hx
  obtain ⟨S, ho, hu, G, -⟩ := LsValuedAnalytic.loc (by norm_num) hg u
  exact ⟨S, ho, hu, ⟨G⟩⟩

/-! ## From restricted norms to expected values -/

section First

variable {Y Z : ℕ → Ω → ℝ}
omit [IsProbabilityMeasure P]

theorem integrable (h : UniformIntegrable Y 1 P) (n : ℕ) : Integrable (Y n) P :=
  memLp_one_iff_integrable.mp
    ((le_iSup (fun k => eLpNorm (Y k) 1 P) n).trans_lt h.iSup_eLpNorm_lt)

theorem bounded (h : UniformIntegrable Y 1 P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (∫ ω, |Y n ω| ∂P) ≤ C := by
  refine ⟨(⨆ n, eLpNorm (Y n) 1 P).toReal, ENNReal.toReal_nonneg, fun n => ?_⟩
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm (h.aestronglyMeasurable n),
    ← eLpNorm_one_eq_lintegral_eNorm (h.aestronglyMeasurable n)]
  exact ENNReal.toReal_mono h.iSup_eLpNorm_lt.ne (le_iSup (fun i => eLpNorm (Y i) 1 P) n)

theorem add (hY : UniformIntegrable Y 1 P) (hZ : UniformIntegrable Z 1 P) :
    UniformIntegrable (Y + Z) 1 P := by
  refine ⟨hY.unifIntegrable.add hZ.unifIntegrable, ?_⟩
  refine lt_of_le_of_lt (iSup_le fun n => ?_)
    (ENNReal.add_lt_top.mpr ⟨hY.iSup_eLpNorm_lt, hZ.iSup_eLpNorm_lt⟩)
  exact (eLpNorm_add_le le_rfl).trans (add_le_add (le_iSup (fun i => eLpNorm (Y i) 1 P) n)
    (le_iSup (fun i => eLpNorm (Z i) 1 P) n))

theorem mul (h : UniformIntegrable Y 1 P) (c : ℝ) :
    UniformIntegrable (fun n ω => c * Y n ω) 1 P := by
  change UniformIntegrable (fun n => c • Y n) 1 P
  constructor
  · have hl := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) h.unifIntegrable (Or.inr (by finiteness))
    rw [mul_zero] at hl
    refine tendsto_nhds_bot_mono hl (Eventually.of_forall fun r =>
      iSup_le fun n => iSup_le fun s => iSup_le fun hs => ?_)
    rw [eLpNorm_const_smul]
    refine mul_le_mul_right ?_ _
    exact le_iSup_of_le n (le_iSup_of_le s (le_iSup_of_le hs (le_refl _)))
  · refine lt_of_le_of_lt (iSup_le fun n => ?_)
      (ENNReal.mul_lt_top (by finiteness : ‖c‖ₑ < ∞) h.iSup_eLpNorm_lt)
    rw [eLpNorm_const_smul]
    exact mul_le_mul_right (le_iSup (fun i => eLpNorm (Y i) 1 P) n) _

theorem sum {I : Type*} {D : I → ℕ → Ω → ℝ} (s : Finset I)
    (h : ∀ i, UniformIntegrable (D i) 1 P) :
    UniformIntegrable (fun n ω => ∑ i ∈ s, D i n ω) 1 P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact uniformIntegrable_const le_rfl ENNReal.one_ne_top MemLp.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i) ih

/-- The tail formulation used by the SLT expectation theorems. -/
theorem asymptotic (h : UniformIntegrable Y 1 P) : AsympUnifIntegrable P Y := by
  intro ε hε
  obtain ⟨C, hc⟩ := h.spec one_ne_zero ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hε)
  refine ⟨C, Eventually.of_forall fun n => ?_⟩
  refine le_trans ?_ (hc n)
  apply le_trans _ lintegral_eNorm_le_eLpNorm_one
  refine lintegral_mono fun ω => ?_
  by_cases he : (C:ℝ) < |Y n ω|
  · have hm : C ≤ ‖Y n ω‖₊ := by exact_mod_cast (show (C:ℝ) ≤ ‖Y n ω‖ by simpa using he.le)
    rw [indicator_of_mem (show ω ∈ {ω | (C:ℝ) < |Y n ω|} from he),
      indicator_of_mem (show ω ∈ {ω | C ≤ ‖Y n ω‖₊} from hm)]
  rw [indicator_of_notMem (show ω ∉ {ω | (C:ℝ) < |Y n ω|} from he)]
  exact zero_le

end First

end Uniform
end Rati.SLT.Phase
