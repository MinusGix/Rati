/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.TurnoverDensity

/-!
# From predictable pauses to strict positivity of a limiting density

For a real statistic H of a converging state, work locally on an open
region U of state space. Suppose an earlier value of H is transferred
with positive probability to a scaled copy in a closed subregion of U.
Use the open and closed halves of Portmanteau to transport *arbitrary
null sets* of the limiting law. The two dates can use an approximate
scale.

Local contractions generate all strict contractions. A countable
cover by such regions and an unbounded upper tail then imply that the
limiting law dominates Lebesgue measure on the positive half-line in
the sense of absolute continuity. This strengthens full support to
positivity almost everywhere.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace Dilation

variable {E Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MetricSpace E] [BorelSpace E] [SecondCountableTopology E] [LocallyCompactSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure E} [IsProbabilityMeasure Q]
  {Y : ℕ → Ω → E} {H : E → ℝ} {U : Set E} {d : ℝ} {A : Set ℝ}

section Portmanteau
omit [LocallyCompactSpace E] [SecondCountableTopology E]

theorem open_lower (ht : TendstoInDistribution Y atTop id (fun _ => P) Q)
    (hu : IsOpen U) {c : ℝ} (hc : 0 ≤ c) (hh : c < Q.real U) :
    ∀ᶠ n in atTop, c < P.real (Y n ⁻¹' U) := by
  have hw := (Grid.weak_id ht.forall_aemeasurable (⟨Q,inferInstance⟩ : ProbabilityMeasure E)).mp ht
  have hh' := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hu
  have hc' := (ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top Q U)).mpr hh
  filter_upwards [eventually_lt_of_lt_liminf (hc'.trans_le hh')] with n hn
  rw [measureReal_def,← ENNReal.ofReal_lt_iff_lt_toReal hc (measure_ne_top _ _),
    ← Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) hu.measurableSet]
  exact hn

theorem closed_upper (ht : TendstoInDistribution Y atTop id (fun _ => P) Q)
    (hu : IsClosed U) {c : ℝ} (hh : Q.real U < c) :
    ∀ᶠ n in atTop, P.real (Y n ⁻¹' U) < c := by
  have hw := (Grid.weak_id ht.forall_aemeasurable (⟨Q,inferInstance⟩ : ProbabilityMeasure E)).mp ht
  have hh' := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw hu
  have hc' := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top Q U)).mpr hh
  filter_upwards [eventually_lt_of_limsup_lt (hh'.trans_lt hc')] with n hn
  rw [measureReal_def,← ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _),
    ← Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) hu.measurableSet]
  exact hn

end Portmanteau

/-- A subevent of uniformly positive relative probability transports
the statistic from U into a fixed closed subset F of U. No density
for the joint state is assumed. -/
def Transfer (P : Measure Ω) (Y : ℕ → Ω → E) (H : E → ℝ) (U : Set E) (d : ℝ) : Prop :=
  ∃ (r t : ℕ → ℕ) (s : ℕ → ℝ) (c : ℝ) (F : Set E),
    Tendsto r atTop atTop ∧ Tendsto t atTop atTop ∧ Tendsto s atTop (𝓝 d) ∧
    0 < c ∧ IsClosed F ∧ F ⊆ U ∧
    ∀ᶠ n in atTop, ∀ V ⊆ U, IsOpen V → ∀ B : Set ℝ, IsClosed B →
      (∀ z ∈ V, s n * H z ∈ B) →
      c * P.real (Y (r n) ⁻¹' V) ≤ P.real (Y (t n) ⁻¹' (H ⁻¹' B ∩ F))

theorem Transfer.null (ht : TendstoInDistribution Y atTop id (fun _ => P) Q)
    (hu : IsOpen U) (hh : Continuous H) (hd : Transfer P Y H U d)
    (ha : MeasurableSet A) (hz : Q (H ⁻¹' A ∩ U) = 0) :
    Q ((fun z => d * H z) ⁻¹' A ∩ U) = 0 := by
  obtain ⟨r,t,s,c,F,hr,ht',hs,hc,hF,hFU,h⟩ := hd
  by_contra hn
  let f (z : E) := d * H z
  have hf : Continuous f := continuous_const.mul hh
  obtain ⟨K,hK,hcK,hp⟩ := ((hf.measurable ha).inter hu.measurableSet).exists_lt_isCompact_of_ne_top
    (measure_ne_top Q _) (pos_iff_ne_zero.mpr hn)
  have hp' : 0 < Q.real K := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  let ε := c * (Q.real K / 2)
  have hε : 0 < ε := mul_pos hc (half_pos hp')
  let μ := (Q.restrict U).map H
  have hz' : μ A = 0 := by
    rw [show μ = _ from rfl,Measure.map_apply hh.measurable ha,
      Measure.restrict_apply (hh.measurable ha),hz]
  obtain ⟨W,hW,hw,hW'⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) A (ENNReal.ofReal ε)
    (hz'.trans_lt (ENNReal.ofReal_pos.mpr hε))
  have hsub : f '' K ⊆ W := image_subset_iff.mpr fun z h => hW (hK h).1
  obtain ⟨B,hB,hKB,hBW⟩ := normal_exists_closure_subset (hcK.image hf).isClosed hw hsub
  have hc' : Continuous (fun z : ℝ × E => z.1 * H z.2) :=
    continuous_fst.mul (hh.comp continuous_snd)
  obtain ⟨T,V,hT,hV,hTS,hKV,hv⟩ := generalized_tube_lemma
    (s := {d}) isCompact_singleton hcK (hB.preimage hc') (by
      rintro ⟨d',z⟩ ⟨hd,hz⟩
      change d' = d at hd
      subst d'
      exact hKB (mem_image_of_mem f hz))
  have hr' := hr.eventually (open_lower ht (hV.inter hu) (half_pos hp').le
    ((half_lt_self hp').trans_le (measureReal_mono (fun z hz => ⟨hKV hz,(hK hz).2⟩))))
  have ht'' := ht'.eventually (closed_upper ht ((isClosed_closure.preimage hh).inter hF)
    (U := H ⁻¹' closure B ∩ F) (c := ε) (by
      have hW'' : Q.real (H ⁻¹' W ∩ U) < ε := by
        apply (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp
        simpa only [μ,Measure.map_apply hh.measurable hw.measurableSet,
          Measure.restrict_apply (hh.measurable hw.measurableSet)] using hW'
      exact lt_of_le_of_lt (measureReal_mono (inter_subset_inter (preimage_mono hBW) hFU)) hW''))
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (h.and (hr'.and (ht''.and
    (hs.eventually (hT.mem_nhds (hTS (mem_singleton d))))))).exists
  have h₅ := h₁ (V ∩ U) inter_subset_right (hV.inter hu) (closure B) isClosed_closure
    (fun z hz => subset_closure (@hv (s n,z) ⟨h₄,hz.1⟩))
  exact (mul_lt_mul_of_pos_left h₂ hc).not_ge (h₅.trans h₃.le)

/-- It suffices to transport null sets through arbitrarily small
contractions of the earlier value. -/
theorem contractions (ht : TendstoInDistribution Y atTop id (fun _ => P) Q)
    (hu : IsOpen U) (hh : Continuous H)
    (hs : ∀ᶠ t in 𝓝[<] (1 : ℝ), Transfer P Y H U t)
    (ha : MeasurableSet A) (hz : Q (H ⁻¹' A ∩ U) = 0) (hd : d ∈ Ioo 0 1) :
    Q ((fun z => d * H z) ⁻¹' A ∩ U) = 0 := by
  have he : Tendsto (fun n : ℕ => d ^ ((n : ℝ)⁻¹)) atTop (𝓝[<] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh := (tendsto_const_nhds (x := d)).rpow
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (.inl hd.1.ne')
      simpa using hh
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_lt_one hd.1.le hd.2 (by positivity)
  obtain ⟨n,hn,hu'⟩ := ((eventually_gt_atTop 0).and (he.eventually hs)).exists
  let t := d ^ ((n : ℝ)⁻¹)
  have hp (k : ℕ) : Q ((fun z => t^k * H z) ⁻¹' A ∩ U) = 0 := by
    induction k with
    | zero => simpa
    | succ k ih =>
      have hu'' := Transfer.null ht hu hh hu' ((show Measurable (fun x : ℝ => t^k * x)
        from measurable_const.mul measurable_id) ha) ih
      simpa only [pow_succ,mul_assoc,preimage_preimage,Function.comp_def,t] using hu''
  simpa only [t,Real.rpow_inv_natCast_pow hd.1.le hn.ne'] using hp n

section
omit [LocallyCompactSpace E] [SecondCountableTopology E] [MetricSpace E] [BorelSpace E]

theorem volume_null (hh : Measurable H)
    (hu : ∀ r : ℝ, 0 ≤ r → 0 < Q {z | r < H z}) (ha : MeasurableSet A)
    (hz : ∀ t ∈ Ioo (0:ℝ) 1, Q ((fun z => t * H z) ⁻¹' A) = 0) :
    volume (A ∩ Ioi 0) = 0 := by
  have he : ∀ᵐ z ∂Q, ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 → t * H z ∉ A := by
    apply (Measure.ae_ae_comm (p := fun z t => t ∈ Ioo (0:ℝ) 1 → t * H z ∉ A) ?_).mpr
    · refine .of_forall fun t => ?_
      by_cases ht : t ∈ Ioo (0:ℝ) 1
      · rw [ae_iff]
        simpa only [ht,true_implies,not_not,preimage] using hz t ht
      exact .of_forall fun _ ht' => False.elim (ht ht')
    · convert ((measurable_snd (show MeasurableSet (Ioo (0:ℝ) 1) from measurableSet_Ioo)).inter
        ((measurable_snd.mul (hh.comp measurable_fst)) ha)).compl using 1
      ext z
      simp only [mem_ofPred_eq,mem_compl_iff,mem_inter_iff,mem_preimage]
      tauto
  have hc (n : ℕ) : volume (A ∩ Ioo 0 (n:ℝ)) = 0 := by
    obtain ⟨z,hz',hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (hu n (Nat.cast_nonneg _)).ne' (ae_restrict_of_ae he)
    have hp := lt_of_le_of_lt (Nat.cast_nonneg _) (show (n:ℝ) < H z from hz')
    have hn : volume ((fun x => x * H z) ⁻¹' (A ∩ Ioo 0 (n:ℝ))) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hz)
      intro x hx he
      obtain ⟨hA,h₁,h₂⟩ := hx
      have ht : x ∈ Ioo (0:ℝ) 1 := by
        constructor
        · exact (mul_pos_iff_of_pos_right hp).mp h₁
        · exact (mul_lt_mul_iff_left₀ hp).mp (by rw [one_mul]; exact h₂.trans hz')
      exact he ht hA
    rw [Real.volume_preimage_mul_right hp.ne',mul_eq_zero] at hn
    exact hn.resolve_left (by positivity)
  refine measure_mono_null (t := ⋃ n : ℕ, A ∩ Ioo 0 (n:ℝ)) ?_ (measure_iUnion_null hc)
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact mem_iUnion.mpr ⟨n,hx.1,hx.2,hn⟩
end

/-- A countable cover of the limiting law by regions with the
transfer property suffices. Both dates are allowed to depend on
the region and on the contraction factor. -/
theorem positive {J : Type*} [Countable J] {V : J → Set E}
    (ht : TendstoInDistribution Y atTop id (fun _ => P) Q)
    (hh : Continuous H) (hu : ∀ r : ℝ, 0 ≤ r → 0 < Q {z | r < H z})
    (ho : ∀ j, IsOpen (V j)) (hc : ∀ᵐ z ∂Q, ∃ j, z ∈ V j)
    (hs : ∀ j, 0 < Q (V j) → ∀ᶠ t in 𝓝[<] (1 : ℝ), Transfer P Y H (V j) t) :
    volume.restrict (Ioi (0:ℝ)) ≪ Q.map H := by
  refine Measure.AbsolutelyContinuous.mk fun A ha hz => ?_
  rw [Measure.restrict_apply ha]
  rw [Measure.map_apply hh.measurable ha] at hz
  refine volume_null hh.measurable hu ha fun t ht' => ?_
  have hz' (j : J) : Q ((fun z => t * H z) ⁻¹' A ∩ V j) = 0 := by
    rcases eq_zero_or_pos (Q (V j)) with h|h
    · exact measure_mono_null inter_subset_right h
    exact contractions ht (ho j) hh (hs j h) ha (measure_mono_null inter_subset_left hz) ht'
  have he : ∀ᵐ z ∂Q, ∀ j, z ∉ (fun z => t * H z) ⁻¹' A ∩ V j :=
    ae_all_iff.mpr fun j => by
      rw [ae_iff]
      simp only [not_not]
      exact hz' j
  refine measure_mono_null (t := {z | ¬ ((∃ j, z ∈ V j) ∧ ∀ j,
    z ∉ (fun z => t * H z) ⁻¹' A ∩ V j)}) ?_ (ae_iff.mp (hc.and he))
  rintro z hz ⟨⟨j,hj⟩,hw⟩
  exact hw j ⟨hz,hj⟩

/-- Proportional early and late stretches for square-root scaling.
A sufficiently short late stretch has little room to change the
leader, and two stretches with margin h combine to give a strictly
larger margin. -/
theorem dates {h : ℝ} (hh : 0 < h) (K : ℝ) :
    ∀ᶠ d in 𝓝[<] (1:ℝ), ∃ (r t : ℕ → ℕ) (e : ℝ),
      Tendsto r atTop atTop ∧ Tendsto t atTop atTop ∧ h < e ∧
      Tendsto (fun n => √(r n) / √n) atTop (𝓝 d) ∧
      ∀ᶠ n in atTop, r n + t n = n ∧ K * √(t n) < h * √(r n) ∧
        e * √n < h * (√(r n) + √(t n)) := by
  let g (d : ℝ) := √(1-d^2)
  have hg : Continuous g := by unfold g; fun_prop
  have he : ∀ᶠ d in 𝓝 (1:ℝ), K * g d < h * d :=
    ((continuous_const.mul hg).continuousAt.eventually_lt
      (continuous_const.mul continuous_id).continuousAt (by simpa [g] using hh))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds he,
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
    self_mem_nhdsWithin] with d hd hd' hx
  change 0 < d at hd'
  change d < 1 at hx
  have h₀ : 0 < 1-d^2 := by nlinarith
  have hp : 0 < g d := sqrt_pos_of_pos h₀
  have ha : 1 < d + g d := by
    have hb : g d ^ 2 = 1-d^2 := sq_sqrt h₀.le
    nlinarith [mul_pos hp hd']
  obtain ⟨e,he',he''⟩ := exists_between (lt_mul_of_one_lt_right hh ha)
  let r (n : ℕ) := ⌊d^2 * n⌋₊
  let t (n : ℕ) := n - r n
  have hr : Tendsto r atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have hle (n) : r n ≤ n := Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg _) (by nlinarith : d^2 ≤ 1))
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => ⌊(1-d^2) * n⌋₊) (fun n => ?_)
      (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h₀))
    refine Nat.floor_le_of_le ?_
    unfold t
    rw [Nat.cast_sub (hle n)]
    have hr' : (r n : ℝ) ≤ d^2 * n := Nat.floor_le (by positivity)
    linarith
  have h₁ : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 (d^2)) :=
    (tendsto_nat_floor_mul_div_atTop (sq_nonneg d)).comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n => (t n : ℝ) / n) atTop (𝓝 (1-d^2)) := by
    refine (h₁.const_sub 1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [t]
    rw [Nat.cast_sub (hle n),sub_div,div_self (by positivity)]
  have hx' : Tendsto (fun n => √(r n) / √n) atTop (𝓝 d) := by
    have hu := h₁.sqrt
    rw [sqrt_sq hd'.le] at hu
    exact hu.congr fun n => Real.sqrt_div (Nat.cast_nonneg _) _
  have hy : Tendsto (fun n => √(t n) / √n) atTop (𝓝 (g d)) :=
    h₂.sqrt.congr fun n => Real.sqrt_div (Nat.cast_nonneg _) _
  refine ⟨r,t,e,hr,ht,he',hx',?_⟩
  filter_upwards [(hy.const_mul K).eventually_lt (hx'.const_mul h) hd,
    ((hx'.add hy).const_mul h).eventually (lt_mem_nhds he''),
    eventually_gt_atTop 0] with n hn hn' hp'
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right (by positivity)] at hn
  change e < h * (√(r n) / √n + √(t n) / √n) at hn'
  rw [← add_div,← mul_div_assoc,lt_div_iff₀ (by positivity)] at hn'
  exact ⟨Nat.add_sub_of_le (hle n),hn,hn'⟩

omit [LocallyCompactSpace E] [SecondCountableTopology E] in
/-- It suffices to exhibit an independent block of data with a
uniformly positive probability of producing the desired update. -/
theorem Transfer.independent {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r t : ℕ → ℕ} {s : ℕ → ℝ} {c : ℝ} {F : Set E}
    {Z : ℕ → Ω → X} {W : ℕ → Set X}
    (hr : Tendsto r atTop atTop) (ht : Tendsto t atTop atTop)
    (hs : Tendsto s atTop (𝓝 d)) (hc : 0 < c) (hf : IsClosed F) (hu : F ⊆ U)
    (hm : ∀ n, MeasurePreserving (Z n) P μ)
    (hi : ∀ n, IndepFun (Y (r n)) (Z n) P) (hw : ∀ n, MeasurableSet (W n))
    (hp : ∀ᶠ n in atTop, c ≤ μ.real (W n))
    (he : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Y (r n) ω ∈ U → Z n ω ∈ W n →
      Y (t n) ω ∈ F ∧ H (Y (t n) ω) = s n * H (Y (r n) ω)) :
    Transfer P Y H U d := by
  refine ⟨r,t,s,c,F,hr,ht,hs,hc,hf,hu,?_⟩
  filter_upwards [hp,he] with n hn hn' V hV hV' B _ hB
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left hn measureReal_nonneg) ?_
  rw [← (hm n).measureReal_preimage (hw n).nullMeasurableSet,measureReal_def,measureReal_def,
    ← ENNReal.toReal_mul,← (hi n).measure_inter_preimage_eq_mul _ _ hV'.measurableSet (hw n)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hn'] with ω hω h
  obtain ⟨ha,hb⟩ := hω (hV h.1) h.2
  exact ⟨by rw [mem_preimage,hb]; exact hB _ h.1,ha⟩

end Dilation

end Rati.SLT.Phase.Basin.Ensemble
