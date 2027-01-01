/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Descent
import RatiSLT
import SLT.VolumeScaling.LFoldProduct

/-!
# A coin with a singular family of optimal parameters

The data always show heads. The model assigns heads probability
`exp (-(∏ i, w i)²)`, so any zero coordinate gives a perfect fit. This
example uses the volume definition alone. The model can assign zero
probability to tails and need not satisfy SLT's strict positivity assumptions.

Here the truth is that there is nothing to find, and the number of factors shows as the
multiplicity. The second part treats the same product when there is something to find, namely a
truth that `k` features decide together. `Rati.Market.Descent` shows that gradient descent then
waits for a time that grows exponentially with `k`. But the weights that predict perfectly form a
smooth surface, and so the learning coefficient is `1 / 2` with multiplicity `1`, for *every* `k`
(`chain_exponents`). By Watanabe's formula a posterior pays `1 / 2 * log n` for this truth, whether
two features have to come together or twenty.
-/

namespace Rati.SLT.ProductCoin

open Rati.Learning SingularLearningTheory MeasureTheory

variable {d : ℕ}

noncomputable def coin (w : Fin (d + 1) → ℝ) : ProbDist Bool ℝ :=
  ProbDist.mix (Real.exp (-((∏ i, w i) ^ 2))) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    (ProbDist.dirac false) (ProbDist.dirac true)

theorem covers (w : Fin (d + 1) → ℝ) : AbsCont (ProbDist.dirac true) (coin w) := by
  intro b hb
  cases b
  · simp at hb
  · simp [coin, Real.exp_ne_zero]

theorem loss (w : Fin (d + 1) → ℝ) :
    excessLoss (ProbDist.dirac (R := ℝ) true).toPMF.toMeasure
      (fun v => (coin v).prob) 0 w = (∏ i, w i) ^ 2 := by
  rw [excessLoss_eq_klDiv_sub _ coin (covers 0) (covers w)]
  simp [klDiv, coin, Real.log_inv]

/-- A fixed positive batch size preserves both the coefficient 1/2 and the
multiplicity (the number of factors). For two parameters the loss is x²y². -/
theorem batch_exponents {T : ℕ} (hT : 0 < T) :
    HasLLCExponentsOn volume (Set.univ.pi fun _ : Fin (d + 1) => Set.Icc (-1 : ℝ) 1)
      (excessLoss ((ProbDist.dirac (R := ℝ) true).iid T).toPMF.toMeasure
        (fun v => ((coin v).iid T).prob) 0) (1 / 2) (d + 1) := by
  rw [hasLLCExponentsOn_iid_iff _ coin (covers 0) (fun v _ => covers v) hT,
    funext (loss (d := d))]
  exact (hasLLCOn_prod_sq d).hasLLCExponentsOn (by positivity)

/-! ### Something to find -/

open Filter Topology Asymptotics Set Rati.Market

private theorem cube_measurable (a b : ℝ) :
    MeasurableSet (univ.pi fun _ : Fin d => Icc a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- The weights with a given error, in terms of the first weight and the others. -/
private def pairs (d : ℕ) (ε : ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  {p | p.1 ∈ Icc 0 2 ∧ p.2 ∈ weightBox (Fin d) ∧ (1 - p.1 * ∏ i, p.2 i) ^ 2 / 2 ≤ ε}

private theorem pairs_measurable (ε : ℝ) : MeasurableSet (pairs d ε) := by
  have h : pairs d ε = Prod.fst ⁻¹' Icc (0 : ℝ) 2 ∩ (Prod.snd ⁻¹' weightBox (Fin d) ∩
      {p : ℝ × (Fin d → ℝ) | (1 - p.1 * ∏ i, p.2 i) ^ 2 / 2 ≤ ε}) := rfl
  rw [h]
  exact (measurable_fst measurableSet_Icc).inter ((measurable_snd (cube_measurable 0 2)).inter
    (measurableSet_le (by fun_prop) measurable_const))

private theorem volume_pairs (ε : ℝ) :
    volume (weightBox (Fin (d + 1)) ∩ {w | chainLoss w ≤ ε}) =
      ∫⁻ v : Fin d → ℝ, volume ((fun u => (u, v)) ⁻¹' pairs d ε) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0)
      volume ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0
  rw [← Measure.prod_apply_symm (pairs_measurable ε), ← hmp.measure_preimage_equiv]
  congr 1
  ext w
  simp only [mem_inter_iff, weightBox, mem_univ_pi, mem_preimage, pairs, chainLoss,
    MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero, mem_ofPred_eq,
    Fin.forall_fin_succ, Fin.prod_univ_succ, Fin.consEquiv_symm_apply, Fin.tail, and_assoc]

private theorem slice_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : √(2 * ε) ≤ 1 / 2) (v : Fin d → ℝ) :
    volume ((fun u => (u, v)) ⁻¹' pairs d ε) ≤
      (weightBox (Fin d)).indicator (fun _ => ENNReal.ofReal (8 * √(2 * ε))) v := by
  by_cases hv : v ∈ weightBox (Fin d)
  swap
  · rw [indicator_of_notMem hv, nonpos_iff_eq_zero]
    convert measure_empty (μ := (volume : Measure ℝ))
    exact eq_empty_of_forall_notMem fun u hu => hv hu.2.1
  rw [indicator_of_mem hv]
  set r := ∏ i, v i
  set s := √(2 * ε)
  have hs : s ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h2 : ∀ u, (u, v) ∈ pairs d ε → 1 - s ≤ u * r ∧ u * r ≤ 1 + s := fun u hu => by
    have h3 : (1 - u * r) ^ 2 ≤ s ^ 2 := by rw [hs]; linarith [hu.2.2]
    have h4 := abs_le.mp (abs_le_of_sq_le_sq h3 hs0)
    constructor <;> linarith [h4.1, h4.2]
  by_cases hr : 1 / 4 ≤ r
  · have hr0 : 0 < r := by linarith
    refine (measure_mono (t := Icc ((1 - s) / r) ((1 + s) / r)) fun u hu => ?_).trans ?_
    · obtain ⟨h3, h4⟩ := h2 u hu
      exact ⟨(div_le_iff₀ hr0).mpr h3, (le_div_iff₀ hr0).mpr h4⟩
    · rw [Real.volume_Icc, ← sub_div]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr0).mpr ?_)
      nlinarith
  · refine le_trans (le_of_eq ?_) zero_le
    convert measure_empty (μ := (volume : Measure ℝ))
    refine eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨h3, -⟩ := h2 u hu
    have h4 : 0 ≤ u := hu.1.1
    have h5 : u ≤ 2 := hu.1.2
    have h6 : u ≠ 0 := fun h => by rw [h, zero_mul] at h3; linarith
    nlinarith [mul_pos (lt_of_le_of_ne h4 h6.symm) (sub_pos.mpr (not_le.mp hr))]

private noncomputable def near (d : ℕ) : Set (Fin d → ℝ) :=
  univ.pi fun _ => Icc (1 - 1 / (4 * (d + 1 : ℝ))) 1

private theorem slice_ge {ε : ℝ} (h0 : 0 ≤ ε) (h1 : √(2 * ε) ≤ 1 / 2) (v : Fin d → ℝ) :
    (near d).indicator (fun _ => ENNReal.ofReal (2 * √(2 * ε))) v ≤
      volume ((fun u => (u, v)) ⁻¹' pairs d ε) := by
  by_cases hv : v ∈ near d
  swap
  · rw [indicator_of_notMem hv]
    exact zero_le
  rw [indicator_of_mem hv]
  set s := √(2 * ε)
  have hs : s ^ 2 = 2 * ε := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hq : 1 / (4 * (d + 1 : ℝ)) ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hq0 : 0 < 1 / (4 * (d + 1 : ℝ)) := by positivity
  have h6 : ∀ i, 1 - 1 / (4 * (d + 1 : ℝ)) ≤ v i ∧ v i ≤ 1 := fun i => hv i (mem_univ i)
  have hr1 : ∏ i, v i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by linarith [(h6 i).1]) fun i _ => (h6 i).2
  have hr : 3 / 4 ≤ ∏ i, v i := by
    have h8 := one_add_mul_le_pow (a := -(1 / (4 * (d + 1 : ℝ)))) (by linarith) d
    have h9 : ∏ _i : Fin d, (1 - 1 / (4 * (d + 1 : ℝ))) ≤ ∏ i, v i :=
      Finset.prod_le_prod₀ (fun i _ => by linarith) fun i _ => (h6 i).1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h9
    have h10 : (d : ℝ) * (1 / (4 * (d + 1 : ℝ))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    rw [← sub_eq_add_neg] at h8
    linarith
  set r := ∏ i, v i with hrdef
  have hr0 : 0 < r := by linarith
  refine le_trans ?_ (measure_mono (s := Icc ((1 - s) / r) ((1 + s) / r)) fun u hu => ?_)
  · rw [Real.volume_Icc, ← sub_div]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hr0).mpr ?_)
    nlinarith
  · have h3 := (div_le_iff₀ hr0).mp hu.1
    have h4 := (le_div_iff₀ hr0).mp hu.2
    refine ⟨⟨?_, ?_⟩, fun i _ => ⟨by linarith [(h6 i).1], by linarith [(h6 i).2]⟩, ?_⟩
    · exact (div_nonneg (by linarith) hr0.le).trans hu.1
    · refine hu.2.trans ((div_le_iff₀ hr0).mpr (by linarith))
    · change (1 - u * r) ^ 2 / 2 ≤ ε
      nlinarith

/-- **The Coefficient Is the Same for Every Step**: for a truth that `d + 1` features decide
together, the learning coefficient is `1 / 2` with multiplicity `1`. -/
theorem chain_exponents (d : ℕ) :
    HasLLCExponentsOn volume (weightBox (Fin (d + 1))) chainLoss (1 / 2) 1 := by
  have hnear : MeasurableSet (near d) := cube_measurable _ _
  have hbox : MeasurableSet (weightBox (Fin d)) := cube_measurable 0 2
  have hq0 : 0 < 1 / (4 * (d + 1 : ℝ)) := by positivity
  have hfin : ∀ a b : ℝ, volume (univ.pi fun _ : Fin d => Icc a b) < ⊤ := fun a b =>
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top
  have hpos : 0 < volume.real (near d) := by
    rw [near, volume_cube _ _ (by linarith)]
    exact pow_pos (by linarith) _
  have hpos' : 0 < volume.real (weightBox (Fin d)) := by
    rw [weightBox, volume_cube _ _ (by norm_num)]
    exact pow_pos (by norm_num) _
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ √(2 * ε) ≤ 1 / 2 := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 8 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, h1] with ε h0 h1
    exact ⟨h0, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩⟩
  have hscale : ∀ ε : ℝ, 0 < ε → llcScale (1 / 2) 1 ε = √ε := fun ε _ => by
    rw [llcScale, sub_self, Real.rpow_zero, mul_one, Real.sqrt_eq_rpow]
  have hsplit : ∀ ε : ℝ, √(2 * ε) = √2 * √ε := fun ε => Real.sqrt_mul (by norm_num) ε
  have hvol : ∀ ε, sublevelVol volume (weightBox (Fin (d + 1))) chainLoss ε =
      (∫⁻ v : Fin d → ℝ, volume ((fun u => (u, v)) ⁻¹' pairs d ε)).toReal := fun ε => by
    rw [sublevelVol, volume_pairs]
  have hup : ∀ ε, 0 < ε → √(2 * ε) ≤ 1 / 2 →
      (∫⁻ v : Fin d → ℝ, volume ((fun u => (u, v)) ⁻¹' pairs d ε)) ≤
        ENNReal.ofReal (8 * √(2 * ε)) * volume (weightBox (Fin d)) := fun ε h0 h1 => by
    rw [← lintegral_indicator_const hbox]
    exact lintegral_mono (slice_le h0.le h1)
  constructor
  · refine IsBigO.of_bound (8 * √2 * volume.real (weightBox (Fin d))) ?_
    filter_upwards [hsmall] with ε ⟨h0, h1⟩
    rw [hscale ε h0, hvol, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin 0 2).ne)
      (hup ε h0 h1)).trans (le_of_eq ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hsplit]
    change _ * volume.real (weightBox (Fin d)) = _
    ring
  · refine IsBigO.of_bound (2 * √2 * volume.real (near d))⁻¹ ?_
    filter_upwards [hsmall] with ε ⟨h0, h1⟩
    rw [hscale ε h0, hvol, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), ← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono ((hup ε h0 h1).trans_lt (ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (hfin 0 2))).ne ((lintegral_indicator_const hnear _).symm.le.trans
        (lintegral_mono (slice_ge h0.le h1))))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hsplit]
    change _ = _ * volume.real (near d)
    ring

end Rati.SLT.ProductCoin
