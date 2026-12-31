/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.VectorComparison
import RatiSLT.Analytic.Overshoot

/-!
# Probability of a joint excursion at a prescribed date

Write H for a frozen iterated-logarithm height. We ask for one
coordinate near H standard deviations and some additional coordinates
in intervals of width of order 1/H. The others stay in prescribed
fixed intervals. Each thin coordinate, including the radial one,
costs a factor 1/H.

The upper estimate resolves successive bands of radial excess. It
allows the tangential intervals to grow linearly with the excess while
retaining exponential decay across bands.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {I X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {F : I → X → ℝ} {i : I} {n m : ℕ} {h a t K M : ℝ}

theorem scaled_measurable (hf : Measurable (F i)) (n : ℕ) (h : ℝ) :
    Measurable (fun z => scaled F h n z i) :=
  measurable_const.mul (measurable_total hf n)

namespace Spline

def floorDensity (a : ℝ) := (√(2 * π))⁻¹ * exp (-((2+|a|)^2/2))

theorem floorDensity_pos (a : ℝ) : 0 < floorDensity a := by unfold floorDensity; positivity

theorem inner_lower (ht : 1 ≤ t) (a : ℝ) : floorDensity a / t ≤ probeMean a t := by
  have ht' := one_pos.trans_le ht
  let s := Icc ((1-a)/t) ((2-a)/t)
  have hh (x : ℝ) (hx : x ∈ s) : 1 ≤ a + t*x ∧ a + t*x ≤ 2 := by
    constructor <;> linarith only [(div_le_iff₀ ht').mp hx.1,(le_div_iff₀ ht').mp hx.2]
  have hl (x : ℝ) (hx : x ∈ s) : floorDensity a ≤ gaussianPDFReal 0 1 x := by
    have hx' : |x| ≤ 2+|a| := by
      have he : |t*x| ≤ 2+|a| := abs_le.mpr (by
        constructor <;> linarith [(hh x hx).1,(hh x hx).2,le_abs_self a,neg_le_abs a])
      rw [abs_mul,abs_of_pos ht'] at he
      exact (le_mul_of_one_le_left (abs_nonneg _) ht).trans he
    rw [floorDensity, gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hx' 2
    rw [sq_abs] at hs
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have hp : floorDensity a / t ≤ (gaussianReal 0 1).real s := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
    refine le_trans ?_ (setIntegral_mono_on (integrableOn_const (s := s) (μ := volume)
      (hs := measure_Icc_lt_top.ne)) (integrable_gaussianPDFReal _ _).integrableOn
        measurableSet_Icc hl)
    have hf := div_le_div_of_nonneg_right (show 1-a ≤ 2-a by linarith) ht'.le
    rw [setIntegral_const, volume_real_Icc_of_le hf, smul_eq_mul]
    exact le_of_eq (by ring)
  have hi := integrable (gaussianReal 0 1) (g := fun x => a+t*x) (by fun_prop)
  refine hp.trans <| le_trans ?_ (setIntegral_le_integral (s := s) hi
    (ae_of_all _ fun _ => (bounds _).1))
  have hm (x : ℝ) (hx : x ∈ s) : 1 ≤ bump (a + t*x) :=
    (middle (hh x hx).1 (hh x hx).2).1
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    setIntegral_mono_on (integrable_const (μ := gaussianReal 0 1) 1).integrableOn
      hi.integrableOn measurableSet_Icc hm

/-- An exponential upper bound with arbitrary normal tilt u.
Taking u = 0 handles tangential coordinates. -/
theorem probe_upper (ht : 0 < t) (a : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    probeMean a t ≤ 32 * (√(2 * π))⁻¹ * exp (u^2/2 + u*a/t) / t := by
  let s := Icc (-a/t) ((4-a)/t)
  have hs : MeasurableSet s := measurableSet_Icc
  let C := (√(2 * π))⁻¹ * exp (u^2/2 + u*a/t)
  have hi := integrable (gaussianReal 0 1) (g := fun x => a+t*x) (by fun_prop)
  have h₁ : probeMean a t ≤ (gaussianReal 0 1).real s * 8 := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hs]
    refine integral_mono hi ((integrable_const _).indicator hs) fun x => ?_
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact (bounds _).2
    rw [indicator_of_notMem hx, outside]
    by_contra! he
    exact hx ⟨(div_le_iff₀ ht).mpr (by linarith), (le_div_iff₀ ht).mpr (by linarith)⟩
  have hp (x : ℝ) (hx : x ∈ s) : gaussianPDFReal 0 1 x ≤ C := by
    have hl := mul_le_mul_of_nonneg_left hx.1 hu
    rw [← mul_div_assoc,mul_neg,neg_div] at hl
    rw [gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [sq_nonneg (x-u),hl])) (by positivity)
  have h₂ : (gaussianReal 0 1).real s ≤ 4/t*C := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
    refine (setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
      (integrableOn_const (s := s) (μ := volume) (hs := measure_Icc_lt_top.ne))
        measurableSet_Icc hp).trans ?_
    have hf := div_le_div_of_nonneg_right (show -a ≤ 4-a by linarith) ht.le
    rw [setIntegral_const, volume_real_Icc_of_le hf, smul_eq_mul]
    exact le_of_eq (by ring)
  exact h₁.trans ((mul_le_mul_of_nonneg_right h₂ (by norm_num : (0:ℝ) ≤ 8)).trans_eq
    (by unfold C; ring))

theorem probeMean_nonneg (a d : ℝ) : 0 ≤ probeMean a d :=
  integral_nonneg fun _ => (bounds _).1

variable [Fintype I] (H : OrthonormalScores q F)
  {a d : I → ℝ} {A : Set (ℕ → X)}

include H

private theorem int_mask (hd : ∀ i, |d i| ≤ 1) (a : I → ℝ) (h : ℝ) (n : ℕ) :
    Integrable (fun z => mask Finset.univ a d (scaled F h n z)) (law q) :=
  (mask_test Finset.univ a d hd).integrable _ (Measurable.of_eval fun i =>
    scaled_measurable (H.score i).measurable _ _)

/-- A product probe supported in A gives a lower probability estimate. -/
theorem lower_event (hn : 0 < n) (hh : 0 ≤ h) (hd : ∀ i, |d i| ≤ 1)
    (hA : MeasurableSet A)
    (hs : ∀ z, (∀ i, a i + d i * scaled F h n z i ∈ Ioo (0 : ℝ) 4) → z ∈ A) :
    (∏ i, probeMean (a i) (d i * h)) - cost q F * h^3 / √n ≤
      (law q).real A * 8 ^ Fintype.card I := by
  have hu := (abs_le.mp (H.compare a d hd hn hh)).1
  conv_rhs => rw [← smul_eq_mul, ← integral_indicator_const _ hA]
  refine le_trans (by linarith only [hu] :
    _ ≤ ∫ z, mask Finset.univ a d (scaled F h n z) ∂law q) ?_
  refine integral_mono (int_mask H hd a h n) ((integrable_const _).indicator hA) fun z => ?_
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    simpa only [mask,Finset.prod_const,Finset.card_univ] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i =>
        bump (a i + d i * scaled F h n z i)) (g := fun _ => (8:ℝ))
        (fun _ _ => (bounds _).1) (fun _ _ => (bounds _).2))
  rw [indicator_of_notMem hz]
  have hb := mt (hs z) hz
  obtain ⟨i,hi⟩ := not_forall.mp hb
  refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i) (outside ?_))
  exact not_and_or.mp hi |>.imp not_lt.mp not_lt.mp

/-- A probe at least one throughout A gives the matching upper estimate. -/
theorem upper_event (hn : 0 < n) (hh : 0 ≤ h) (hd : ∀ i, |d i| ≤ 1)
    (hA : MeasurableSet A)
    (hs : ∀ z ∈ A, ∀ i, a i + d i * scaled F h n z i ∈ Icc (1 : ℝ) 2) :
    (law q).real A ≤ (∏ i, probeMean (a i) (d i * h)) + cost q F * h^3 / √n := by
  have hu := (abs_le.mp (H.compare a d hd hn hh)).2
  have hi := int_mask H hd a h n
  refine le_trans ?_ (by linarith only [hu] :
    (∫ z, mask Finset.univ a d (scaled F h n z) ∂law q) ≤ _)
  have he (z) (hz : z ∈ A) : 1 ≤ mask Finset.univ a d (scaled F h n z) :=
    Finset.one_le_prod₀ fun i _ => (middle (hs z hz i).1 (hs z hz i).2).1
  have ht := setIntegral_mono_on (integrable_const (μ := law q) 1).integrableOn hi.integrableOn
    hA he
  rw [setIntegral_const,smul_eq_mul,mul_one] at ht
  exact ht.trans (setIntegral_le_integral hi (ae_of_all _ fun z =>
    Finset.prod_nonneg fun i _ => (bounds _).1))

end Spline

namespace Joint

open Spline

variable {D : Finset I} {b : I → ℝ}

/-! ## Comparing the scales within a block -/

variable {N : ℕ}

theorem height_le :
    ∀ᶠ m in atTop, height m ^ 2 ≤ (m : ℝ) := by
  have hl := (Profile.log_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  rw [mul_zero] at hl
  filter_upwards [time_top.eventually_ge_atTop 0, Profile.log_top.eventually_gt_atTop 0,
    hl.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with m ht hm he hp
  change 2 * (log m / m) ≤ 1 at he
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  rw [height_sq ht]
  unfold time
  linarith only [he, log_le_sub_one_of_pos hm]

theorem spacing_step {c : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hh : 0 < h) (hs : h ^ 2 ≤ m) :
    ∃ L : ℕ, 0 < L ∧ c * m ≤ h ^ 2 * L ∧ h ^ 2 * L ≤ (c+1) * m := by
  let L := ⌈c * m / h ^ 2⌉₊
  have hp : 0 < c * m / h ^ 2 := by positivity
  have he := (div_le_iff₀ (by positivity : 0 < h ^ 2)).mp (Nat.le_ceil (c * m / h ^ 2))
  have hu := (lt_div_iff₀ (by positivity : 0 < h ^ 2)).mp
    (show (L:ℝ)-1 < c * m / h ^ 2 from sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hp.le))
  exact ⟨L,Nat.ceil_pos.mpr hp,by rw [mul_comm (h ^ 2)]; exact he,by linarith only [hs,hu]⟩

theorem time_change (hm : 4 ≤ m) (h₁ : m ≤ N) (h₂ : N ≤ 4 * m) :
    time N ≤ time m + 1 := by
  have he : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 < log m := log_pos (by linarith)
  have hu : (N : ℝ) ≤ (m : ℝ)^2 := (show (N:ℝ) ≤ 4 * m by exact_mod_cast h₂).trans
    (by nlinarith)
  have hb := log_le_log (Nat.cast_pos.mpr (by omega : 0 < N)) hu
  rw [log_pow, Nat.cast_ofNat] at hb
  have ht : 0 < log N := log_pos (by exact_mod_cast (by omega : 1 < N))
  have h := log_le_log ht hb
  rw [log_mul two_ne_zero hl.ne'] at h
  unfold time
  linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem height_change (hm : 4 ≤ m) (ht : 0 ≤ time m) (h₁ : m ≤ N) (h₂ : N ≤ 4 * m) :
    height m ≤ height N ∧ height N ^ 2 ≤ height m ^ 2 + 2 := by
  have hu := time_mono (by omega : 1 < m) h₁
  constructor
  · exact sqrt_le_sqrt (by linarith only [hu])
  rw [height_sq ht, height_sq (ht.trans hu)]
  linarith only [time_change hm h₁ h₂]

omit [MeasurableSpace X] in
theorem self_scaled (hn : 0 < n) (ht : 0 < time n) (F : I → X → ℝ) (z : ℕ → X) (i : I) :
    scaled F (height n) n z i = 2 * time n * reading (F i) n z := by
  have hh : 0 < height n := by unfold height; positivity
  rw [scaled, reading, radius_eq ht.le, ← height_sq ht.le]
  field_simp

theorem orthogonal_upper [Finite I] (H : OrthonormalScores q F) :
    ∀ᵐ z ∂law q, ∀ᶠ n in atTop, ∀ j, |reading (F j) n z| < 2 := by
  filter_upwards [ae_all_iff.mpr fun j => (H.score j).upper (a := 2)
    (by rw [H.unit j, sqrt_one]; norm_num)] with _ hz
  exact eventually_all.mpr hz

/-! ## Boxes for repeated visits -/

open Classical in
def intercept (i : I) (D : Finset I) (b : I → ℝ) (K h : ℝ) (j : I) :=
  if j = i then -(h^2 + K) else if j ∈ D then 0 else -b j

open Classical in
def compression (D : Finset I) (h : ℝ) (j : I) := if j ∈ D then 1 else h⁻¹

/-- One large coordinate, a collection of coordinates close to zero,
and any number of additional constraints at fixed normal scale. -/
def target (F : I → X → ℝ) (i : I) (D : Finset I) (b : I → ℝ) (K h : ℝ) (n : ℕ) :=
  {z | ∀ j, intercept i D b K h j + compression D h j * scaled F h n z j ∈ Ioo (0 : ℝ) 4}

theorem measurable_target [Countable I] (hF : ∀ j, Measurable (F j)) (i : I)
    (D : Finset I) (b : I → ℝ) (K h : ℝ) (n : ℕ) : MeasurableSet (target F i D b K h n) := by
  simp only [target, ofPred_forall]
  exact MeasurableSet.iInter fun j => (measurable_const.add
    (measurable_const.mul (scaled_measurable (hF j) n h))) measurableSet_Ioo

omit [MeasurableSpace X] in
theorem radial {z : ℕ → X} (hi : i ∈ D) (hz : z ∈ target F i D b K h n) :
    h^2 + K < scaled F h n z i ∧ scaled F h n z i < h^2 + K + 4 := by
  have ht := hz i
  simp only [intercept, compression, hi, ↓reduceIte, one_mul, mem_Ioo] at ht
  constructor <;> linarith

omit [MeasurableSpace X] in
theorem tight {z : ℕ → X} (hz : z ∈ target F i D b K h n) {j : I} (hj : j ∈ D) (he : j ≠ i) :
    |scaled F h n z j| ≤ 4 := by
  have ht := hz j
  simp only [intercept, compression, hj, he, ↓reduceIte, one_mul, zero_add, mem_Ioo] at ht
  rw [abs_of_pos ht.1]
  exact ht.2.le

omit [MeasurableSpace X] in
theorem loose {z : ℕ → X} (hh : 0 < h) (hi : i ∈ D) (hz : z ∈ target F i D b K h n)
    {j : I} (hj : j ∉ D) : |total (F j) n z / √n - b j| ≤ 4 := by
  have ht := hz j
  have he : j ≠ i := fun e => hj (e.symm ▸ hi)
  simp only [intercept, compression, hj, he, ↓reduceIte, scaled, ← mul_assoc, ← mul_div_assoc,
    inv_mul_cancel₀ hh.ne', one_div, inv_mul_eq_div, mem_Ioo] at ht
  rw [abs_le]
  constructor <;> linarith

open Classical in
def factor (i : I) (D : Finset I) (b : I → ℝ) (K : ℝ) (j : I) :=
  if j = i then Spline.mass K else floorDensity (if j ∈ D then 0 else -b j)

theorem factor_pos (i : I) (D : Finset I) (b : I → ℝ) (K : ℝ) (j : I) :
    0 < factor i D b K j := by
  unfold factor
  split
  · exact Spline.mass_pos _
  exact floorDensity_pos _

variable [Fintype I]

private theorem gaussian_lower (hi : i ∈ D) (b : I → ℝ) (hK : 0 ≤ K) (hh : 1 ≤ h) :
    (∏ j, factor i D b K j) * exp (-(h^2/2)) / h^D.card ≤
      ∏ j, probeMean (intercept i D b K h j) (compression D h j * h) := by
  have hp := one_pos.trans_le hh
  classical
  let g (j : I) := factor i D b K j * (if j = i then exp (-(h^2/2)) else 1) /
    (if j ∈ D then h else 1)
  have he : (∏ j, g j) = (∏ j, factor i D b K j) * exp (-(h^2/2)) / h^D.card := by
    simp only [g,Finset.prod_div_distrib,Finset.prod_mul_distrib]
    simp
  rw [← he]
  apply Finset.prod_le_prod₀
  · intro j _
    have := factor_pos i D b K j
    unfold g
    split_ifs <;> positivity
  intro j _
  by_cases hj : j = i
  · subst j
    simpa only [probeMean,g, factor, intercept, compression, hi, ↓reduceIte, one_mul] using
      (normal_lower hh hK)
  by_cases hd : j ∈ D
  · simpa [g, factor, intercept, compression, hj, hd] using inner_lower hh 0
  simpa [g, factor, intercept, compression, hj, hd, hp.ne'] using inner_lower le_rfl (-b j)

theorem height_error (r : ℕ) :
    Tendsto (fun m : ℕ => log m * height m ^ r / √m) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (logpow_div_sqrt (r+1))
  filter_upwards [Profile.log_top.eventually_ge_atTop 2] with m hm
  have hp : 0 < log m := by linarith
  have hh : 0 ≤ height m := sqrt_nonneg _
  have he : height m ≤ log m := by
    refine sqrt_le_iff.mpr ⟨hp.le,?_⟩
    have hv := log_le_sub_one_of_pos hp
    unfold time
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_succ']
  gcongr

theorem density_height (hl : 0 < log m) (hm : 0 ≤ time m) :
    exp (-(height m ^ 2/2)) = (log m)⁻¹ := by
  rw [height_sq hm,mul_div_cancel_left₀ _ two_ne_zero, exp_neg,time,exp_log hl]

omit [Fintype I] in
/-- Uniform over the date n at fixed lower endpoint m.
Only the selected coordinates contribute factors of the height. -/
theorem lower [Finite I] (H : OrthonormalScores q F) (hi : i ∈ D) (b : I → ℝ) (hK : 0 ≤ K) :
    ∃ C > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ n ≥ m,
      C / (log m * height m ^ D.card) ≤
        (law q).real (target F i D b K (height m) n) := by
  let _ := Fintype.ofFinite I
  let A := ∏ j, factor i D b K j
  have ha : 0 < A := Finset.prod_pos fun j _ => factor_pos ..
  let L := (8 : ℝ) ^ Fintype.card I
  have hl : 0 < L := by unfold L; positivity
  refine ⟨(A/2)/L,by positivity,?_⟩
  have herr := (height_error (D.card+3)).const_mul (cost q F)
  rw [mul_zero] at herr
  filter_upwards [height_top.eventually_ge_atTop 1,time_top.eventually_ge_atTop 0,
    herr.eventually_le_const (half_pos ha),Profile.log_top.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with m hh ht he hm hp n hn
  have hv := one_pos.trans_le hh
  have hd (j) : |compression D (height m) j| ≤ 1 := by
    unfold compression
    split
    · exact abs_one.le
    rw [abs_of_pos (inv_pos.mpr hv)]
    exact inv_le_one_of_one_le₀ hh
  have hu := lower_event H (a := intercept i D b K (height m))
    (hp.trans_le hn) hv.le hd
    (measurable_target (fun j => (H.score j).measurable) i D b K (height m) n)
    (fun _ h => h)
  have hg := gaussian_lower hi b hK hh
  rw [density_height hm ht] at hg
  let r := log m * height m ^ D.card
  have hr : 0 < r := by unfold r; positivity
  have hh' : A/r ≤ _ := (show A/r = A * (log m)⁻¹ / height m ^ D.card by
    unfold r; ring).le.trans hg
  have he' : cost q F * height m ^ 3 / √n ≤ (A/2)/r := by
    have hc := cost_nonneg q F
    apply le_trans (b := cost q F * height m ^ 3 / √m)
    · gcongr
    rw [le_div_iff₀ hr]
    unfold r
    rw [pow_add] at he
    convert he using 1
    ring
  rw [div_right_comm, div_le_iff₀ hl]
  change (A/2)/r ≤ _
  refine le_trans ?_ hu
  rw [div_right_comm A 2 r] at he' ⊢
  linarith only [he',hh']

/-! ## Radial bands and the probability upper bound -/

open Classical in
def center (i : I) (K h : ℝ) (j : ℕ) (k : I) :=
  if k = i then h^2 - K + j else 0

open Classical in
def span (i : I) (M : ℝ) (j : ℕ) (k : I) :=
  if k = i then M else M*(1+j)

def band (F : I → X → ℝ) (i : I) (K M h : ℝ) (j n : ℕ) :=
  {z | ∀ k, |scaled F h n z k - center i K h j k| ≤ span i M j k}

omit [Fintype I] in
theorem measurable_band [Countable I] (hF : ∀ i, Measurable (F i)) (i : I)
    (K M h : ℝ) (j n : ℕ) : MeasurableSet (band F i K M h j n) := by
  simp only [band, ofPred_forall]
  exact MeasurableSet.iInter fun k => measurableSet_le
    ((scaled_measurable (hF k) n h).sub measurable_const).abs measurable_const

def scaleCost (M : ℝ) := 64 * (√(2 * π))⁻¹ * M

theorem scaleCost_pos (hM : 0 < M) : 0 < scaleCost M := by unfold scaleCost; positivity

private theorem tilted_probe (hh : 0 < h) (hM : 0 < M) (b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    probeMean (3/2 - b/(2*M)) ((2*M)⁻¹ * h) ≤
      scaleCost M * exp (u^2/2 + u*(3*M-b)/h) / h := by
  refine (probe_upper (by positivity : 0 < (2*M)⁻¹ * h) (3/2 - b/(2*M)) hu).trans_eq ?_
  rw [show u*(3/2 - b/(2*M)) / ((2*M)⁻¹*h) = u*(3*M-b)/h by field_simp]
  unfold scaleCost
  field_simp
  ring

private theorem gaussian_upper (i : I) (K : ℝ) (j : ℕ) (hh : 0 < h) (hM : 0 < M) :
    (∏ k, probeMean (3/2 - center i K h j k / (2*span i M j k))
      ((2*span i M j k)⁻¹*h)) ≤
    (scaleCost M * (1+j) / h)^Fintype.card I * exp (-(h^2/2) + (K+3*M) - j) := by
  classical
  let g := fun k => scaleCost M * (1+j) / h *
    (if k = i then exp (-(h^2/2) + (K+3*M) - j) else 1)
  have he : (∏ k, g k) =
      (scaleCost M * (1+j) / h)^Fintype.card I * exp (-(h^2/2)+(K+3*M)-j) := by
    simp only [g, Finset.prod_mul_distrib]
    simp [div_pow]
  rw [← he]
  refine Finset.prod_le_prod₀ (fun _ _ => probeMean_nonneg ..) fun k _ => ?_
  by_cases hk : k = i
  · subst k
    simp only [span, center, g, ↓reduceIte]
    refine (tilted_probe hh hM _ hh.le).trans ?_
    have he : h^2/2 + h*(3*M - (h^2 - K + j))/h = -(h^2/2)+(K+3*M)-j := by
      field_simp
      ring
    rw [he, mul_div_right_comm]
    have := scaleCost_pos hM
    gcongr
    exact le_mul_of_one_le_right this.le (by simp)
  simp only [g, hk, ite_false, span, center, mul_one]
  refine (tilted_probe hh (by positivity : 0 < M*(1+j)) 0 le_rfl).trans_eq ?_
  simp [scaleCost, mul_assoc]

/-- An explicit one-date bound uniform in the radial band index j. -/
theorem upper (H : OrthonormalScores q F) (i : I) (K : ℝ) (j : ℕ) (hh : 0 < h)
    (hM : 1 ≤ M) (hn : 0 < n) :
    (law q).real (band F i K M h j n) ≤
      (scaleCost M * (1+j) / h)^Fintype.card I * exp (-(h^2/2) + (K+3*M) - j) +
      cost q F * h^3 / √n := by
  have hp := one_pos.trans_le hM
  have hw (k) : 1 ≤ span i M j k := by
    unfold span
    split
    · exact hM
    exact one_le_mul_of_one_le_of_one_le hM (by simp)
  have hd (k) : |(2*span i M j k)⁻¹| ≤ 1 := by
    have h₀ : 1 ≤ 2*span i M j k := by linarith [hw k]
    rw [abs_of_pos (by exact inv_pos.mpr (one_pos.trans_le h₀))]
    exact inv_le_one_of_one_le₀ h₀
  refine le_trans ?_ (add_le_add_left (gaussian_upper i K j hh hp) _)
  apply upper_event H hn hh.le hd (measurable_band (fun k => (H.score k).measurable) ..)
  intro z hz k
  have hx := abs_le.mp (hz k)
  have hp' := one_pos.trans_le (hw k)
  rw [inv_mul_eq_div, sub_add, ← sub_div]
  constructor
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith only [hx]
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith only [hx]

end Joint

end Rati.SLT.Phase.Stream.LIL
