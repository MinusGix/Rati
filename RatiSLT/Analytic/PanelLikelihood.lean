/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Measure
import RatiSLT.Analytic.Critical
import RatiSLT.Analytic.Readout
import RatiSLT.Analytic.WBICLimit

/-!
# The local likelihood of a hidden panel

The same random row generates all symbols. On the square-root scale
the likelihood ratio against a fixed law has a Gaussian mixture limit.
This includes arbitrary dependent coordinates, random magnitudes and
both signs, without a moment or exponential-integrability hypothesis
on the limiting row. The key is a bound by the likelihood maximized
over *all* rows for the given histogram.

The normalization of the null fluctuations is twice the centered
empirical count divided by the square root of the panel size, to
match the Wat09 bridge. A row displacement has no factor of two.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Local

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning SingularLearningTheory

variable {Ω Ω' Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  [Fintype Y] {p q : ProbDist Y ℝ} {m : ℕ}

def Same (p q : ProbDist Y ℝ) := ∀ y, p y = 0 ↔ q y = 0

def drift (p q : ProbDist Y ℝ) (m : ℕ) (y : Y) := √m * (q y - p y)

def histogram (p : ProbDist Y ℝ) (w : Fin m → Y) (y : Y) :=
  (√m)⁻¹ * (∑ i, (2 * Histogram.cell y (w i) - 2 * p y))

def cell (p t z u : ℝ) :=
  (p + t * (z/2)) * ((log (1 + t * (u / p)) - t * (u / p)) / t^2) +
    z / 2 * (u / p)

def limitCell (p z u : ℝ) := (z * u - u^2) / (2*p)

def envelope (p : ProbDist Y ℝ) (z : Y → ℝ) := ∑ y, (z y)^2 / (4 * p y)

def likelihood (p : ProbDist Y ℝ) (m : ℕ) (z u : Y → ℝ) :=
  exp (min (envelope p z) (∑ y, cell (p y) (√m)⁻¹ (z y) (u y)))

def gaussian (p : ProbDist Y ℝ) (z u : Y → ℝ) :=
  exp (∑ y, limitCell (p y) (z y) (u y))

theorem envelope_continuous (p : ProbDist Y ℝ) : Continuous (envelope p) := by
  unfold envelope
  fun_prop

theorem gaussian_continuous (p : ProbDist Y ℝ) : Continuous (uncurry (gaussian p)) := by
  unfold Function.uncurry gaussian limitCell
  fun_prop

theorem likelihood_measurable (p : ProbDist Y ℝ) (m : ℕ) :
    Measurable (uncurry (likelihood p m)) := by
  unfold Function.uncurry likelihood cell envelope
  fun_prop

theorem limitCell_le {p : ℝ} (hp : 0 ≤ p) (z u : ℝ) :
    limitCell p z u ≤ z^2 / (4*p) := by
  rcases hp.eq_or_lt with h|h
  · simp [limitCell, ← h]
  rw [limitCell]
  field_simp
  nlinarith [sq_nonneg (z - 2*u)]

theorem gaussian_bound (p : ProbDist Y ℝ) (z u : Y → ℝ) :
    gaussian p z u ≤ exp (envelope p z) :=
  exp_le_exp.mpr (Finset.sum_le_sum fun y _ =>
    limitCell_le (p.nonneg y) _ _)

theorem likelihood_bound (p : ProbDist Y ℝ) (m : ℕ) (z u : Y → ℝ) :
    likelihood p m z u ≤ exp (envelope p z) := exp_le_exp.mpr (min_le_left _ _)

section Limit

variable {α : Type*} {l : Filter α} {t v z u : α → ℝ} {p a d : ℝ}

private theorem remainder (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ x in l, 0 < t x)
    (hv : Tendsto v l (𝓝 a)) :
    Tendsto (fun x => (log (1 + t x * v x) - t x * v x) / t x^2)
      l (𝓝 (-(a^2)/2)) := by
  have hh := (ht.mul hv).const_add 1
  rw [zero_mul, add_zero] at hh
  have he := (Basin.PartitionExpansion.log_error.comp hh).sub_const (1/2)
  have h := he.mul (hv.pow 2)
  rw [show (0 - 1/2 : ℝ) * a^2 = -(a^2)/2 by ring] at h
  refine h.congr' ?_
  filter_upwards [hp] with x hx
  simp only [comp_apply, add_sub_cancel_left]
  by_cases h₀ : v x = 0
  · simp [h₀]
  field_simp
  ring

theorem cell_limit (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ x in l, 0 < t x)
    (hz : Tendsto z l (𝓝 d)) (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun x => cell p (t x) (z x) (u x)) l (𝓝 (limitCell p d a)) := by
  have hr := remainder ht hp (hu.div_const p)
  have h := (((ht.mul (hz.div_const 2)).const_add p).mul hr).add
    ((hz.div_const 2).mul (hu.div_const p))
  convert h using 2
  · rfl
  unfold limitCell
  by_cases h₀ : p = 0
  · simp [h₀]
  field_simp
  ring

end Limit

theorem likelihood_limit {α : Type*} {l : Filter α} {M : α → ℕ}
    {z u : α → Y → ℝ} {a d : Y → ℝ} (p : ProbDist Y ℝ) (hM : Tendsto M l atTop)
    (hz : Tendsto z l (𝓝 d)) (hu : Tendsto u l (𝓝 a)) :
    Tendsto (fun x => likelihood p (M x) (z x) (u x)) l (𝓝 (gaussian p d a)) := by
  have ht := (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_iff.mpr hM)).inv_tendsto_atTop
  have hp : ∀ᶠ x in l, 0 < (√(M x))⁻¹ := (hM.eventually_gt_atTop 0).mono fun x hx =>
    by positivity
  have hs := tendsto_finsetSum Finset.univ fun y _ => cell_limit (p := p y) ht hp
    (tendsto_pi_nhds.mp hz y) (tendsto_pi_nhds.mp hu y)
  have he := (((envelope_continuous p).tendsto d |>.comp hz).min hs).rexp
  have hb : (∑ y, limitCell (p y) (d y) (a y)) ≤ envelope p d :=
    Finset.sum_le_sum (fun y _ => limitCell_le (p.nonneg y) (d y) (a y))
  rw [min_eq_right hb] at he
  exact he

/-! ## Why the envelope works for every possible alternative -/

def count (w : Fin m → Y) (y : Y) := ∑ i, Histogram.cell y (w i)

omit [Fintype Y] in
theorem count_nonneg (w : Fin m → Y) (y : Y) : 0 ≤ count w y :=
  Finset.sum_nonneg fun _ _ => by unfold Histogram.cell; split <;> norm_num

theorem histogram_eq (p : ProbDist Y ℝ) (w : Fin m → Y) (y : Y) :
    histogram p w y = (√m)⁻¹ * (2 * count w y - 2 * (m * p y)) := by
  rw [histogram, count, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm (m:ℝ)]

private theorem maximized {x v w : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (hw : 0 < w) :
    x * log (w/v) - (w-v) ≤ (x-v)^2 / v := by
  rcases hx.eq_or_lt with h|h
  · rw [← h, zero_mul, zero_sub, zero_sub, neg_sq, sq, mul_div_cancel_right₀ _ hv.ne']
    linarith
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hw h)) h.le
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h hv)) h.le
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at h₁
  rw [show w / v = w / x * (x / v) by field_simp,
    log_mul (by positivity) (by positivity)]
  calc
    _ ≤ w - x + x * (x / v - 1) - (w - v) := by linarith
    _ = _ := by field_simp; ring

private theorem identity {p q n : ℝ} (hp : p ≠ 0) (hn : 0 < n) (x : ℝ) :
    cell p (√n)⁻¹ ((√n)⁻¹ * (2 * x - 2 * (n*p))) (√n * (q-p)) =
      x * log (q/p) - n * (q-p) := by
  have hd : 0 < √n := sqrt_pos.mpr hn
  have ha : p + (√n)⁻¹ * ((√n)⁻¹ * (2 * x - 2 * (n*p)) / 2) = x / n := by
    field_simp
    rw [sq_sqrt hn.le]
    ring
  rw [cell, ha, show 1 + (√n)⁻¹ * (√n * (q-p) / p) = q / p by field_simp; ring,
    inv_pow, sq_sqrt hn.le]
  field_simp
  ring

theorem actual_cell (he : Same p q) (hm : 0 < m) (w : Fin m → Y) (y : Y) :
    cell (p y) (√m)⁻¹ (histogram p w y) (drift p q m y) =
      count w y * log (q y / p y) - m * (q y - p y) := by
  rw [histogram_eq, drift]
  rcases (p.nonneg y).eq_or_lt with h|h
  · simp [cell, (he y).mp h.symm, ← h]
  exact identity h.ne' (by positivity) _

theorem actual_bound (he : Same p q) (hm : 0 < m) (w : Fin m → Y) (y : Y) :
    cell (p y) (√m)⁻¹ (histogram p w y) (drift p q m y) ≤
      (histogram p w y)^2 / (4 * p y) := by
  rw [actual_cell he hm, histogram_eq]
  rcases (p.nonneg y).eq_or_lt with h|h
  · simp [(he y).mp h.symm, ← h]
  have hq : 0 < q y := (q.nonneg y).lt_of_ne (fun hz => h.ne' ((he y).mpr hz.symm))
  have hn : 0 < (m:ℝ) := by positivity
  have hu := maximized (count_nonneg w y) (mul_pos hn h) (mul_pos hn hq)
  rw [mul_div_mul_left _ _ hn.ne', ← mul_sub] at hu
  apply hu.trans_eq
  rw [mul_pow, inv_pow, sq_sqrt hn.le]
  field_simp
  ring

theorem weighted_sum (f : Y → ℝ) (w : Fin m → Y) :
    ∑ y, count w y * f y = ∑ i, f (w i) := by
  classical
  simp only [count, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp [Histogram.cell]

theorem log_likelihood (he : Same p q) (hm : 0 < m) (w : Fin m → Y) :
    likelihood p m (histogram p w) (drift p q m) =
      exp (∑ i, log (q (w i) / p (w i))) := by
  have hb : (∑ y, cell (p y) (√m)⁻¹ (histogram p w y) (drift p q m y)) ≤
      envelope p (histogram p w) := Finset.sum_le_sum fun y _ => actual_bound he hm w y
  rw [likelihood, min_eq_right hb]
  simp only [actual_cell he hm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    q.sum_eq_one, p.sum_eq_one, sub_self, mul_zero, sub_zero]
  exact congrArg exp (weighted_sum (fun y => log (q y / p y)) w)

/-- The clipped expression is the exact likelihood ratio times the
null mass, including words outside the support of both laws. -/
theorem finite_likelihood (he : Same p q) (hm : 0 < m) (w : Fin m → Y) :
    p.iid m w * likelihood p m (histogram p w) (drift p q m) = q.iid m w := by
  rw [log_likelihood he hm, exp_sum, ProbDist.iid_apply, ProbDist.iid_apply,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases (p.nonneg (w i)).eq_or_lt with h|h
  · rw [← h, zero_mul, (he _).mp h.symm]
  have hq := (q.nonneg (w i)).lt_of_ne (fun hz => h.ne' ((he _).mpr hz.symm))
  rw [exp_log (div_pos hq h), mul_div_cancel₀ _ h.ne']

/-! ## Weak convergence of the likelihood averaged over training -/

variable {α : Type*} [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R]

theorem subsequence {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] {X : ℕ → Ω → E} {Z : Ω' → E}
    (h : TendstoInDistribution X atTop Z (fun _ => P) Q)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    TendstoInDistribution (fun n => X (k n)) atTop Z (fun _ => P) Q :=
  ⟨fun n => h.forall_aemeasurable (k n), h.aemeasurable_limit, h.tendsto.comp hk⟩

theorem bounded_mean {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ => P) Q)
    {M : ℝ} (hm : 0 ≤ M) (hx : ∀ᶠ n in atTop, ∀ ω, X n ω ∈ Icc (0 : ℝ) M)
    (hz : ∀ z, Z z ∈ Icc (0 : ℝ) M) :
    Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 (∫ z, Z z ∂Q)) := by
  let f : C(ℝ, ℝ) := ⟨fun t => max 0 (min M t), by fun_prop⟩
  have hf (x) : f x ∈ Icc (0 : ℝ) M := ⟨le_max_left _ _, max_le hm (min_le_left _ _)⟩
  let g := BoundedContinuousFunction.mkOfBound f M (fun x y => by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(hf x).1, (hf x).2, (hf y).1, (hf y).2])
  have he (x) (h : x ∈ Icc (0 : ℝ) M) : g x = x :=
    (congrArg (max 0) (min_eq_right h.2)).trans (max_eq_right h.1)
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto g
  change Tendsto (fun n => ∫ t, g t ∂P.map (X n)) atTop (𝓝 (∫ t, g t ∂Q.map Z)) at ht
  rw [integral_map h.aemeasurable_limit g.continuous.aestronglyMeasurable,
    show (fun z => g (Z z)) = Z from funext fun z => he _ (hz z)] at ht
  refine ht.congr' ?_
  filter_upwards [hx] with n hn
  rw [integral_map (h.forall_aemeasurable n) g.continuous.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun ω => he _ (hn ω))

variable {U : ℕ → Ω → Y → ℝ} {V : Ω' → Y → ℝ} {N : ℕ → ℕ}

def mixture (p : ProbDist Y ℝ) (Q : Measure Ω') (V : Ω' → Y → ℝ) (z : Y → ℝ) :=
  ∫ ω, gaussian p z (V ω) ∂Q

def average (p : ProbDist Y ℝ) (P : Measure Ω) (U : ℕ → Ω → Y → ℝ) (N : ℕ → ℕ)
    (n : ℕ) (z : Y → ℝ) := ∫ ω, likelihood p (N n) z (U n ω) ∂P

omit [Fintype Y] in
theorem measurable_average {E : Type*} [MeasurableSpace E] {V : Ω' → E}
    {g : (Y → ℝ) → E → ℝ}
    (hg : Measurable (uncurry g)) (hv : AEMeasurable V Q) :
    Measurable (fun z => ∫ ω, g z (V ω) ∂Q) := by
  have hh : Measurable (fun t : (Y → ℝ) × Ω' => g t.1 (hv.mk V t.2)) :=
    hg.comp (measurable_fst.prodMk (hv.measurable_mk.comp measurable_snd))
  have he : (fun z => ∫ ω, g z (V ω) ∂Q) = fun z => ∫ ω, g z (hv.mk V ω) ∂Q :=
    funext fun z => integral_congr_ae (hv.ae_eq_mk.mono fun ω hω => congrArg (g z) hω)
  rw [he]
  exact (hh.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable

theorem mixture_measurable (p : ProbDist Y ℝ) (hv : AEMeasurable V Q) :
    Measurable (mixture p Q V) :=
  measurable_average (gaussian_continuous p).measurable hv

theorem average_measurable (p : ProbDist Y ℝ) (hu : ∀ n, AEMeasurable (U n) P)
    (N : ℕ → ℕ) (n : ℕ) : Measurable (average p P U N n) :=
  measurable_average (likelihood_measurable p (N n)) (hu n)

theorem likelihood_at (p : ProbDist Y ℝ) (m : ℕ) (z : Y → ℝ) :
    Measurable (likelihood p m z) := by
  unfold likelihood cell
  fun_prop

theorem gaussian_at (p : ProbDist Y ℝ) (z : Y → ℝ) :
    Continuous (gaussian p z) := by
  unfold gaussian limitCell
  fun_prop

theorem average_limit (p : ProbDist Y ℝ)
    (h : TendstoInDistribution U atTop V (fun _ => P) Q)
    (hN : Tendsto N atTop atTop) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {z : ℕ → Y → ℝ} {d : Y → ℝ} (hz : Tendsto z atTop (𝓝 d)) :
    Tendsto (fun n => average p P U N (k n) (z n)) atTop (𝓝 (mixture p Q V d)) := by
  let g (n) := likelihood p (N (k n)) (z n)
  have hw : TendstoInDistribution (fun n => g n ∘ U (k n)) atTop
      (gaussian p d ∘ V) (fun _ => P) Q := by
    refine moving_map (C := univ) (g := g) (G := gaussian p d) (subsequence h hk)
      (fun _ => .of_forall fun _ => trivial)
      (fun n => likelihood_at p (N (k n)) (z n))
      ((gaussian_at p d).measurable.comp_aemeasurable h.aemeasurable_limit) ?_
    refine .of_forall fun ω => ?_
    rw [nhdsWithin_univ]
    exact likelihood_limit p ((hN.comp hk).comp tendsto_fst) (hz.comp tendsto_fst) tendsto_snd
  let M := exp (envelope p d) + 1
  have hm : exp (envelope p d) < M := lt_add_one _
  refine bounded_mean hw ((exp_pos _).le.trans hm.le) ?_
    (fun ω => ⟨(exp_pos _).le, (gaussian_bound p d (V ω)).trans hm.le⟩)
  filter_upwards [(((envelope_continuous p).tendsto _).comp hz).rexp.eventually_lt_const hm]
    with n hn ω
  exact ⟨(exp_pos _).le, (likelihood_bound p (N (k n)) (z n) (U (k n) ω)).trans hn.le⟩

theorem mixture_limit (p : ProbDist Y ℝ)
    (h : TendstoInDistribution U atTop V (fun _ => P) Q) (hN : Tendsto N atTop atTop)
    (d : Y → ℝ) :
    Tendsto (uncurry (average p P U N)) (atTop ×ˢ 𝓝 d) (𝓝 (mixture p Q V d)) := by
  refine tendsto_iff_seq_tendsto.mpr fun x hx => ?_
  exact average_limit p h hN (tendsto_fst.comp hx) (tendsto_snd.comp hx)

theorem mixture_nonneg (p : ProbDist Y ℝ) (Q : Measure Ω') (V : Ω' → Y → ℝ) (z : Y → ℝ) :
    0 ≤ mixture p Q V z := integral_nonneg fun _ => (exp_pos _).le

theorem mixture_pos (p : ProbDist Y ℝ) (hv : AEMeasurable V Q) (z : Y → ℝ) :
    0 < mixture p Q V z := by
  have hi : Integrable (fun ω => gaussian p z (V ω)) Q :=
    .of_bound (((gaussian_at p z).measurable.comp_aemeasurable hv).aestronglyMeasurable)
      (exp (envelope p z)) (.of_forall fun ω => by
        rw [norm_eq_abs, abs_of_pos (show 0 < gaussian p z (V ω) from exp_pos _)]
        exact gaussian_bound _ _ _)
  refine (mixture_nonneg p Q V z).lt_of_ne fun he => ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => (exp_pos _).le) hi).mp he.symm
  obtain ⟨ω, hω⟩ := hz.exists
  exact (exp_pos _).ne' hω

variable {D : ℕ → Source P Y}

def shifts (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (n : ℕ) (ω : Ω) := drift p ((D n).row ω) (N n)

/-- Weak convergence of the local alternatives. A single random
probability vector is drawn and reused throughout a panel. -/
structure LocalLaw (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (Q : Measure Ω') [IsProbabilityMeasure Q] (V : Ω' → Y → ℝ) : Prop where
  grows : Tendsto N atTop atTop
  support : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Same p ((D n).row ω)
  limit : TendstoInDistribution (shifts D p N) atTop V (fun _ => P) Q

theorem marginal (h : LocalLaw D p N Q V) :
    ∀ᶠ n in atTop, ∀ w : Fin (N n) → Y, observations D N n w =
      p.iid (N n) w * average p P (shifts D p N) N n (histogram p w) := by
  filter_upwards [h.grows.eventually_gt_atTop 0, h.support] with n hn he w
  rw [average, ← integral_const_mul]
  exact integral_congr_ae (he.mono fun _ hx => (finite_likelihood hx hn w).symm)

/-! ## The Gaussian law of the baseline experiment -/

variable [MeasurableSpace Y] [MeasurableSingletonClass Y] {Z : α → Y → ℝ}

abbrev nullLaw (p : ProbDist Y ℝ) := Stream.law p.toPMF.toMeasure

def word (m : ℕ) (ω : ℕ → Y) (i : Fin m) := ω i

theorem word_law (p : ProbDist Y ℝ) (m : ℕ) :
    MeasurePreserving (word m) (nullLaw p) (p.iid m).toPMF.toMeasure := by
  let h := Stream.iid p.toPMF.toMeasure
  refine ⟨Measurable.of_eval fun i => (h.measurePreserving i).measurable, ?_⟩
  rw [ProbDist.iid, ProbDist.pi_toMeasure]
  have hi := h.indep.precomp (Fin.val_injective (n := m))
  have hh := hi.map_fun_eq_pi_map (fun i : Fin m =>
    (h.measurePreserving i.val).measurable.aemeasurable)
  exact hh.trans (congrArg Measure.pi (funext fun i : Fin m => (h.measurePreserving i.val).map_eq))

theorem word_expect (p : ProbDist Y ℝ) (m : ℕ) (f : (Fin m → Y) → ℝ) :
    (p.iid m).expect f = ∫ ω, f (word m ω) ∂nullLaw p := by
  have h := word_law p m
  rw [← ProbDist.integral_toPMF, ← h.map_eq]
  exact integral_map h.measurable.aemeasurable
    (measurable_of_countable f).aestronglyMeasurable

theorem atom (p : ProbDist Y ℝ) (y : Y) : p.toPMF.toMeasure.real {y} = p y := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ProbDist.toPMF_apply, ENNReal.toReal_ofReal (p.nonneg _)]

theorem histogram_eq_fluctuation (p : ProbDist Y ℝ) (m : ℕ) (ω : ℕ → Y) :
    histogram p (word m ω) = Frequencies.fluctuation p.toPMF.toMeasure Stream.obs m ω := by
  classical
  funext y
  rw [histogram, Frequencies.fluctuation, Walk.scaled, Walk.sum,
    ← Fin.sum_univ_eq_sum_range (fun i => Frequencies.centered p.toPMF.toMeasure y
      (Stream.obs i ω))]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases h : ω i.val = y <;>
    simp [Frequencies.centered, atom, Stream.obs, word, Histogram.cell, Set.indicator, h,
      mul_comm (p y)]

abbrev Null (p : ProbDist Y ℝ) (R : Measure α) [IsProbabilityMeasure R]
    (Z : α → Y → ℝ) :=
  Frequencies.Bridge p.toPMF.toMeasure Stream.obs (nullLaw p) Z R

/-- Existence with the full centered multinomial covariance, including
the singular case. This uses the same Wat09 process as basin selection. -/
theorem null (p : ProbDist Y ℝ) :
    ∃ (α : Type) (_ : MeasurableSpace α) (R : Measure α) (_ : IsProbabilityMeasure R)
        (Z : α → Y → ℝ), Null p R Z :=
  Frequencies.bridge (Stream.iid p.toPMF.toMeasure)

def noise (p : ProbDist Y ℝ) (m : ℕ) (ω : ℕ → Y) := histogram p (word m ω)

theorem noise_limit (g : Null p R Z) (hN : Tendsto N atTop atTop) :
    TendstoInDistribution (fun n => noise p (N n)) atTop Z (fun _ => nullLaw p) R := by
  have ht := subsequence g.limit hN
  exact ht.congr (fun _ => .of_forall fun _ => (histogram_eq_fluctuation _ _ _).symm) .rfl

theorem limit (g : Null p R Z) (h : LocalLaw D p N Q V) :
    TendstoInDistribution
      (fun n ω => average p P (shifts D p N) N n (noise p (N n) ω))
      atTop (mixture p Q V ∘ Z) (fun _ => nullLaw p) R := by
  refine moving_map (C := univ) (g := average p P (shifts D p N) N)
    (G := mixture p Q V) (noise_limit g h.grows) (fun _ => .of_forall fun _ => trivial)
    (average_measurable p h.limit.forall_aemeasurable N)
    ((mixture_measurable p h.limit.aemeasurable_limit).comp_aemeasurable
      g.limit.aemeasurable_limit) ?_
  refine .of_forall fun ω => ?_
  rw [nhdsWithin_univ]
  exact mixture_limit p h.limit h.grows _

/-- Joint convergence for composite experiments. Different hypotheses
can have different random alternative spaces, including different
dimensions and different couplings of all hidden variables. -/
theorem joint {I : Type*} [Finite I] {T : I → Type*} [∀ i, MeasurableSpace (T i)]
    {M : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (M i)]
    {A : ∀ i, T i → Y → ℝ} {S : I → Type*} [∀ i, MeasurableSpace (S i)]
    {P : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (P i)]
    {D : ∀ i, ℕ → Source (P i) Y}
    (g : Null p R Z) (hN : Tendsto N atTop atTop)
    (h : ∀ i, LocalLaw (D i) p N (M i) (A i)) :
    TendstoInDistribution
      (fun n ω i => average p (P i) (shifts (D i) p N) N n (noise p (N n) ω))
      atTop (fun x i => mixture p (M i) (A i) (Z x)) (fun _ => nullLaw p) R := by
  let := Fintype.ofFinite I
  let F (n : ℕ) (x : Y → ℝ) (i : I) := average p (P i) (shifts (D i) p N) N n x
  let G (x : Y → ℝ) (i : I) := mixture p (M i) (A i) x
  refine moving_map (C := univ) (g := F) (G := G) (noise_limit g hN)
    (fun _ => .of_forall fun _ => trivial)
    (fun n => Measurable.of_eval fun i =>
      average_measurable p (h i).limit.forall_aemeasurable N n)
    (AEMeasurable.of_eval fun i =>
      (mixture_measurable p (h i).limit.aemeasurable_limit).comp_aemeasurable
        g.limit.aemeasurable_limit) ?_
  refine .of_forall fun ω => ?_
  rw [nhdsWithin_univ]
  exact tendsto_pi_nhds.mpr fun i => mixture_limit p (h i).limit hN _

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem fixed_eq (P : Measure Ω) [IsProbabilityMeasure P] (p : ProbDist Y ℝ)
    (N : ℕ → ℕ) (n : ℕ) :
    observations (fixed P (fun _ => p)) N n = p.iid (N n) := by
  refine ProbDist.ext (funext fun w => ?_)
  change (∫ _ : Ω, p.iid (N n) w ∂P) = _
  simp

/-- Limiting sum of the two optimal testing errors against the
baseline. No moment condition on the random displacement V. -/
theorem overlap (g : Null p R Z) (h : LocalLaw D p N Q V) :
    Tendsto (fun n => 1 - tvDist (observations D N n)
        (observations (fixed P (fun _ => p)) N n)) atTop
      (𝓝 (∫ x, min (mixture p Q V (Z x)) 1 ∂R)) := by
  have ht : TendstoInDistribution
      (fun n ω => min (average p P (shifts D p N) N n (noise p (N n) ω)) 1)
      atTop (fun x => min (mixture p Q V (Z x)) 1) (fun _ => nullLaw p) R :=
    (limit g h).continuous_comp (g := fun t : ℝ => min t 1) (by fun_prop)
  have he := bounded_mean ht (M := 1) zero_le_one
    (.of_forall fun n ω => ⟨le_min (integral_nonneg fun _ => (exp_pos _).le) zero_le_one,
      min_le_right _ _⟩)
    (fun x => ⟨le_min (mixture_nonneg p Q V (Z x)) zero_le_one, min_le_right _ _⟩)
  refine he.congr' ?_
  filter_upwards [marginal h] with n hn
  unfold noise
  rw [fixed_eq, ← sum_min_eq_one_sub_tvDist, ← word_expect p (N n)
    (fun w => min (average p P (shifts D p N) N n (histogram p w)) 1), ProbDist.expect]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hn, mul_min_of_nonneg _ _ (ProbDist.nonneg _ _), mul_one]

/-! ## Normalization without moment assumptions on the signal -/

open Frequencies

theorem projection (g : Null p R Z) (t : Y → ℝ) :
    HasLaw (fun x => pairing (Z x) t)
      (gaussianReal 0 Var[t; p.toPMF.toMeasure].toNNReal) R := by
  have hh := g.limit.continuous_comp (pairing_continuous t)
  have ht := centered_clt (measurable_of_countable t) (Walk.finite_lp _ _)
    (Stream.iid p.toPMF.toMeasure)
  refine ⟨hh.aemeasurable_limit, ?_⟩
  exact (tendstoInDistribution_unique _ hh (ht.congr
    (fun n => .of_forall fun ω => (sample_eq t n ω).symm) .rfl)).trans Measure.map_id

theorem LocalLaw.tangent_ae (h : LocalLaw D p N Q V) :
    ∀ᵐ ω ∂Q, V ω ∈ tangent p.toPMF.toMeasure := by
  let S := tangent p.toPMF.toMeasure
  have hs : IsClosed S := by
    obtain ⟨_, _, _, _, _, g⟩ := null p
    dsimp [S]
    rw [← g.support]
    exact Measure.isClosed_support
  have ha : ∀ᶠ n in atTop, P.map (shifts D p N n) Sᶜ = 0 := by
    filter_upwards [h.support] with n hn
    rw [Measure.map_apply_of_aemeasurable (h.limit.forall_aemeasurable n)
      hs.isOpen_compl.measurableSet]
    suffices ∀ᵐ ω ∂P, shifts D p N n ω ∈ S from this
    filter_upwards [hn] with ω hω
    constructor
    · simp only [shifts, drift, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ProbDist.sum_eq_one, sub_self, mul_zero]
    intro y hy
    have hz : p y = 0 := by rw [← atom, measureReal_def, hy, ENNReal.toReal_zero]
    simp [shifts, drift, hz, (hω y).mp hz]
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.limit.tendsto hs.isOpen_compl
  change Q.map V Sᶜ ≤ liminf (fun n => P.map (shifts D p N n) Sᶜ) atTop at hu
  have he : (fun n => P.map (shifts D p N n) Sᶜ) =ᶠ[atTop] fun _ => 0 := ha
  rw [liminf_congr he, liminf_const, nonpos_iff_eq_zero,
    Measure.map_apply_of_aemeasurable h.limit.aemeasurable_limit
      hs.isOpen_compl.measurableSet] at hu
  exact hu

def direction (p : ProbDist Y ℝ) (u : Y → ℝ) (y : Y) := u y / p y

theorem center_direction {u : Y → ℝ} (hu : u ∈ tangent p.toPMF.toMeasure) :
    ∫ y, direction p u y ∂p.toPMF.toMeasure = 0 := by
  rw [ProbDist.integral_toPMF, ProbDist.expect, ← hu.1]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hp : p y = 0
  · have hy := hu.2 y (by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ProbDist.toPMF_apply,
        hp, ENNReal.ofReal_zero])
    simp [hp, hy]
  unfold direction
  field_simp

theorem gaussian_eq {u : Y → ℝ} (hu : u ∈ tangent p.toPMF.toMeasure) (z : Y → ℝ) :
    gaussian p z u = exp (pairing z (direction p u) -
      Var[direction p u; p.toPMF.toMeasure] / 2) := by
  rw [gaussian, variance_eq_sub (Walk.finite_lp _ _), center_direction hu, ProbDist.integral_toPMF,
    ProbDist.expect, zero_pow (by decide : 2 ≠ 0), sub_zero, pairing,
    ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine congrArg exp (Finset.sum_congr rfl fun y _ => ?_)
  simp only [Pi.pow_apply, limitCell, direction]
  by_cases hp : p y = 0
  · simp [hp]
  field_simp

theorem gaussian_mean (g : Null p R Z) {u : Y → ℝ} (hu : u ∈ tangent p.toPMF.toMeasure) :
    ∫ x, gaussian p (Z x) u ∂R = 1 := by
  have he := mgf_gaussianReal (projection g (direction p u)) 1
  simp only [mgf, one_mul, mul_one, one_pow, zero_add,
    Real.coe_toNNReal _ (variance_nonneg _ _)] at he
  simp_rw [gaussian_eq hu, exp_sub]
  rw [integral_div, he, div_self (exp_pos _).ne']

theorem integrable_gaussian (g : Null p R Z) {u : Y → ℝ}
    (hu : u ∈ tangent p.toPMF.toMeasure) : Integrable (fun x => gaussian p (Z x) u) R := by
  by_contra hn
  have h := gaussian_mean g hu
  rw [integral_undef hn] at h
  exact zero_ne_one h

theorem LocalLaw.joint_integrable (h : LocalLaw D p N Q V) (g : Null p R Z) :
    Integrable (fun x : α × Ω' => gaussian p (Z x.1) (V x.2)) (R.prod Q) := by
  have h₁ : AEMeasurable (Z ∘ Prod.fst) (R.prod Q) :=
    g.limit.aemeasurable_limit.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h₂ : AEMeasurable (V ∘ Prod.snd) (R.prod Q) :=
    h.limit.aemeasurable_limit.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm := h₁.prodMk h₂
  have he : AEStronglyMeasurable (fun x : α × Ω' => gaussian p (Z x.1) (V x.2)) (R.prod Q) :=
    ((gaussian_continuous p).measurable.comp_aemeasurable hm).aestronglyMeasurable
  apply (integrable_prod_iff' he).mpr
  constructor
  · filter_upwards [h.tangent_ae] with ω hω
    exact integrable_gaussian g hω
  refine (integrable_const (μ := Q) (1 : ℝ)).congr ?_
  filter_upwards [h.tangent_ae] with ω hω
  change 1 = ∫ x, ‖gaussian p (Z x) (V ω)‖ ∂R
  rw [← gaussian_mean g hω]
  exact integral_congr_ae (.of_forall fun x =>
    (Real.norm_of_nonneg (show 0 ≤ gaussian p (Z x) (V ω) from (exp_pos _).le)).symm)

theorem LocalLaw.integrable (h : LocalLaw D p N Q V) (g : Null p R Z) :
    Integrable (fun x => mixture p Q V (Z x)) R :=
  (h.joint_integrable g).integral_prod_left

theorem LocalLaw.mean (h : LocalLaw D p N Q V) (g : Null p R Z) :
    ∫ x, mixture p Q V (Z x) ∂R = 1 := by
  unfold mixture
  rw [integral_integral_swap (h.joint_integrable g)]
  exact (integral_congr_ae (h.tangent_ae.mono fun _ hu =>
    gaussian_mean g hu)).trans (by simp)

end Rati.SLT.Phase.Panel.Local
