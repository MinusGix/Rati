/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LimitExperiment
import Rati.Learning.InformationLimits
import RatiSLT.Analytic.PanelLikelihood

/-!
# Decisions and comparison in the critical panel experiment

The null likelihood vector has a joint weak limit with no loss of
mass. Thus every continuous positively homogeneous functional of the
columns converges after summation. In particular the optimal values
converge uniformly over bounded finite decision problems, including
priors and action sets chosen after seeing the panel size.

Each hypothesis may induce a different latent experiment. Only the
single-symbol baseline and the observation alphabet have to agree.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Local

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Rati.Math

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]

private theorem lower {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution X atTop Z (fun _ => P) Q)
    (hx : ∀ n ω, 0 ≤ X n ω) (hz : ∀ z, 0 ≤ Z z)
    (hi : ∀ n, Integrable (X n) P) (hj : Integrable Z Q)
    {r : ℝ} (hr : r < ∫ z, Z z ∂Q) :
    ∀ᶠ n in atTop, r < ∫ ω, X n ω ∂P := by
  have ht : Tendsto (fun k : ℕ => ∫ z, min (Z z) (k : ℝ) ∂Q) atTop (𝓝 (∫ z, Z z ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence Z
      (fun k => (hj.aemeasurable.min aemeasurable_const).aestronglyMeasurable) hj
      (fun k => .of_forall fun z => ?_) (.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (le_min (hz z) (Nat.cast_nonneg _))]
      exact min_le_left _ _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Z z))] with k hk
    exact (min_eq_left hk).symm
  obtain ⟨k, hk⟩ := (ht.eventually_const_lt hr).exists
  have hw := h.continuous_comp (g := fun t => min t (k : ℝ)) (by fun_prop)
  have hb := bounded_mean hw (Nat.cast_nonneg k)
    (.of_forall fun n ω => ⟨le_min (hx n ω) (Nat.cast_nonneg _), min_le_right _ _⟩)
    (fun z => ⟨le_min (hz z) (Nat.cast_nonneg _), min_le_right _ _⟩)
  filter_upwards [hb.eventually_const_lt hk] with n hn
  exact hn.trans_le (integral_mono ((hi n).inf (integrable_const (k : ℝ))) (hi n)
    (fun _ => min_le_left _ _))

variable {I : Type*} [Fintype I]

def linearBound (c : ℝ) (v : I → ℝ) := c * ∑ i, v i

/-- Homogeneity is needed only on the positive orthant. -/
def Homogeneous (f : (I → ℝ) → ℝ) :=
  ∀ c : ℝ, 0 ≤ c → ∀ v : I → ℝ, 0 ≤ v → f (c • v) = c * f v

theorem Homogeneous.bound {f : (I → ℝ) → ℝ} (h : Homogeneous f) (hc : Continuous f) :
    ∃ c, ∀ v, 0 ≤ v → ‖f v‖ ≤ linearBound c v := by
  obtain ⟨c, he⟩ := (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨c, fun v hv => ?_⟩
  have hs : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv i
  rcases hs.eq_or_lt with hz|ht
  · have hh := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun i _ => (show 0 ≤ v i from hv i))).mp hz.symm
    have hv' : v = 0 := funext fun i => hh i (Finset.mem_univ _)
    have h₀ : f 0 = 0 := by simpa using h 0 le_rfl 0 le_rfl
    simp [linearBound, hv', h₀]
  let u := (∑ i, v i)⁻¹ • v
  have hu : 0 ≤ u := smul_nonneg (inv_nonneg.mpr ht.le) hv
  have hm : u ∈ Icc (0 : I → ℝ) 1 := by
    refine ⟨hu, fun i => ?_⟩
    change (∑ i, v i)⁻¹ * v i ≤ 1
    exact (inv_mul_le_iff₀ ht).mpr (by
      rw [mul_one]
      exact Finset.single_le_sum (fun j _ => (show 0 ≤ v j from hv j)) (Finset.mem_univ i))
  have hr := h (∑ i, v i) ht.le u hu
  rw [show (∑ i, v i) • u = v from smul_inv_smul₀ ht.ne' v] at hr
  rw [hr, norm_mul, Real.norm_of_nonneg ht.le, linearBound, mul_comm c]
  exact mul_le_mul_of_nonneg_left (he u hm) ht.le

/-! ## Stability under small changes of the experiment -/

private theorem scaled_mem {x : I → ℝ} (hx : 0 ≤ x) {s : ℝ}
    (hs : 0 < s) (ht : ∑ i, x i ≤ s) : s⁻¹ • x ∈ Icc (0 : I → ℝ) 1 := by
  refine ⟨smul_nonneg (inv_nonneg.mpr hs.le) hx, fun i => ?_⟩
  change s⁻¹ * x i ≤ 1
  rw [inv_mul_le_iff₀ hs, mul_one]
  exact (Finset.single_le_sum (fun j _ => (show 0 ≤ x j from hx j))
    (Finset.mem_univ i)).trans ht

/-- A modulus independent of the size of the observation alphabet.
The additive error scales with column mass. -/
theorem Homogeneous.modulus {f : (I → ℝ) → ℝ} (h : Homogeneous f) (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) : ∃ C : ℝ, ∀ x y, 0 ≤ x → 0 ≤ y →
      |f x - f y| ≤ ε * ((∑ i, x i) + ∑ i, y i) + C * ∑ i, |x i - y i| := by
  obtain ⟨c, hc⟩ := h.bound hf
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : I → ℝ) 1)
      hf.continuousOn) ε he
  let C := |c| / δ
  refine ⟨C, fun x y hx hy => ?_⟩
  let s := (∑ i, x i) + ∑ i, y i
  let r := ∑ i, |x i - y i|
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx' : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  have hy' : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => hy i
  have hs : 0 ≤ s := add_nonneg hx' hy'
  by_cases hd' : r < δ * s
  · have hp := pos_of_mul_pos_right (hr.trans_lt hd') hd.le
    have hd'' : dist (s⁻¹ • x) (s⁻¹ • y) < δ := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_lt_iff₀ hp, mul_comm]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_) hd'
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (x j - y j)) (Finset.mem_univ i)
    have hle := hδ _ (scaled_mem hx hp (le_add_of_nonneg_right hy')) _
      (scaled_mem hy hp (le_add_of_nonneg_left hx')) hd''
    rw [Real.dist_eq, h _ (inv_nonneg.mpr hp.le) _ hx, h _ (inv_nonneg.mpr hp.le) _ hy,
      ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp), inv_mul_lt_iff₀ hp, mul_comm] at hle
    exact hle.le.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg (abs_nonneg _) hd.le) hr))
  have hle : c * s ≤ C * r := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) hs).trans ?_
    calc
      _ = C * (δ * s) := by unfold C; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hd') (div_nonneg (abs_nonneg _) hd.le)
  refine (abs_sub _ _).trans ((add_le_add (hc x hx) (hc y hy)).trans ?_)
  unfold linearBound
  rw [← mul_add]
  exact hle.trans (le_add_of_nonneg_left (mul_nonneg he.le hs))

theorem Homogeneous.channel_bound {W : Type*} [Fintype W] {f : (I → ℝ) → ℝ} {ε C : ℝ}
    (hm : ∀ x y, 0 ≤ x → 0 ≤ y →
      |f x - f y| ≤ ε * ((∑ i, x i) + ∑ i, y i) + C * ∑ i, |x i - y i|)
    (D E : Channel I W ℝ) :
    |(∑ w, f (fun i => D i w)) - ∑ w, f (fun i => E i w)| ≤
      ε * (2 * Fintype.card I) + C * ∑ i, 2 * tvDist (D i) (E i) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ =>
    hm _ _ (fun i => (D i).nonneg w) (fun i => (E i).nonneg w)).trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  have he (K : Channel I W ℝ) : (∑ w, ∑ i, K i w) = (Fintype.card I : ℝ) := by
    rw [Finset.sum_comm]
    simp [ProbDist.sum_eq_one]
  rw [he, he, ← two_mul, Finset.sum_comm]
  simp only [tvDist, ← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]

omit [Fintype I] in
/-- If the rowwise TV distances vanish, all continuous homogeneous
statistics have the same limits, including conditional entropy. -/
theorem Homogeneous.transfer [Finite I] {W : ℕ → Type*} [∀ n, Fintype (W n)]
    {D E : ∀ n, Channel I (W n) ℝ} {f : (I → ℝ) → ℝ} {a : ℝ}
    (h : Homogeneous f) (hf : Continuous f)
    (ht : ∀ i, Tendsto (fun n => tvDist (D n i) (E n i)) atTop (𝓝 0))
    (hl : Tendsto (fun n => ∑ w, f (fun i => E n i w)) atTop (𝓝 a)) :
    Tendsto (fun n => ∑ w, f (fun i => D n i w)) atTop (𝓝 a) := by
  let := Fintype.ofFinite I
  have hv : Tendsto (fun n => ∑ i, 2 * tvDist (D n i) (E n i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => (ht i).const_mul 2)
  simp only [Metric.tendsto_nhds, Real.dist_eq] at hl ⊢
  intro ε he
  let r := 2 * (Fintype.card I : ℝ)
  have hr : 0 < r + 1 := by unfold r; positivity
  let d := (ε / 2) / (r + 1)
  obtain ⟨C, hc⟩ := h.modulus hf (div_pos (half_pos he) hr)
  have h' : d * r + C * 0 < ε / 2 := by
    rw [mul_zero, add_zero]
    exact (mul_lt_mul_of_pos_left (lt_add_one r) (div_pos (half_pos he) hr)).trans_eq
      (div_mul_cancel₀ _ hr.ne')
  filter_upwards [hl (ε / 2) (half_pos he),
    ((hv.const_mul C).const_add (d * r)).eventually_lt_const h'] with n hn ht'
  refine (abs_sub_le _ (∑ w, f (fun i => E n i w)) _).trans_lt ?_
  exact (add_lt_add ((channel_bound hc (D n) (E n)).trans_lt ht') hn).trans_eq
    (add_halves ε)

variable {X : ℕ → Ω → I → ℝ} {U : Ω' → I → ℝ}

omit [IsProbabilityMeasure P] in
theorem linear_mean (c : ℝ) {W : Ω → I → ℝ} (hi : ∀ i, Integrable (fun x => W x i) P)
    (hh : ∀ i, ∫ x, W x i ∂P = 1) :
    ∫ x, linearBound c (W x) ∂P = c * Fintype.card I := by
  unfold linearBound
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp [hh]

/-- Transfer a weak limit through an unbounded continuous statistic
when a continuous envelope preserves its mass. -/
theorem enveloped_limit {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} {U : Ω' → E} {b f : E → ℝ} {a : ℝ}
    (h : TendstoInDistribution X atTop U (fun _ => P) Q)
    (hf : Continuous f) (cb : Continuous b)
    (bi : ∀ n, Integrable (fun x => b (X n x)) P) (bj : Integrable (fun x => b (U x)) Q)
    (hx : ∀ n ω, |f (X n ω)| ≤ b (X n ω)) (hz : ∀ z, |f (U z)| ≤ b (U z))
    (hn : Tendsto (fun n => ∫ ω, b (X n ω) ∂P) atTop (𝓝 a)) (he : ∫ z, b (U z) ∂Q = a) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ z, f (U z) ∂Q)) := by
  have hi' (n) : Integrable (fun x => f (X n x)) P := (bi n).mono'
    ((hf.measurable.comp_aemeasurable (h.forall_aemeasurable n)).aestronglyMeasurable)
    (.of_forall fun ω => hx n ω)
  have hj' : Integrable (fun x => f (U x)) Q := bj.mono'
    ((hf.measurable.comp_aemeasurable h.aemeasurable_limit).aestronglyMeasurable)
    (.of_forall fun z => hz z)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨s, hs₁, hs₂⟩ := exists_between hr
    have ht := h.continuous_comp (cb.add hf)
    have hl := lower ht
      (fun n ω => by simpa only [Function.comp_apply, Pi.add_apply] using
        neg_le_iff_add_nonneg'.mp (abs_le.mp (hx n ω)).1)
      (fun z => by simpa only [Function.comp_apply, Pi.add_apply] using
        neg_le_iff_add_nonneg'.mp (abs_le.mp (hz z)).1)
      (fun n => (bi n).add (hi' n)) (bj.add hj') (r := a + s)
    have hs : a + s < ∫ z, b (U z) + f (U z) ∂Q := by
      rw [integral_add bj hj', he]
      exact add_lt_add_right hs₂ _
    filter_upwards [hl hs, hn.eventually_lt_const (show a < a + (s-r) by linarith)] with n hn' hn
    change a + s < ∫ ω, b (X n ω) + f (X n ω) ∂P at hn'
    rw [integral_add (bi n) (hi' n)] at hn'
    linarith
  intro r hr
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hr
  have ht := h.continuous_comp (cb.sub hf)
  have hl := lower ht
    (fun n ω => sub_nonneg.mpr (abs_le.mp (hx n ω)).2)
    (fun z => sub_nonneg.mpr (abs_le.mp (hz z)).2)
    (fun n => (bi n).sub (hi' n)) (bj.sub hj') (r := a - s)
  have hs : a - s < ∫ z, b (U z) - f (U z) ∂Q := by
    rw [integral_sub bj hj', he]
    exact sub_lt_sub_left hs₁ _
  filter_upwards [hl hs, hn.eventually_lt_const (show a < a + (r-s) by linarith)] with n hn' hn
  change a - s < ∫ ω, b (X n ω) - f (X n ω) ∂P at hn'
  rw [integral_sub (bi n) (hi' n)] at hn'
  linarith

theorem enveloped {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : ℕ → Ω → E} {U : Ω' → E} {b f : E → ℝ} {a : ℝ}
    (h : TendstoInDistribution X atTop U (fun _ => P) Q)
    (hf : Continuous f) (cb : Continuous b)
    (bi : ∀ n, Integrable (fun x => b (X n x)) P) (bj : Integrable (fun x => b (U x)) Q)
    (hx : ∀ n ω, |f (X n ω)| ≤ b (X n ω)) (hz : ∀ z, |f (U z)| ≤ b (U z))
    (hn : ∀ᶠ n in atTop, ∫ ω, b (X n ω) ∂P = a) (he : ∫ z, b (U z) ∂Q = a) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ z, f (U z) ∂Q)) :=
  enveloped_limit h hf cb bi bj hx hz (tendsto_const_nhds.congr' (hn.mono fun _ he' => he'.symm)) he

theorem expectation {f : (I → ℝ) → ℝ} (hf : Continuous f)
    (h : TendstoInDistribution X atTop U (fun _ => P) Q)
    (hx : ∀ n ω, 0 ≤ X n ω) (hz : ∀ z, 0 ≤ U z)
    (hi : ∀ n i, Integrable (fun ω => X n ω i) P)
    (hj : ∀ i, Integrable (fun z => U z i) Q)
    (hn : ∀ᶠ n in atTop, ∀ i, ∫ ω, X n ω i ∂P = 1)
    (hu : ∀ i, ∫ z, U z i ∂Q = 1)
    (hb : ∃ c, ∀ v, 0 ≤ v → ‖f v‖ ≤ linearBound c v) :
    Tendsto (fun n => ∫ ω, f (X n ω) ∂P) atTop (𝓝 (∫ z, f (U z) ∂Q)) := by
  obtain ⟨c, hc⟩ := hb
  let b := linearBound (I := I) c
  have cb : Continuous b := by unfold b linearBound; fun_prop
  have bi (n) : Integrable (fun x => b (X n x)) P :=
    (integrable_finsetSum _ (fun i _ => hi n i)).const_mul _
  have bj : Integrable (fun x => b (U x)) Q :=
    (integrable_finsetSum _ (fun i _ => hj i)).const_mul _
  exact enveloped h hf cb bi bj (fun n ω => hc _ (hx n ω)) (fun z => hc _ (hz z))
    (hn.mono fun n hm => linear_mean c (hi n) hm) (linear_mean c hj hu)

/-! ## Critical experiment -/

variable {Y α : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R] {Z : α → Y → ℝ}
  {p : ProbDist Y ℝ} {N : ℕ → ℕ}

theorem finite_mean {D : ℕ → Source P Y} {V : Ω' → Y → ℝ}
    (h : LocalLaw D p N Q V) :
    ∀ᶠ n in atTop, ∫ ω, average p P (shifts D p N) N n (noise p (N n) ω) ∂nullLaw p = 1 := by
  filter_upwards [marginal h] with n hn
  unfold noise
  rw [← word_expect p (N n) (fun w => average p P (shifts D p N) N n (histogram p w)),
    ProbDist.expect]
  simp only [← hn, ProbDist.sum_eq_one]

omit [IsProbabilityMeasure P] in
theorem finite_integrable (p : ProbDist Y ℝ) (D : ℕ → Source P Y) (N : ℕ → ℕ) (n : ℕ) :
    Integrable (fun ω => average p P (shifts D p N) N n (noise p (N n) ω)) (nullLaw p) := by
  let f (w : Fin (N n) → Y) := average p P (shifts D p N) N n (histogram p w)
  exact ((word_law p (N n)).integrable_comp
    (measurable_of_countable f).aestronglyMeasurable).mpr .of_finite

variable {T S : I → Type*} [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (S i)]
  {M : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (M i)]
  {P : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (P i)]
  {A : ∀ i, T i → Y → ℝ} {D : ∀ i, ℕ → Source (P i) Y}

def experiment (D : ∀ i, ℕ → Source (P i) Y) (N : ℕ → ℕ) (n : ℕ) :
    Channel I (Fin (N n) → Y) ℝ := ⟨fun i => observations (D i) N n⟩

def densities (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A : ∀ i, T i → Y → ℝ)
    (z : Y → ℝ) (i : I) := mixture p (M i) (A i) z

def evaluate (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A : ∀ i, T i → Y → ℝ)
    (R : Measure α) (Z : α → Y → ℝ) (f : (I → ℝ) → ℝ) :=
  ∫ x, f (densities p M A (Z x)) ∂R

variable [Nonempty I] (g : Null p R Z) (h : ∀ i, LocalLaw (D i) p N (M i) (A i))

omit [Fintype I] in
include g h in
/-- Convergence for every continuous, degree-one column statistic.
Exact normalization of both experiments supplies the needed tail
control. -/
theorem statistic [Finite I] {f : (I → ℝ) → ℝ} (hf : Continuous f) (hh : Homogeneous f) :
    Tendsto (fun n => ∑ w, f (fun i => experiment D N n i w)) atTop
      (𝓝 (evaluate p M A R Z f)) := by
  let := Fintype.ofFinite I
  have hw := joint g (h (Classical.arbitrary I)).grows h
  have hm : ∀ᶠ n in atTop, ∀ i,
      ∫ ω, average p (P i) (shifts (D i) p N) N n (noise p (N n) ω) ∂nullLaw p = 1 :=
    eventually_all.mpr fun i => finite_mean (h i)
  have ht := expectation hf hw (fun _ _ _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun _ _ => mixture_nonneg _ _ _ _) (fun n i => finite_integrable _ (D i) N n)
    (fun i => (h i).integrable g) hm (fun i => (h i).mean g) (hh.bound hf)
  have he : ∀ᶠ n in atTop, ∀ i, ∀ w : Fin (N n) → Y, observations (D i) N n w =
      p.iid (N n) w * average p (P i) (shifts (D i) p N) N n (histogram p w) :=
    eventually_all.mpr fun i => marginal (h i)
  refine ht.congr' ?_
  filter_upwards [he] with n hn
  unfold noise
  rw [← word_expect p (N n) (fun w =>
    f (fun i => average p (P i) (shifts (D i) p N) N n (histogram p w))), ProbDist.expect]
  refine Finset.sum_congr rfl fun w _ => ?_
  change _ = f (fun i => observations (D i) N n w)
  simp only [hn]
  exact (hh _ ((p.iid _).nonneg _) _ (fun i => integral_nonneg fun _ => (exp_pos _).le)).symm

def reward {W : Type*} [Fintype W] [Nonempty W] (u : I → W → ℝ) (v : I → ℝ) :=
  finMax fun a => ∑ i, v i * u i a

omit [Nonempty I] in
theorem reward_continuous {W : Type*} [Fintype W] [Nonempty W] (u : I → W → ℝ) :
    Continuous (reward u) := by
  unfold reward finMax
  exact Continuous.finset_sup'_apply (f := fun (a : W) (v : I → ℝ) => ∑ i, v i * u i a)
    Finset.univ_nonempty fun _ _ => by fun_prop

omit [Nonempty I] in
theorem reward_homogeneous {W : Type*} [Fintype W] [Nonempty W] (u : I → W → ℝ) :
    Homogeneous (reward u) := by
  intro c hc v _
  simp only [reward, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    finMax_mul_nonneg hc]

include g h in
theorem optimum {W : Type*} [Fintype W] [Nonempty W] (u : I → W → ℝ) :
    Tendsto (fun n => (experiment D N n).optimum u) atTop
      (𝓝 (evaluate p M A R Z (reward u))) := by
  simp only [Channel.optimum_sum]
  exact statistic g h (reward_continuous u) (reward_homogeneous u)

def profile (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A : ∀ i, T i → Y → ℝ)
    (R : Measure α) (Z : α → Y → ℝ) (s : Channel.Menu I) :=
  evaluate p M A R Z (reward s.utility)

include g h in
/-- The whole Le Cam limit profile. Use `ValueLimit.deficiency`
for directed comparison across different baselines, observation
alphabets and latent laws. -/
theorem values : Channel.ValueLimit (experiment D N) atTop (profile p M A R Z) :=
  fun s => optimum g h s.utility

/-! ## Information under a fixed prior -/

def entropyMass (v : I → ℝ) := (∑ i, negMulLog (v i)) - negMulLog (∑ i, v i)

def uncertainty (prior : ProbDist I ℝ) (v : I → ℝ) := entropyMass (fun i => prior i * v i)

omit [Nonempty I] in
theorem entropyMass_scale (c : ℝ) (v : I → ℝ) :
    entropyMass (c • v) = c * entropyMass v := by
  simp only [entropyMass, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    negMulLog_mul c, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

omit [Nonempty I] in
theorem uncertainty_scale (prior : ProbDist I ℝ) : Homogeneous (uncertainty prior) := by
  intro c hc v hv
  unfold uncertainty
  rw [← entropyMass_scale]
  exact congrArg entropyMass (funext fun i => mul_left_comm (prior i) c (v i))

omit [Nonempty I] in
theorem uncertainty_sum {W : Type*} [Fintype W] (K : Channel I W ℝ) (prior : ProbDist I ℝ) :
    condEntropy prior K = ∑ w, uncertainty prior (fun i => K i w) := by
  unfold condEntropy uncertainty entropyMass
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [negMulLog_eq_neg]
  rw [sub_neg_eq_add, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : prior i * K i w = 0
  · simp [he]
  rw [log_div he (joint_absCont_marginal prior K i w he), Channel.marginal_apply]
  ring

def informationLimit (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A : ∀ i, T i → Y → ℝ)
    (R : Measure α) (Z : α → Y → ℝ) (prior : ProbDist I ℝ) :=
  entropy prior - evaluate p M A R Z (uncertainty prior)

include g h in
/-- Shannon information in nats, allowing arbitrary prior zeros. -/
theorem information_limit (prior : ProbDist I ℝ) :
    Tendsto (fun n => mutualInfo prior (experiment D N n)) atTop
      (𝓝 (informationLimit p M A R Z prior)) := by
  have hc : Continuous (uncertainty prior) := by unfold uncertainty entropyMass; fun_prop
  simp only [mutualInfo, uncertainty_sum]
  exact (statistic g h hc (uncertainty_scale prior)).const_sub (entropy prior)

/-! ## Testing against any other row -/

def binary (D : ∀ i, ℕ → Source (P i) Y) (N : ℕ → ℕ) (i j : I) (n : ℕ) :
    Channel Bool (Fin (N n) → Y) ℝ :=
  ⟨fun b => experiment D N n (if b then j else i)⟩

def riskCurve (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A : ∀ i, T i → Y → ℝ)
    (R : Measure α) (Z : α → Y → ℝ) (i j : I) (t : ℝ) :=
  evaluate p M A R Z (fun v => min (v i * t) (v j * (1-t)))

omit [Fintype I] in
include g h in
/-- Entire binary risk curve, including unequal prior odds. -/
theorem risks [Finite I] (i j : I) :
    Channel.TwoState.RiskLimit (binary D N i j) atTop (riskCurve p M A R Z i j) := by
  intro t _
  have hh : Homogeneous (fun v : I → ℝ => min (v i * t) (v j * (1-t))) := by
    intro c hc v _
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_min_of_nonneg _ _ hc]
  exact statistic g h (by fun_prop) hh

omit [Fintype I] in
include g h in
theorem variation [Finite I] (i j : I) :
    Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n)) atTop
      (𝓝 (1/2 * evaluate p M A R Z (fun v => |v i - v j|))) := by
  have hh : Homogeneous (fun v : I → ℝ => |v i - v j|) := by
    intro c hc v _
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hc]
  exact (statistic g h (by fun_prop) hh).const_mul _

omit [Fintype I] in
include g h in
theorem variation_zero_iff [Finite I] (i j : I) :
    Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n)) atTop
        (𝓝 0) ↔
      (mixture p (M i) (A i) ∘ Z) =ᵐ[R] mixture p (M j) (A j) ∘ Z := by
  have hi : Integrable (fun x => |mixture p (M i) (A i) (Z x) -
      mixture p (M j) (A j) (Z x)|) R :=
    (((h i).integrable g).sub ((h j).integrable g)).abs
  have he := variation g h i j
  rw [show (Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n))
      atTop (𝓝 0)) ↔ 1/2 * evaluate p M A R Z (fun v => |v i - v j|) = 0 from
    ⟨tendsto_nhds_unique he, fun eq => eq ▸ he⟩, mul_eq_zero, or_iff_right (by norm_num :
      (1 : ℝ)/2 ≠ 0)]
  dsimp only [evaluate, densities]
  rw [integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => abs_nonneg _) hi]
  simp only [EventuallyEq, Pi.zero_apply, abs_eq_zero, sub_eq_zero, comp_apply]

omit [Fintype I] in
include g h in
theorem overlap_limit [Finite I] (i j : I) :
    Tendsto (fun n => 1 - tvDist (observations (D i) N n) (observations (D j) N n))
      atTop (𝓝 (evaluate p M A R Z (fun v => min (v i) (v j)))) := by
  have hh : Homogeneous (fun v : I → ℝ => min (v i) (v j)) := by
    intro c hc v _
    exact (mul_min_of_nonneg _ _ hc).symm
  refine (statistic g h (by fun_prop) hh).congr fun n => ?_
  exact sum_min_eq_one_sub_tvDist _ _

omit [Fintype I] [Nonempty I] in
include g h in
/-- At finite local scale no two alternatives separate completely. -/
theorem overlap_pos (i j : I) : 0 < evaluate p M A R Z (fun v => min (v i) (v j)) := by
  have hp (x) : 0 < min (mixture p (M i) (A i) (Z x)) (mixture p (M j) (A j) (Z x)) :=
    lt_min (mixture_pos _ (h i).limit.aemeasurable_limit _)
      (mixture_pos _ (h j).limit.aemeasurable_limit _)
  have hi := ((h i).integrable g).inf ((h j).integrable g)
  refine (integral_nonneg fun x => (hp x).le).lt_of_ne fun hz => ?_
  have he := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => (hp x).le) hi).mp hz.symm
  obtain ⟨x, hx⟩ := he.exists
  exact (hp x).ne' hx

end Rati.SLT.Phase.Panel.Local
