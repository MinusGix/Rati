/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Signal
import SLT.VolumeScaling.LFoldProduct

/-!
# Singular local models with a stochastic likelihood

On the cube in dimension `d + 2`, put `t(w) = ∏ wᵢ`. Use the signal
`t(w)^(k+1)` and prior density `t(w)^(2r)`. The reference set is the
union of all coordinate hyperplanes. Even the first derivative of each
observed log likelihood vanishes at their crossing. The singularity
type is `((r+1 / 2)/(k+1), d+2)`, independently of the loss offset.

Here we verify every geometric and statistical hypothesis, including
genuine sample dependence of the free energy. The applications of global
resolution live in the optional `RatiSLTExamples.PhaseTransition` target.
-/

noncomputable section

namespace Rati.SLT.NormalCrossing

open Phase Signal Filter MeasureTheory Real Set SingularLearningTheory
open scoped ENNReal

/-- Number of coordinates beyond the first two, signal power minus
one, and half the prior vanishing order in the product coordinate. -/
structure Shape where
  d : ℕ
  k : ℕ
  r : ℕ

def cube (d : ℕ) := univ.pi fun _ : Fin (d + 2) => Icc (-1 : ℝ) 1

def product (d : ℕ) (w : Fin (d + 2) → ℝ) := ∏ i, w i

private theorem proj {d : ℕ} (i : Fin d) (w : Fin d → ℝ) :
    AnalyticAt ℝ (fun x : Fin d → ℝ => x i) w :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).analyticAt w

theorem geometry (d : ℕ) : Geometry (product d) (cube d) 0 where
  analytic w _ := Finset.analyticAt_fun_prod _ fun i _ => proj i w
  nontrivial := ⟨fun _ => 1, by simp [product]⟩
  bounded w hw := by
    rw [product, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => abs_le.mpr (hw i trivial)
  compact := isCompact_univ_pi fun _ => isCompact_Icc
  semi := by
    refine ⟨univ, d + 2, fun i w => 1 - w i ^ 2, isOpen_univ, subset_univ _,
      fun i w _ => analyticAt_const.sub ((proj i w).fun_pow 2), ?_⟩
    intro w _
    simp only [cube, Set.mem_pi, mem_univ, forall_true_left, mem_Icc, sub_nonneg,
      sq_le_one_iff_abs_le_one, abs_le]
  mem := fun _ _ => ⟨neg_nonpos.mpr zero_le_one, zero_le_one⟩
  zero := Finset.prod_eq_zero (Finset.mem_univ 0) rfl

/-- The vendored exact sublevel asymptotic fixes both exponents. -/
theorem volume_law (d : ℕ) :
    HasLLCExponentsOn volume (cube d) (fun w => product d w ^ 2)
      (1 / 2) ((d + 2 : ℕ) : ℝ) := by
  simpa only [cube, product, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc,
    one_add_one_eq_two] using
    (hasLLCOn_prod_sq (d + 1)).hasLLCExponentsOn (by positivity)

/-- At least two factors vanish at the reference point. -/
theorem product_derivative (d : ℕ) :
    HasFDerivAt (product d) (0 : (Fin (d + 2) → ℝ) →L[ℝ] ℝ) 0 := by
  let head (v : Fin (d + 2) → ℝ) := v 0
  let tail (v : Fin (d + 2) → ℝ) := ∏ i : Fin (d + 1), v i.succ
  have hh : AnalyticAt ℝ head 0 := proj _ _
  have ht : AnalyticAt ℝ tail 0 := Finset.analyticAt_fun_prod _ fun i _ => proj i.succ _
  have h := hh.differentiableAt.hasFDerivAt.mul ht.differentiableAt.hasFDerivAt
  have ht₀ : tail 0 = 0 := Finset.prod_eq_zero (Finset.mem_univ 0) rfl
  rw [show product d = head * tail from funext fun w => Fin.prod_univ_succ w]
  simpa only [ht₀, show head 0 = 0 from rfl, zero_smul, add_zero] using h

namespace Shape

variable (s : Shape)

def model : Model :=
  (geometry s.d).model (m := s.d + 2) (volume_law s.d) (by norm_num) s.k s.r

def lam := (1 / 2 + (s.r : ℝ)) / (s.k + 1 : ℝ)

theorem lam_pos : 0 < s.lam := by unfold lam; positivity

theorem exponents (c : ℝ) :
    HasLLCExponentsOn (priorMeasure s.model.φ univ) (cube s.d)
      (excessLoss q (p s.model.u c) 0) s.lam ((s.d + 2 : ℕ) : ℝ) :=
  (s.model.basin c).exponents

theorem singularity (c : ℝ) :
    IsSingularityType (excessLoss q (p s.model.u c) 0)
      s.model.φ (cube s.d) s.lam (s.d + 2) :=
  (s.model.basin c).singularityType

/-- The minimum is attained on the entire coordinate arrangement,
including all intersections of distinct hyperplanes. -/
theorem zero_iff (c : ℝ) {w : Fin (s.d + 2) → ℝ} (hw : w ∈ cube s.d) :
    excessLoss q (p s.model.u c) 0 w = 0 ↔ ∃ i, w i = 0 := by
  have h : excessLoss q (p s.model.u c) s.model.w₀ w = 0 ↔ s.model.u w = 0 := by
    have h₁ := lower s.model.geometry.zero (s.model.geometry.subset hw) c
    have h₂ := upper s.model.geometry.zero (s.model.geometry.bounded w hw) c
    constructor
    · intro he
      rw [he, mul_zero] at h₁
      exact sq_eq_zero_iff.mp (le_antisymm h₁ (sq_nonneg _))
    · intro he
      rw [he, zero_pow (by decide)] at h₁ h₂
      linarith
  refine h.trans ?_
  change (∏ i, w i) ^ (s.k + 1) = 0 ↔ _
  simp [Finset.prod_eq_zero_iff]

/-- Every on-support score vector vanishes, so the Fisher information
at the crossing is identically zero. -/
theorem log_derivative (c : ℝ) (b : Bool) :
    HasFDerivAt (fun w => log (p s.model.u c w (true, b)))
      (0 : (Fin (s.d + 2) → ℝ) →L[ℝ] ℝ) 0 := by
  have hu : HasFDerivAt (𝕜 := ℝ) s.model.u 0 0 := by
    have hu := (product_derivative s.d).pow (s.k + 1)
    simp only [smul_zero] at hu
    exact hu
  have hp : HasFDerivAt (𝕜 := ℝ)
      (fun w => p s.model.u c w (true, b)) 0 0 := by
    have hh : HasFDerivAt (𝕜 := ℝ)
        (fun w => if b then s.model.u w / 2 else -(s.model.u w / 2)) 0 0 := by
      cases b
      · have h := (hu.mul_const (2 : ℝ)⁻¹).neg
        simp only [Bool.false_eq_true, ite_false, div_eq_mul_inv, smul_zero, neg_zero] at h ⊢
        exact h
      · simpa [div_eq_mul_inv] using hu.mul_const (2 : ℝ)⁻¹
    simpa [p, div_eq_mul_inv] using (((hh.const_add 1).mul_const (2 : ℝ)⁻¹).const_mul (exp (-c)))
  have hd := hp.log (pos (s.model.geometry.subset s.model.geometry.mem) c b).ne'
  simp only [smul_zero] at hd
  exact hd

end Shape

/-! ## Empirical randomness -/

/-- Every finite bit pattern has positive probability. Thus, for a
statistic depending on the first `n` bits, almost sure constancy implies
pointwise constancy. -/
private theorem all_prefixes (n : ℕ) (ω : ℕ → Bool) {p : (ℕ → Bool) → Prop}
    (hp : ∀ᵐ v ∂P, p v) : ∃ v, (∀ i ∈ Finset.range n, v i = ω i) ∧ p v := by
  let s := (↑(Finset.range n) : Set ℕ).pi (fun i => {ω i})
  have hs : P s ≠ 0 := by
    unfold s P
    rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    cases ω i <;> norm_num [fair]
  obtain ⟨v, hv, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hs (ae_restrict_of_ae hp)
  exact ⟨v, fun i hi => hv i hi, h⟩

/-- Regularity and positivity on every bit stream for any of the
analytic signal models. Every finite prefix has positive probability. -/
theorem regular_prefix (M : Model) (c β : ℝ) (n : ℕ) (ω : ℕ → Bool) :
    IntegrableOn (integrand (p M.u c) M.φ β sample n ω) M.W ∧
    0 < evidence (p M.u c) M.W M.φ β sample n ω ∧
    ∀ a : ℝ, (∀ᵐ v ∂P, freeEnergy (p M.u c) M.W M.φ β sample n v = a) →
      evidence (p M.u c) M.W M.φ β sample n ω = exp (-a) := by
  have hc (v : ℕ → Bool) (hv : ∀ i ∈ Finset.range n, v i = ω i) :
      integrand (p M.u c) M.φ β sample n v = integrand (p M.u c) M.φ β sample n ω := by
    funext w
    have he : empiricalNegativeLogLikelihood (p M.u c) sample n v w =
        empiricalNegativeLogLikelihood (p M.u c) sample n ω w := by
      unfold empiricalNegativeLogLikelihood
      congr 2
      exact Finset.sum_congr rfl fun i hi => by rw [sample, sample, hv i hi]
    simp only [integrand, he]
  have hr : ∀ᵐ v ∂P, IntegrableOn (integrand (p M.u c) M.φ β sample n v) M.W ∧
      0 < ∫ w in M.W, integrand (p M.u c) M.φ β sample n v w :=
    (ae_regular (M.basin c).standing M.prior (M.basin c).zeroSet iid n).mono fun _ h => h β
  obtain ⟨v, hv, hv'⟩ := all_prefixes n ω hr
  rw [hc v hv] at hv'
  refine ⟨hv'.1, hv'.2, fun a ha => ?_⟩
  obtain ⟨y, hy, hy'⟩ := all_prefixes n ω ha
  change -log (∫ w in M.W, integrand (p M.u c) M.φ β sample n y w) = a at hy'
  rw [hc y hy] at hy'
  rw [← hy', neg_neg, exp_log hv'.2]
  rfl

/-- Compare two last successes, two last failures, and a split. The
first `n` observations are the same in all three data sets. -/
private def pair (n : ℕ) (b b' : Bool) (i : ℕ) : Bool :=
  if i = n then b else if i = n + 1 then b' else true

private def exponent (M : Model) (c β : ℝ) (n : ℕ) (w : Fin M.d → ℝ) (b b' : Bool) :=
  -(((n + 2 : ℕ) : ℝ) * β *
    empiricalNegativeLogLikelihood (p M.u c) sample (n + 2) (pair n b b') w)

private theorem exponent_eq (M : Model) (c β : ℝ) (n : ℕ) (w : Fin M.d → ℝ) (b b' : Bool) :
    exponent M c β n w b b' =
      β * (n * log (p M.u c w (true, true)) + log (p M.u c w (true, b)) +
        log (p M.u c w (true, b'))) := by
  have hs : ∑ i ∈ Finset.range n, log (p M.u c w (sample i (pair n b b'))) =
      n * log (p M.u c w (true, true)) := by
    conv_rhs => rw [← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.mem_range.mp hi
    simp [sample, pair, h.ne, (show i ≠ n + 1 by omega)]
  rw [exponent, empiricalNegativeLogLikelihood, Finset.sum_range_succ, Finset.sum_range_succ, hs]
  simp only [sample, pair, ite_true, Nat.succ_ne_self, ite_false]
  field_simp

private theorem exp_midpoint (x y z : ℝ) (he : z = 1 / 2 * x + 1 / 2 * y) (a : ℝ) (ha : 0 ≤ a) :
    exp z * a ≤ 1 / 2 * (exp x * a) + 1 / 2 * (exp y * a) ∧
    (exp z * a = 1 / 2 * (exp x * a) + 1 / 2 * (exp y * a) → x = y ∨ a = 0) := by
  rw [he, ← mul_assoc, ← mul_assoc, ← add_mul]
  have hh := (show (0 : ℝ) < 1 / 2 by norm_num)
  have hs := (show (1 : ℝ)/2 + 1 / 2 = 1 by norm_num)
  refine ⟨mul_le_mul_of_nonneg_right
    (convexOn_exp.2 (mem_univ x) (mem_univ y) hh.le hh.le hs) ha, fun h => ?_⟩
  by_contra! hne
  exact (mul_lt_mul_of_pos_right
    (strictConvexOn_exp.2 (mem_univ x) (mem_univ y) hne.1 hh hh hs)
    (lt_of_le_of_ne ha (Ne.symm hne.2))).ne h

private theorem signal_zero_of_constant (M : Model) (c : ℝ) {β : ℝ} (hβ : 0 < β)
    (n : ℕ) {a : ℝ}
    (ha : ∀ᵐ ω ∂P, freeEnergy (p M.u c) M.W M.φ β sample (n + 2) ω = a) :
    ∀ᵐ w ∂volume.restrict M.W, M.u w = 0 ∨ M.φ w = 0 := by
  let g (b b' : Bool) := integrand (p M.u c) M.φ β sample (n + 2) (pair n b b')
  let μ := volume.restrict M.W
  have hi (b b' : Bool) : Integrable (g b b') μ :=
    (regular_prefix M c β (n + 2) (pair n b b')).1
  have he (b b' : Bool) : ∫ w, g b b' w ∂μ = exp (-a) :=
    (regular_prefix M c β (n + 2) (pair n b b')).2.2 a ha
  let h (w : Fin M.d → ℝ) := 1 / 2 * g true true w + 1 / 2 * g false false w
  let f (w : Fin M.d → ℝ) := exponent M c β n w
  have hp (w) (hw : w ∈ M.W) : g true false w ≤ h w ∧
      (g true false w = h w → f w true true = f w false false ∨ M.φ w = 0) := by
    have heq : f w true false = 1 / 2 * f w true true + 1 / 2 * f w false false := by
      simp only [f, exponent_eq]
      ring
    exact exp_midpoint _ _ _ heq _ (M.prior.nonneg hw)
  have hh₁ := (hi true true).const_mul (1 / 2)
  have hh₂ := (hi false false).const_mul (1 / 2)
  have hh : Integrable h μ := hh₁.add hh₂
  have hle : g true false ≤ᵐ[μ] h :=
    (ae_restrict_mem M.geometry.compact.measurableSet).mono fun w hw => (hp w hw).1
  have hae : g true false =ᵐ[μ] h := by
    apply (integral_eq_iff_of_ae_le (hi true false) hh hle).mp
    unfold h
    rw [integral_add hh₁ hh₂, integral_const_mul, integral_const_mul, he, he, he]
    ring
  filter_upwards [hae, ae_restrict_mem M.geometry.compact.measurableSet] with w hw hm
  refine ((hp w hm).2 hw).imp_left fun hl => ?_
  simp only [f, exponent_eq, mul_right_inj' hβ.ne'] at hl
  have heq : log (p M.u c w (true, true)) = log (p M.u c w (true, false)) := by linarith
  have hh' : p M.u c w (true, true) = p M.u c w (true, false) :=
    log_injOn_pos (pos (M.geometry.subset hm) c true)
    (pos (M.geometry.subset hm) c false) heq
  simp only [p, ite_true, Bool.false_eq_true, ite_false,
    mul_right_inj' (exp_ne_zero (-c))] at hh'
  linarith

/-- For every positive temperature and every sample size at least two,
the empirical free energy is not almost surely constant. This includes
the sign-symmetric case where a single observation cannot change the
evidence. -/
theorem Shape.stochastic (s : Shape) (c : ℝ) {β : ℝ} (hβ : 0 < β)
    {n : ℕ} (hn : 2 ≤ n) (a : ℝ) :
    ¬ ∀ᵐ ω ∂P, freeEnergy (p s.model.u c) s.model.W s.model.φ β sample n ω = a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro ha
  have hz := signal_zero_of_constant s.model c hβ n ha
  let t := {s with r := s.r + 1}
  have hp := (regular_prefix t.model c β 0 (fun _ => true)).2.1
  have hzero : integrand (p t.model.u c) t.model.φ β sample 0 (fun _ => true) =ᵐ[
      volume.restrict s.model.W] 0 := by
    filter_upwards [hz] with w hw
    have hw' : t.model.φ w = 0 := by
      change (product s.d w ^ 2) ^ (s.r + 1) = 0
      rw [pow_succ]
      rcases hw with h | h
      · have he : product s.d w = 0 := by
          by_contra hn
          exact pow_ne_zero (s.k + 1) hn h
        simp [he]
      · exact mul_eq_zero_of_left h _
    change integrand (p t.model.u c) t.model.φ β sample 0 (fun _ => true) w = 0
    simp only [integrand, hw', mul_zero]
  exact hp.ne' ((integral_congr_ae hzero).trans (integral_zero _ _))

end Rati.SLT.NormalCrossing
