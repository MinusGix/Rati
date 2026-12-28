/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FeatureControl
import RatiSLT.LogBounds

/-! # Logarithmic bounds for empirical evidence and decisions

The loss has a simultaneous relative fluctuation bound D. For any a > 0
and b > 1/4, the log evidence error lies between -β a D and β b D up to
additive constants. The lower error can be made arbitrarily cheap because
a steeper population loss still has the same Laplace exponents.
-/

noncomputable section
namespace Rati.SLT
open SingularLearningTheory MeasureTheory Filter
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} {S : Set W} {μ : Measure W} {K g : W → ℝ}
  {D : ℕ → Ω → ℝ} {L : ℕ → Ω → W → ℝ} {l m l' m' a b β p q : ℝ}

theorem relative_young {x y D : ℝ} (h : x ^ 2 ≤ D * y)
    (hD : 0 ≤ D) (hy : 0 ≤ y) (ha : 0 < a) : |x| ≤ a * D + y / (4 * a) := by
  have he : 4 * (a * D) * (y / (4 * a)) = D * y := by field_simp
  rw [← sq_le_sq₀ (abs_nonneg x) (by positivity), sq_abs]
  nlinarith [sq_nonneg (a * D - y / (4 * a))]

theorem relative_likelihood {t D L K : ℝ} (h : (t * L - t * K) ^ 2 ≤ D * (t * K))
    (hD : 0 ≤ D) (hk : 0 ≤ t * K) (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(β * a * D) - t * (β * (1 + 1 / (4 * a)) * K)) ≤ Real.exp (-(β * t * L)) ∧
    Real.exp (-(β * t * L)) ≤ Real.exp (β * b * D - t * (β * (1 - 1 / (4 * b)) * K)) := by
  rw [Real.exp_le_exp, Real.exp_le_exp]
  constructor
  · have hu := (abs_le.mp (relative_young h hD hk ha)).2
    simp only [div_eq_mul_inv] at hu ⊢
    linarith only [mul_le_mul_of_nonneg_left hu hβ.le]
  · have hl := (abs_le.mp (relative_young h hD hk hb)).1
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [mul_le_mul_of_nonneg_left hl hβ.le]

theorem measurable_section {F : Ω → W → ℝ} (hF : Measurable (Function.uncurry F))
    (ω : Ω) : Measurable (F ω) :=
  hF.comp (measurable_const.prodMk measurable_id)

theorem measurable_evidence {F : Ω → W → ℝ} (hμ : μ S ≠ ⊤)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun ω => ∫ w in S, F ω w ∂μ) := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  exact (hF.stronglyMeasurable.integral_prod_right (ν := μ.restrict S)).measurable

theorem measurable_posteriorMean {F : Ω → W → ℝ} (hμ : μ S ≠ ⊤)
    (hg : Measurable g) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun ω => posteriorMean μ S g (F ω)) :=
  (measurable_evidence (F := fun ω w => g w * F ω w) hμ
    ((hg.comp measurable_snd).mul hF)).div (measurable_evidence hμ hF)

/-- The coefficient of D on the lower side can be any positive number
times β. On the upper side it can approach β/4 from above. -/
theorem empiricalEvidence_bounds (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hf : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hL : ∀ n, Measurable (Function.uncurry (L n)))
    (hβ : 0 < β) (ha : 0 < a) (hb : 1 / 4 < b)
    (hd : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 ≤ D n ω ∧
      ∀ w ∈ S, (n * L n ω w - n * K w) ^ 2 ≤ D n ω * (n * K w)) :
    HasLogBounds P (fun n ω => laplaceIntegral μ S (L n ω) (β * n))
      (fun n => laplaceScale l m n) D (β * a) (β * b) := by
  have hb' : 0 < b := by linarith
  have hc : 0 < 1 - 1 / (4 * b) := by
    rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 4 * b)]
    linarith
  obtain ⟨A, hA, B, hB, hbnd⟩ := uniform_integral_bounds_explicit h hS hf hK h₀
    (mul_pos hβ hc) (mul_pos hβ (show 0 < 1 + 1 / (4 * a) by positivity))
  have ht : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ) :=
    (eventually_ge_atTop (2 : ℕ)).mono fun _ hn => by exact_mod_cast hn
  refine logBounds_of_comparison ?_ ?_ hA hB ?_
  · exact ht.mono fun n hn => laplaceScale_pos (by linarith)
  · refine Eventually.of_forall fun n =>
      (measurable_evidence (F := fun ω w => Real.exp (-(β * n * L n ω w))) hf ?_).aemeasurable
    exact Real.measurable_exp.comp (measurable_const.mul (hL n)).neg
  · filter_upwards [ht, hd] with n hn hdn
    filter_upwards [hdn] with ω hω
    refine hbnd _ _ n hn _ ?_ ?_
    · have := measurable_section (hL n) ω
      fun_prop
    · exact fun w hw => relative_likelihood (hω.2 w hw) hω.1
        (mul_nonneg (Nat.cast_nonneg _) (h₀ w hw)) hβ ha hb'

theorem HasExpFluctuations.evidence_inverse (hf : HasExpFluctuations P S K L p)
    (h : HasLLCExponentsOn μ S K l m) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hL : ∀ n, Measurable (Function.uncurry (L n))) (hβ : 0 < β) (hq : 0 < q) :
    BoundedExpMoment P (fun n ω => Real.log (laplaceScale l m n) -
      Real.log (laplaceIntegral μ S (L n ω) (β * n))) q := by
  obtain ⟨D, hd, he⟩ := hf
  have hp := hd.pos
  exact (empiricalEvidence_bounds h hS hμ hK h₀ hL hβ (a := p / (q * β))
    (by positivity) (b := 1) (by norm_num) he).inverse hd hq (by field_simp)

/-- Log error for the relative evidence. The condition on q is
sufficient and does not assert optimality of the available radius p. -/
theorem HasExpFluctuations.evidence (hf : HasExpFluctuations P S K L p)
    (h : HasLLCExponentsOn μ S K l m) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hL : ∀ n, Measurable (Function.uncurry (L n)))
    (hβ : 0 < β) (hq : 0 < q) (hs : q * β < 4 * p) :
    HasLogMomentRate P (fun n ω => laplaceIntegral μ S (L n ω) (β * n))
      (fun n => laplaceScale l m n) q := by
  obtain ⟨D, hd, he⟩ := hf
  have hp := hd.pos
  have hb : 1 / 4 < p / (q * β) := by
    rw [lt_div_iff₀ (by positivity : 0 < q * β)]
    linarith
  exact (empiricalEvidence_bounds h hS hμ hK h₀ hL hβ (by positivity) hb he).moment
    hd hq (by field_simp)

/-- Temperature and the admissible log moment trade off through their
product. Use q = 1 to control the dataset average directly. -/
theorem HasExpFluctuations.cost (hf : HasExpFluctuations P S K L p)
    (h : HasLLCExponentsOn μ S K l m) (h' : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hμ : μ S ≠ ⊤)
    (hμ' : weightedPrior μ g S ≠ ⊤) (hL : ∀ n, Measurable (Function.uncurry (L n)))
    (hβ : 0 < β) (hq : 0 < q) (hs : q * β < 4 * p) :
    HasLogMomentRate P (fun n ω => gibbsCost μ S g (L n ω) (β * n))
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) q := by
  obtain ⟨D, hd, he⟩ := hf
  let a := (p / (q * β) - 1 / 4) / 2
  let b := a + 1 / 4
  have ha : 0 < a := by
    unfold a
    apply half_pos
    rw [sub_pos, lt_div_iff₀ (by positivity : 0 < q * β)]
    linarith
  have hb : 1 / 4 < b := by unfold b; linarith
  have hr := (empiricalEvidence_bounds h' hS hμ' hK h₀ hL hβ ha hb he).div
    (empiricalEvidence_bounds h hS hμ hK h₀ hL hβ ha hb he)
  rw [add_comm (β * b) (β * a)] at hr
  have heq : q * (β * a + β * b) = p := by
    unfold b a
    field_simp
    ring
  refine (hr.moment hd hq heq).congr ?_ ?_
  · exact Eventually.of_forall fun n => ae_of_all _ fun ω =>
      (gibbsCost_eq_ratio hS hg hg₀ (L n ω) (β * n)).symm
  · filter_upwards [eventually_gt_atTop (1 : ℕ)] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
    simp only [laplaceScale]
    rw [mul_div_mul_comm, ← Real.rpow_sub (by linarith : 0 < (n : ℝ)),
      ← Real.rpow_sub (Real.log_pos hn')]
    ring_nf

end Rati.SLT
