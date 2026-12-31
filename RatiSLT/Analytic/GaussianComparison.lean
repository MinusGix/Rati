/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.SquareLaw

/-!
# Testing short intervals in the reference walk by Gaussian replacement

To decide the equality case of an iterated-logarithm threshold, we
need a quantitative lower bound in a moving interval. A cubic spline
admits a global quadratic approximation with a uniform cubic error.
Replacing one observation at a time gives a comparison with a Gaussian
walk, with explicit error and no density or lattice hypotheses.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {f h : X → ℝ} {n : ℕ} {a b c ε : ℝ}


namespace Spline

private def cube (x : ℝ) := max x 0 ^ 3

private def diff (g : ℝ → ℝ) (x : ℝ) := g x - g (x-1)

/-- Cardinal cubic spline, with the normalization factor 1/6 removed. -/
def bump := diff (diff (diff (diff cube)))

theorem continuous : Continuous bump := by
  unfold bump diff cube
  fun_prop

private theorem formula (x : ℝ) :
    bump x = cube x - 4 * cube (x-1) + 6 * cube (x-2) - 4 * cube (x-3) + cube (x-4) := by
  unfold bump diff
  ring_nf

private theorem right (x : ℝ) (hx : 0 ≤ x) : cube x = x ^ 3 := by
  rw [cube, max_eq_left hx]

private theorem left (x : ℝ) (hx : x ≤ 0) : cube x = 0 := by
  rw [cube, max_eq_right hx, zero_pow (by decide)]

theorem outside {x : ℝ} (hx : x ≤ 0 ∨ 4 ≤ x) : bump x = 0 := by
  rw [formula]
  rcases hx with hx | hx
  · rw [left x hx, left (x-1) (by linarith), left (x-2) (by linarith),
      left (x-3) (by linarith), left (x-4) (by linarith)]
    ring
  rw [right x (by linarith), right (x-1) (by linarith), right (x-2) (by linarith),
    right (x-3) (by linarith), right (x-4) (by linarith)]
  ring

private theorem reflect (x : ℝ) : bump (4-x) = bump x := by
  have h (t : ℝ) : cube (-t) = cube t - t^3 := by
    rcases le_total t 0 with ht|ht
    · rw [left t ht, right (-t) (by linarith)]
      ring
    rw [right t ht, left (-t) (by linarith)]
    ring
  rw [formula, formula, show 4-x-4 = -x by ring,
    show 4-x-3 = -(x-1) by ring, show 4-x-2 = -(x-2) by ring,
    show 4-x-1 = -(x-3) by ring, show 4-x = -(x-4) by ring]
  simp only [h]
  ring

theorem middle {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 2) : 1 ≤ bump x ∧ bump x ≤ 8 := by
  rw [formula, right x (by linarith), right (x-1) (by linarith),
    left (x-2) (by linarith), left (x-3) (by linarith), left (x-4) (by linarith)]
  constructor
  · linarith only [hx, mul_nonneg (sq_nonneg (x-1)) (sub_nonneg.mpr hx')]
  linarith only [pow_nonneg (sub_nonneg.mpr hx) 3, pow_le_pow_left₀
    (show 0 ≤ x by linarith) hx' 3]

theorem bounds (x : ℝ) : 0 ≤ bump x ∧ bump x ≤ 8 := by
  have h (t : ℝ) (ht : t ≤ 2) : 0 ≤ bump t ∧ bump t ≤ 8 := by
    rcases le_total 1 t with ht'|ht'
    · exact ⟨zero_le_one.trans (middle ht' ht).1, (middle ht' ht).2⟩
    rw [formula, left (t-1) (by linarith), left (t-2) (by linarith),
      left (t-3) (by linarith), left (t-4) (by linarith)]
    have hp := le_max_right t (0:ℝ)
    have he := pow_le_pow_left₀ hp (max_le ht' zero_le_one) 3
    unfold cube
    constructor <;> linarith [pow_nonneg hp 3]
  rcases le_total x 2 with hx | hx
  · exact h x hx
  rw [← reflect]
  exact h _ (by linarith)

private def Smooth (g : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ x, ∃ l r : ℝ, ∀ y, |g (x+y) - (g x + l*y + r*y^2)| ≤ K * |y|^3

private theorem cubic : Smooth cube 1 := by
  intro x
  by_cases hx : x ≤ 0
  · refine ⟨0, 0, fun y => ?_⟩
    rw [left _ hx]
    simp only [zero_mul, add_zero, sub_zero, one_mul, cube, abs_pow,
      abs_of_nonneg (le_max_right (x+y) (0:ℝ))]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith [le_abs_self y])
      (abs_nonneg _)) _
  have h : 0 ≤ x := (not_le.mp hx).le
  refine ⟨3*x^2, 3*x, fun y => ?_⟩
  rw [right x h, one_mul, show x^3 + 3*x^2*y + 3*x*y^2 = (x+y)^3-y^3 by ring]
  rcases le_total 0 (x+y) with hy|hy
  · rw [right _ hy, sub_sub_cancel, abs_pow]
  rw [left _ hy, abs_of_nonpos (show y ≤ 0 by linarith), abs_le]
  have ha : y ^ 3 ≤ (x+y)^3 := (Odd.pow_le_pow (by decide : Odd 3)).mpr (by linarith)
  have hb : (x+y)^3 ≤ 0 := by exact Odd.pow_nonpos (by decide : Odd 3) hy
  constructor <;> linarith

private theorem step {g : ℝ → ℝ} {K : ℝ} (h : Smooth g K) : Smooth (diff g) (2*K) := by
  intro x
  obtain ⟨l, r, he⟩ := h x
  obtain ⟨l', r', he'⟩ := h (x-1)
  refine ⟨l-l', r-r', fun y => ?_⟩
  unfold diff
  rw [show x+y-1 = x-1+y by ring, abs_le]
  constructor <;> linarith only [abs_le.mp (he y), abs_le.mp (he' y)]

theorem quadratic (x : ℝ) :
    ∃ l r : ℝ, ∀ y, |bump (x + y) - (bump x + l * y + r * y ^ 2)| ≤ 16 * |y| ^ 3 := by
  have h : Smooth bump 16 := by
    simpa only [bump, show (2:ℝ)*(2*(2*(2*1))) = 16 by norm_num] using
      step (step (step (step cubic)))
  exact h x

end Spline

open Spline

theorem total_indep (q : Measure X) [IsProbabilityMeasure q] (hf : Measurable f) (n : ℕ) :
    IndepFun (total f n) (f ∘ obs n) (law q) := by
  have he : total f n = ∑ i ∈ Finset.range n, f ∘ obs i := by
    ext z
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact ((iid q).indep.comp (fun _ => f) (fun _ => hf)).indepFun_sum_range_succ
    (fun i => hf.comp ((iid q).measurePreserving i).measurable) n

omit [MeasurableSpace X] in
theorem total_succ (f : X → ℝ) (n : ℕ) :
    total f (n+1) = total f n + f ∘ obs n := by
  ext z
  rw [total, Finset.sum_range_succ]
  rfl

theorem gaussian_walk (n : ℕ) :
    HasLaw (total id n) (gaussianReal 0 n) (law (gaussianReal 0 1)) := by
  let p := gaussianReal 0 1
  induction n with
  | zero =>
    refine ⟨(measurable_total measurable_id _).aemeasurable, ?_⟩
    rw [show total id 0 = fun _ : ℕ → ℝ => (0:ℝ) by ext; simp [total]]
    simp [gaussianReal_zero_var]
  | succ n ih =>
    have ho : HasLaw (id ∘ obs n) p (law p) :=
      ⟨((iid p).measurePreserving n).measurable.aemeasurable,
        ((iid p).measurePreserving n).map_eq⟩
    refine ⟨(measurable_total measurable_id _).aemeasurable, ?_⟩
    rw [total_succ, gaussianReal_add_gaussianReal_of_indepFun
      (total_indep p measurable_id n) ih ho, zero_add, Nat.cast_succ]

namespace Spline

variable {Y : Type*} [MeasurableSpace Y] {p : Measure Y} [IsProbabilityMeasure p]
  {g : Y → ℝ}

theorem integrable (p : Measure Y) [IsFiniteMeasure p] (hg : Measurable g) :
    Integrable (fun y => bump (g y)) p :=
  Integrable.of_bound (continuous.measurable.comp hg).aestronglyMeasurable 8
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (bounds _).1]
      exact (bounds _).2)

def third (q : Measure X) (f : X → ℝ) := ∫ x, |f x| ^ 3 ∂q

theorem third_nonneg (q : Measure X) (f : X → ℝ) : 0 ≤ third q f :=
  integral_nonneg fun _ => by positivity

omit [IsProbabilityMeasure q] in
theorem third_integrable (hf : MemLp f 3 q) : Integrable (fun x => |f x|^3) q := by
  have he : MemLp f ((3:ℕ) : ENNReal) q := by simpa using hf
  simpa only [Real.norm_eq_abs] using he.integrable_norm_pow (by decide)

omit [IsProbabilityMeasure q] in
private theorem integral_gap {u v e : X → ℝ} (hu : Integrable u q)
    (hv : Integrable v q) (he : Integrable e q) (h : ∀ x, |u x - v x| ≤ e x) :
    |(∫ x, u x ∂q) - ∫ x, v x ∂q| ≤ ∫ x, e x ∂q := by
  rw [← integral_sub hu hv]
  exact abs_integral_le_integral_abs.trans (integral_mono (hu.sub hv).abs he h)

/-- Quadratic approximation after averaging one centered increment. -/
private theorem estimate (hf : Score q f) (h₃ : MemLp f 3 q) {x l r : ℝ}
    (he : ∀ y, |bump (x + y) - (bump x + l * y + r * y ^ 2)| ≤ 16 * |y| ^ 3) (t : ℝ) :
    |(∫ u, bump (x + t * f u) ∂q) - (bump x + r*t^2 * cross q f f)| ≤
      16 * |t|^3 * third q f := by
  have h₀ := integrable q (g := fun u => x + t * f u)
    (measurable_const.add (measurable_const.mul hf.measurable))
  have h₁ : Integrable (fun u => bump x + l*t*f u) q :=
    (integrable_const (μ := q) (bump x)).add (hf.integrable.const_mul (l*t))
  have h₂ := hf.second.integrable_sq.const_mul (r*t^2)
  have hm := (third_integrable h₃).const_mul (16 * |t|^3)
  have hi := integral_gap h₀ (h₁.add h₂) hm (fun u => by
    have hu := he (t*f u)
    simp only [abs_mul, mul_pow, mul_assoc, Pi.add_apply] at hu ⊢
    exact hu)
  simp only [Pi.add_apply] at hi
  rw [integral_add h₁ h₂, integral_add (integrable_const _) (hf.integrable.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hf.zero,
    mul_zero, add_zero, integral_const_mul, integral_const_mul, ← cross_self] at hi
  exact hi

private theorem replace (hf : Score q f) (hg : Score p g) (hf₃ : MemLp f 3 q)
    (hg₃ : MemLp g 3 p) (hv : cross q f f = cross p g g) (x t : ℝ) :
    |(∫ u, bump (x + t * f u) ∂q) - ∫ u, bump (x + t * g u) ∂p| ≤
      16 * |t|^3 * (third q f + third p g) := by
  obtain ⟨l, r, he⟩ := quadratic x
  have hh := estimate hf hf₃ he t
  rw [hv] at hh
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add hh (by
    rw [abs_sub_comm]
    exact estimate hg hg₃ he t))

private theorem constant_gap {u v : X → ℝ} (hu : Integrable u q) (hv : Integrable v q)
    (h : ∀ x, |u x - v x| ≤ a) :
    |(∫ x, u x ∂q) - ∫ x, v x ∂q| ≤ a := by
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_gap hu hv (integrable_const a) h

private theorem paired (hf : Measurable f) (hg : Measurable g) (n : ℕ) (a t : ℝ) :
    Integrable (fun z : (ℕ → X) × Y => bump (a + t * total f n z.1 + t * g z.2))
      ((law q).prod p) := by
  apply integrable
  exact (measurable_const.add (measurable_const.mul
    ((measurable_total hf n).comp measurable_fst))).add
      (measurable_const.mul (hg.comp measurable_snd))

private theorem increment (q : Measure X) [IsProbabilityMeasure q] (hf : Measurable f)
    (n : ℕ) (a t : ℝ) :
    (∫ z, bump (a + t * total f (n+1) z) ∂law q) =
      ∫ z, ∫ u, bump (a + t * total f n z + t * f u) ∂q ∂law q := by
  let F := total f n
  let G := f ∘ obs n
  have hF : Measurable F := measurable_total hf n
  have hG : Measurable G := hf.comp ((iid q).measurePreserving n).measurable
  have hi : IdentDistrib (fun z => (F z, G z)) (Prod.map F f) (law q) ((law q).prod q) := by
    refine ⟨(hF.prodMk hG).aemeasurable, (hF.prodMap hf).aemeasurable, ?_⟩
    rw [IndepFun.map_prod_eq_prod_map_map hF.aemeasurable hG.aemeasurable (total_indep q hf n),
      ← Measure.map_prod_map _ _ hF hf]
    exact congrArg _ (((coord q n).comp hf).map_eq)
  have he := (hi.comp (u := fun x => bump (a + t*x.1 + t*x.2))
    (continuous.measurable.comp (by fun_prop))).integral_eq
  rw [← integral_prod _ (paired (q := q) (p := q) hf hf n a t)]
  simp only [total_succ, Pi.add_apply, mul_add, ← add_assoc]
  exact he

/-- Replacement bound uniform in the location and scale of the spline.
The two observation spaces and their distributions can be unrelated. -/
theorem compare (hf : Score q f) (hg : Score p g) (hf₃ : MemLp f 3 q)
    (hg₃ : MemLp g 3 p) (hv : cross q f f = cross p g g) (n : ℕ) (a t : ℝ) :
    |(∫ z, bump (a + t * total f n z) ∂law q) -
      ∫ z, bump (a + t * total g n z) ∂law p| ≤
      n * (16 * |t|^3 * (third q f + third p g)) := by
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    let C := 16 * |t|^3 * (third q f + third p g)
    have h₁ := paired (q := q) (p := q) hf.measurable hf.measurable n a t
    have h₂ := paired (q := q) (p := p) hf.measurable hg.measurable n a t
    have h₃ := paired (q := p) (p := p) hg.measurable hg.measurable n a t
    rw [increment q hf.measurable, increment p hg.measurable, Nat.cast_succ, add_mul,
      one_mul, add_comm (_ * C) C]
    refine (abs_sub_le _ (∫ z, ∫ u, bump (a + t * total f n z + t * g u) ∂p ∂law q) _).trans
      (add_le_add ?_ ?_)
    · exact constant_gap h₁.integral_prod_left h₂.integral_prod_left
        (fun z => replace hf hg hf₃ hg₃ hv _ t)
    rw [integral_integral_swap h₂, integral_integral_swap
      (f := fun z u => bump (a + t * total g n z + t * g u)) h₃]
    refine constant_gap h₂.integral_prod_right h₃.integral_prod_right fun u => ?_
    simpa only [add_right_comm a (t*g u)] using ih (a + t*g u)

/-- The comparison walk has its exact finite-sample Gaussian law. -/
theorem gaussian (hf : Score q f) (hf₃ : MemLp f 3 q) (hv : cross q f f = 1)
    (n : ℕ) (a t : ℝ) :
    |(∫ z, bump (a + t * total f n z) ∂law q) -
      ∫ u, bump (a + t * u) ∂gaussianReal 0 n| ≤
      n * (16 * |t|^3 * (third q f + third (gaussianReal 0 1) id)) := by
  have hg : Score (gaussianReal 0 1) id :=
    ⟨measurable_id, memLp_id_gaussianReal' 2 (by norm_num), integral_id_gaussianReal⟩
  have h : cross q f f = cross (gaussianReal 0 1) id id := by
    rw [hv, ← hg.variance, variance_id_gaussianReal]
    simp
  rw [← (gaussian_walk n).integral_comp (f := fun u => bump (a + t*u))
    (continuous.measurable.comp (by fun_prop)).aestronglyMeasurable]
  exact compare hf hg hf₃ (memLp_id_gaussianReal' 3 (by norm_num)) h n a t

def mass (K : ℝ) := (√(2 * π))⁻¹ * exp (-(K+2) - (K+2)^2/2)

theorem mass_pos (K : ℝ) : 0 < mass K := by unfold mass; positivity

private theorem pdf {u K x : ℝ} (hu : 1 ≤ u) (hK : 0 ≤ K)
    (hx : x ∈ Icc ((u ^ 2 + K + 1) / u) ((u ^ 2 + K + 2) / u)) :
    mass K * exp (-(u^2/2)) ≤ gaussianPDFReal 0 1 x := by
  have hu' : 0 < u := one_pos.trans_le hu
  have h₁ : 0 ≤ x := le_trans (by positivity) hx.1
  have h₂ := pow_le_pow_left₀ h₁ hx.2 2
  have h₃ : x^2 ≤ u^2 + 2*(K+2) + (K+2)^2 := by
    apply le_trans h₂
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right
      (one_le_pow₀ hu (n := 2)) (sq_nonneg (K+2))]
  rw [mass, gaussianPDFReal, NNReal.coe_one, mul_one, mul_one, sub_zero, mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h₃])) (by positivity)

private theorem normal_lower {u K : ℝ} (hu : 1 ≤ u) (hK : 0 ≤ K) :
    (mass K * exp (-(u^2/2))) / u ≤
      ∫ x, bump (-(u^2+K) + u*x) ∂gaussianReal 0 1 := by
  let s := Icc ((u ^ 2 + K + 1) / u) ((u ^ 2 + K + 2) / u)
  have hu' : 0 < u := one_pos.trans_le hu
  have hb : (gaussianReal 0 1).real s ≥ mass K * exp (-(u^2/2)) / u := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x)]
    refine le_trans ?_ (setIntegral_mono_on (integrableOn_const (s := s) (μ := volume)
      (hs := measure_Icc_lt_top.ne)) (integrable_gaussianPDFReal _ _).integrableOn
        measurableSet_Icc (fun _ => pdf hu hK))
    have hf : (u^2 + K + 1)/u ≤ (u^2 + K + 2)/u :=
      div_le_div_of_nonneg_right (by linarith) hu'.le
    rw [setIntegral_const, volume_real_Icc_of_le hf, smul_eq_mul]
    exact le_of_eq (by ring)
  have hi := integrable (gaussianReal 0 1) (g := fun x => -(u^2+K) + u*x) (by fun_prop)
  refine hb.trans <| le_trans ?_ (setIntegral_le_integral (s := s) hi
    (ae_of_all _ fun _ => (bounds _).1))
  have hm (x : ℝ) (hx : x ∈ s) : 1 ≤ bump (-(u^2+K) + u*x) :=
    (middle (by linarith only [(div_le_iff₀ hu').mp hx.1])
      (by linarith only [(le_div_iff₀ hu').mp hx.2])).1
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    setIntegral_mono_on (integrable_const (μ := gaussianReal 0 1) 1).integrableOn
      hi.integrableOn measurableSet_Icc hm

private theorem normal_change (hn : 0 < n) (a u : ℝ) :
    (∫ x, bump (a + u*x) ∂gaussianReal 0 1) =
      ∫ x, bump (a + u / √n * x) ∂gaussianReal 0 n := by
  have hm : (gaussianReal 0 1).map (fun x => √(n:ℝ)*x) = gaussianReal 0 n := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (by simp [sq_sqrt (Nat.cast_nonneg n)])
  rw [← hm, integral_map (φ := fun x => √(n:ℝ)*x) (f := fun x => bump (a + u / √n * x))
    (by fun_prop) (continuous.measurable.comp (by fun_prop)).aestronglyMeasurable]
  exact integral_congr_ae <| ae_of_all _ fun x => by
    simp only [← mul_assoc, div_mul_cancel₀ _ (show √(n:ℝ) ≠ 0 by positivity)]

theorem upper (q : Measure X) [IsProbabilityMeasure q] (hf : Measurable f) (n : ℕ) (a t : ℝ) :
    (∫ z, bump (a + t * total f n z) ∂law q) ≤
      (law q).real {z | 0 < a + t * total f n z} * 8 := by
  have hm : Measurable (fun z => a + t * total f n z) :=
    measurable_const.add (measurable_const.mul (measurable_total hf n))
  have hs := measurableSet_lt (measurable_const (a := (0:ℝ))) hm
  rw [← smul_eq_mul, ← integral_indicator_const _ hs]
  refine integral_mono (integrable _ hm) ((integrable_const _).indicator hs) fun z => ?_
  by_cases h : 0 < a + t * total f n z
  · rw [indicator_of_mem h]
    exact (bounds _).2
  rw [indicator_of_notMem h, outside (Or.inl (not_lt.mp h))]

/-- Explicit lower bound beyond the moving boundary. The first term
is Gaussian mass in an interval of standardized width 1/u. The error
scales as u³/√n and is uniform in the offset K. -/
theorem excursion (hf : Score q f) (hf₃ : MemLp f 3 q) (hv : cross q f f = 1)
    (hn : 0 < n) {u K : ℝ} (hu : 1 ≤ u) (hK : 0 ≤ K) :
    mass K * exp (-(u^2/2)) / u -
      16 * (third q f + third (gaussianReal 0 1) id) * u^3 / √n ≤
        (law q).real {z | u^2 + K < u / √n * total f n z} * 8 := by
  have h := (abs_le.mp (gaussian hf hf₃ hv n (-(u^2+K)) (u / √n))).1
  have he : (n:ℝ) * (16 * |u / √n|^3 * (third q f + third (gaussianReal 0 1) id)) =
      16 * (third q f + third (gaussianReal 0 1) id) * u^3 / √n := by
    have hu' := one_pos.trans_le hu
    rw [abs_of_nonneg (by positivity)]
    field_simp
    ring_nf
    simp [sq_sqrt (Nat.cast_nonneg n), mul_comm]
  rw [← normal_change hn, he] at h
  have hb := upper q hf.measurable n (-(u^2+K)) (u / √n)
  simp only [show ∀ x : ℝ, 0 < -(u^2+K) + x ↔ u^2+K < x from fun _ => by constructor <;>
    intro <;> linarith] at hb
  linarith only [hb, h, normal_lower hu hK]

end Spline

end Rati.SLT.Phase.Stream.LIL
