/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Probability
import SLT.Setting.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.Support

/-!
# Identifying the quadratic response from one shared iid sample

For a symmetric centered kernel, use the sum over all ordered pairs,
including the diagonal, divided by n. We give a converse to cancellation
of two such statistics. Uniform integrability and convergence in
probability to a constant imply that the kernels agree almost everywhere
on independent pairs. A diagonal contribution is in principle invisible
to the product measure. For continuous kernels on separable feature
spaces it is identified as well.

The proof tests the sample with a bounded complex product of mean one.
Its real part detects the quadratic form on every bounded centered
function with an exact finite-sample coefficient. This needs no
fourth moment, spectral theorem or standard Borel assumption on the
observation space.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory ProbabilityTheory Set Function SingularLearningTheory
open Real
open scoped ENNReal

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {q : Measure X}
  {P : Measure Ω} {Xs : ℕ → Ω → X}

/-- Centering makes every off-diagonal summand degenerate. The two
integrability hypotheses refer to genuinely different measures. -/
structure PairKernel (q : Measure X) where
  val : X → X → ℝ
  measurable : Measurable (uncurry val)
  symm : ∀ x y, val x y = val y x
  diagonal : Integrable (fun x => val x x) q
  pairs : Integrable (uncurry val) (q.prod q)
  centered : ∀ x, ∫ y, val x y ∂q = 0
  rows : ∀ x, Integrable (val x) q

namespace PairKernel

variable (K : PairKernel q)

def statistic (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  (x.1:ℝ)⁻¹ * ∑ i ∈ Finset.range x.1, ∑ j ∈ Finset.range x.1,
    K.val (Xs i x.2) (Xs j x.2)

def trace := ∫ x, K.val x x ∂q

def form (f g : X → ℝ) :=
  ∫ p, K.val p.1 p.2 * (f p.1 * g p.2) ∂q.prod q

def diff (L : PairKernel q) : PairKernel q where
  val x y := K.val x y - L.val x y
  measurable := K.measurable.sub L.measurable
  symm x y := by rw [K.symm x y, L.symm x y]
  diagonal := K.diagonal.sub L.diagonal
  pairs := K.pairs.sub L.pairs
  centered x := by rw [integral_sub (K.rows x) (L.rows x), K.centered, L.centered, sub_self]
  rows x := (K.rows x).sub (L.rows x)

omit [MeasurableSpace Ω] in
theorem statistic_diff (L : PairKernel q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    (K.diff L).statistic Xs x = K.statistic Xs x - L.statistic Xs x := by
  simp only [statistic, diff, Finset.sum_sub_distrib, mul_sub]

/-- The observable functions used to test the kernel. -/
structure Test (f : X → ℝ) : Prop where
  measurable : Measurable f
  bounded : ∃ C, ∀ x, |f x| ≤ C

namespace Test

variable {f g : X → ℝ}

theorem add (hf : Test f) (hg : Test g) : Test (fun x => f x + g x) := by
  obtain ⟨c, hc⟩ := hf.bounded
  obtain ⟨d, hd⟩ := hg.bounded
  exact ⟨hf.measurable.add hg.measurable, c+d, fun x =>
    (abs_add_le ..).trans (add_le_add (hc x) (hd x))⟩

theorem const (a : ℝ) : Test (fun _ : X => a) := ⟨measurable_const, |a|, fun _ => le_rfl⟩

theorem indicator {s : Set X} (hs : MeasurableSet s) : Test (s.indicator fun _ => (1:ℝ)) := by
  refine ⟨measurable_const.indicator hs, 1, fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [hx]

theorem integrable [IsFiniteMeasure q] (hf : Test f) : Integrable f q := by
  obtain ⟨c, hc⟩ := hf.bounded
  exact (integrable_const c).mono' hf.measurable.aestronglyMeasurable
    (.of_forall fun x => by rw [norm_eq_abs]; exact hc x)

end Test

variable [IsProbabilityMeasure q] {f g : X → ℝ}

omit [IsProbabilityMeasure q] in
theorem pair_integrable (hf : Test f) (hg : Test g) :
    Integrable (fun p => K.val p.1 p.2 * (f p.1 * g p.2)) (q.prod q) := by
  obtain ⟨c, hc⟩ := hf.bounded
  obtain ⟨d, hd⟩ := hg.bounded
  refine K.pairs.mul_bdd (c := c*d)
    (((hf.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd))
      |>.aestronglyMeasurable)
    (.of_forall fun p => ?_)
  simp only [norm_eq_abs, abs_mul]
  exact mul_le_mul (hc _) (hd _) (abs_nonneg _) ((abs_nonneg _).trans (hc p.1))

theorem form_symm (f g : X → ℝ) : K.form f g = K.form g f := by
  unfold form
  rw [← integral_prod_swap]
  exact integral_congr_ae (.of_forall fun p => by simp only [Prod.fst_swap, Prod.snd_swap,
    K.symm p.2 p.1, mul_comm (f p.2)])

omit [IsProbabilityMeasure q] in
theorem form_add (hf : Test f) (hg : Test g) {u : X → ℝ} (hu : Test u) :
    K.form (fun x => f x+g x) u = K.form f u + K.form g u := by
  rw [form, form, form, ← integral_add (K.pair_integrable hf hu) (K.pair_integrable hg hu)]
  exact integral_congr_ae (.of_forall fun _ => by ring)

theorem form_const (hf : Test f) (c : ℝ) : K.form f (fun _ => c) = 0 := by
  rw [form, integral_prod _ (K.pair_integrable hf (.const _))]
  simp only [integral_mul_const, K.centered, zero_mul, integral_zero]

/-- Centering a bounded test does not affect the answer. -/
theorem form_center (hf : Test f) (c : ℝ) :
    K.form (fun x => f x+c) (fun x => f x+c) = K.form f f := by
  have hc : Test (fun _ : X => c) := .const c
  rw [K.form_add hf hc (hf.add hc), K.form_symm f, K.form_add hf hc hf,
    K.form_symm (fun _ => c) f, K.form_const hf, K.form_symm (fun _ => c),
    K.form_const (hf.add hc), add_zero, add_zero]

/-- Vanishing on the diagonal of the quadratic form implies
vanishing on all rectangles, hence on the full product σ-field. -/
theorem zero_of_form (h : ∀ f, Test f → K.form f f = 0) :
    uncurry K.val =ᵐ[q.prod q] 0 := by
  have he (f g : X → ℝ) (hf : Test f) (hg : Test g) : K.form f g = 0 := by
    have hu := h _ (hf.add hg)
    rw [K.form_add hf hg (hf.add hg), K.form_symm f, K.form_symm g (fun x => f x+g x),
      K.form_add hf hg hf, K.form_add hf hg hg, h _ hf, h _ hg, K.form_symm g f] at hu
    linarith
  have hr (s t : Set X) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      ∫ p in s ×ˢ t, uncurry K.val p ∂q.prod q = 0 := by
    rw [← integral_indicator (hs.prod ht), ← he _ _ (.indicator hs) (.indicator ht), form]
    exact integral_congr_ae (.of_forall fun p => by
      by_cases h₁ : p.1 ∈ s <;> by_cases h₂ : p.2 ∈ t <;> simp [h₁, h₂, uncurry])
  have hz : ∫ p, uncurry K.val p ∂q.prod q = 0 := by
    simpa using hr _ _ MeasurableSet.univ MeasurableSet.univ
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => K.pairs.integrableOn) (fun _ _ _ => integrable_zero _ _ _)
  intro s hs _
  rw [Pi.zero_def, integral_zero]
  refine MeasurableSpace.induction_on_inter (C := fun s _ =>
    ∫ p in s, uncurry K.val p ∂q.prod q = 0) generateFrom_prod.symm isPiSystem_prod
    (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact hr s t hs ht
  · intro s hs hh
    have hu := integral_add_compl hs K.pairs
    rwa [hz, hh, zero_add] at hu
  · intro s hd hm hh
    rw [integral_iUnion hm hd K.pairs.integrableOn]
    simp only [hh, tsum_zero]

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure q] in
/-- The pair law is exact, without assumptions on the underlying
probability space or the functions used to generate the sample. -/
theorem pair_law (hiid : IsIIDSample q Xs P) {i j : ℕ} (h : i ≠ j) :
    MeasurePreserving (fun ω => (Xs i ω, Xs j ω)) P (q.prod q) := by
  have hi := hiid.measurePreserving i
  have hj := hiid.measurePreserving j
  exact ⟨hi.measurable.prodMk hj.measurable,
    ((hiid.indep.indepFun h).map_prod_eq_prod_map_map hi.measurable.aemeasurable
      hj.measurable.aemeasurable).trans (by rw [hi.map_eq, hj.map_eq])⟩

variable {z : X → ℂ}

private def product (z : X → ℂ) (Xs : ℕ → Ω → X) (s : Finset ℕ) (ω : Ω) :=
  ∏ i ∈ s, z (Xs i ω)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
private theorem product_measurable (hiid : IsIIDSample q Xs P) (hz : Measurable z)
    (s : Finset ℕ) : Measurable (product z Xs s) :=
  Finset.measurable_fun_prod _ fun i _ => hz.comp (hiid.measurePreserving i).measurable

omit [IsProbabilityMeasure q] in
private theorem product_mean (hiid : IsIIDSample q Xs P) (hz : Measurable z)
    (he : ∫ x, z x ∂q = 1) (s : Finset ℕ) : ∫ ω, product z Xs s ω ∂P = 1 := by
  have hm (i) := hz.comp (hiid.measurePreserving i).measurable
  have hi := hiid.indep.comp (fun _ => z) fun _ => hz
  induction s using Finset.induction_on with
  | empty => simp [product]
  | @insert i s hs ih =>
    have hu : IndepFun (product z Xs s) (z ∘ Xs i) P := by
      have hh : product z Xs s = ∏ j ∈ s, z ∘ Xs j := by
        funext ω
        simp only [product, Finset.prod_apply, comp_apply]
      rw [hh]
      exact hi.indepFun_finsetProd_of_notMem hm hs
    have hh : ∫ ω, z (Xs i ω) ∂P = 1 := by
      rw [← integral_map (hiid.measurePreserving i).measurable.aemeasurable
        hz.aestronglyMeasurable, (hiid.measurePreserving i).map_eq, he]
    simp only [product, Finset.prod_insert hs, mul_comm (z (Xs i _))]
    exact (hu.integral_fun_mul_eq_mul_integral
      (product_measurable hiid hz s).aestronglyMeasurable (hm i).aestronglyMeasurable).trans
      (by rw [ih, one_mul]; exact hh)

omit [IsProbabilityMeasure q] in
private theorem discard (hiid : IsIIDSample q Xs P) (hz : Measurable z)
    (he : ∫ x, z x ∂q = 1) {s : Finset ℕ} {i j : ℕ} (hi : i ∉ s) (hj : j ∉ s)
    (g : X × X → ℂ) (hg : Measurable g) :
    (∫ ω, g (Xs i ω, Xs j ω) * product z Xs s ω ∂P) =
      ∫ ω, g (Xs i ω, Xs j ω) ∂P := by
  let t : Finset ℕ := {i, j}
  have hd : Disjoint t s := by simp [t, hi, hj]
  have h := hiid.indep.indepFun_finset t s hd (fun i => (hiid.measurePreserving i).measurable)
  let G (x : t → X) := g (x ⟨i, by simp [t]⟩, x ⟨j, by simp [t]⟩)
  let H (x : s → X) := ∏ k, z (x k)
  have hG : Measurable G := hg.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hH : Measurable H := Finset.measurable_fun_prod _ fun k _ =>
    hz.comp (measurable_pi_apply k)
  have hu : IndepFun (fun ω => g (Xs i ω, Xs j ω)) (product z Xs s) P := by
    have hh : (H ∘ fun ω (k : s) => Xs k ω) = product z Xs s := by
      funext ω
      exact Finset.prod_attach s fun k => z (Xs k ω)
    rw [← hh]
    exact h.comp hG hH
  have hm (i) := (hiid.measurePreserving i).measurable
  rw [hu.integral_fun_mul_eq_mul_integral
    (hg.comp ((hm i).prodMk (hm j))).aestronglyMeasurable
      (product_measurable hiid hz s).aestronglyMeasurable, product_mean hiid hz he, mul_one]

private def tile (f : X → ℝ) (n : ℕ) (x : X) : ℂ := 1 + Complex.I * (f x / √n : ℝ)

omit [IsProbabilityMeasure q] in
private theorem measurable_tile (hf : Test f) (n : ℕ) : Measurable (tile f n) := by
  have := hf.measurable
  unfold tile
  fun_prop

private theorem mean_tile (hf : Test f) (h : ∫ x, f x ∂q = 0) (n : ℕ) :
    ∫ x, tile f n x ∂q = 1 := by
  unfold tile
  have hi := (hf.integrable (q := q)).div_const (√n)
  have hu : Integrable (fun x => ((f x / √n : ℝ):ℂ)) q := Complex.ofRealCLM.integrable_comp hi
  rw [integral_add (integrable_const (1:ℂ)) (hu.const_mul Complex.I)]
  rw [integral_const_mul, integral_complex_ofReal, integral_div, h]
  simp

omit [MeasurableSpace X] in
private theorem tile_bound {c : ℝ} (hc : ∀ x, |f x| ≤ c) (n : ℕ) (x : X) :
    ‖tile f n x‖ ≤ exp (c^2/n) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [Complex.sq_norm, Complex.normSq_apply, sq, ← exp_add]
  simp [tile, ← sq, div_pow, sq_sqrt (Nat.cast_nonneg _)]
  have h : f x ^ 2 ≤ c ^ 2 := sq_le_sq.mpr ((hc x).trans (le_abs_self _))
  have := div_le_div_of_nonneg_right h (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith [Real.add_one_le_exp (c^2/n+c^2/n), show 0 ≤ c^2/(n:ℝ) by positivity]

omit [MeasurableSpace X] [MeasurableSpace Ω] in
private theorem product_bound {c : ℝ} (hc : ∀ x, |f x| ≤ c) (Xs : ℕ → Ω → X)
    {n : ℕ} (hn : 0 < n) (ω : Ω) :
    ‖product (tile f n) Xs (Finset.range n) ω‖ ≤ exp (c^2) := by
  rw [product, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun _ _ => tile_bound hc n _)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]

omit [IsProbabilityMeasure q] in
private theorem diagonal_test (hiid : IsIIDSample q Xs P) (hz : Measurable z)
    (he : ∫ x, z x ∂q = 1) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) :
    (∫ ω, (K.val (Xs i ω) (Xs i ω) : ℂ) * product z Xs s ω ∂P) =
      ∫ x, (K.val x x : ℂ) * z x ∂q := by
  let g (p : X × X) := (K.val p.1 p.2 : ℂ) * z p.1
  have hg : Measurable g := K.measurable.complex_ofReal.mul (hz.comp measurable_fst)
  have hm : Measurable (fun x => (K.val x x : ℂ) * z x) :=
    hg.comp (measurable_id.prodMk measurable_id)
  have hl := hiid.measurePreserving i
  have hv := integral_map (μ := P) hl.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hl.map_eq] at hv
  refine Eq.trans ?_ hv.symm
  refine Eq.trans ?_ (discard hiid hz he (s := s.erase i) (i := i) (j := i)
    (by simp) (by simp) g hg)
  apply integral_congr_ae
  refine .of_forall fun ω => ?_
  simp only [g, product, ← Finset.prod_erase_mul s _ hi]
  ring

omit [IsProbabilityMeasure q] in
private theorem off_diagonal_test (hiid : IsIIDSample q Xs P) (hz : Measurable z)
    (he : ∫ x, z x ∂q = 1) {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) :
    (∫ ω, (K.val (Xs i ω) (Xs j ω) : ℂ) * product z Xs s ω ∂P) =
      ∫ p, (K.val p.1 p.2 : ℂ) * (z p.1 * z p.2) ∂q.prod q := by
  let g (p : X × X) := (K.val p.1 p.2 : ℂ) * (z p.1 * z p.2)
  have hg : Measurable g :=
    K.measurable.complex_ofReal.mul ((hz.comp measurable_fst).mul (hz.comp measurable_snd))
  have hl := pair_law hiid hij
  rw [← hl.map_eq, integral_map hl.measurable.aemeasurable hg.aestronglyMeasurable,
    ← discard hiid hz he (s := (s.erase i).erase j) (i := i) (j := j)
      (by simp) (by simp) g hg]
  apply integral_congr_ae
  refine .of_forall fun ω => ?_
  have hj' := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  simp only [g, product, ← Finset.prod_erase_mul s _ hi,
    ← Finset.prod_erase_mul (s.erase i) _ hj']
  ring

omit [IsProbabilityMeasure q] in
theorem entry_integrable (hiid : IsIIDSample q Xs P) (i j : ℕ) :
    Integrable (fun ω => K.val (Xs i ω) (Xs j ω)) P := by
  by_cases hij : i = j
  · subst j
    exact (hiid.measurePreserving i).integrable_comp_of_integrable K.diagonal
  exact (pair_law hiid hij).integrable_comp_of_integrable K.pairs

omit [IsProbabilityMeasure q] in
theorem integrable (hiid : IsIIDSample q Xs P) (n : ℕ) :
    Integrable (fun ω => K.statistic Xs (n, ω)) P :=
  (integrable_finsetSum (Finset.range n) fun i _ =>
    integrable_finsetSum (Finset.range n) fun j _ => K.entry_integrable hiid i j).const_mul
      (n:ℝ)⁻¹

omit [IsProbabilityMeasure q] in
private theorem diagonal_eval (hf : Test f) (n : ℕ) :
    (∫ x, (K.val x x : ℂ) * tile f n x ∂q).re = K.trace := by
  obtain ⟨c, hc⟩ := hf.bounded
  have hi : Integrable (fun x => (K.val x x : ℂ)) q :=
    Complex.ofRealCLM.integrable_comp K.diagonal
  have hu := hi.mul_bdd (measurable_tile hf n).aestronglyMeasurable
    (.of_forall (tile_bound hc n))
  change Complex.reCLM _ = _
  rw [← Complex.reCLM.integral_comp_comm hu]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [tile]

omit [MeasurableSpace X] in
private theorem tile_eq (x y : X) (n : ℕ) (a : ℝ) :
    ((a:ℂ) * (tile f n x * tile f n y)).re = a - a*(f x * f y)/n := by
  simp [tile, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  ring

private theorem bounded_mul {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {u : Y → ℝ}
    (hu : Integrable u μ) {w : Y → ℂ} (hw : Measurable w) {C : ℝ} (hc : ∀ y, ‖w y‖ ≤ C) :
    Integrable (fun y => (u y : ℂ) * w y) μ := by
  have hi : Integrable (fun y => (u y : ℂ)) μ := Complex.ofRealCLM.integrable_comp hu
  exact hi.mul_bdd hw.aestronglyMeasurable (.of_forall hc)

omit [IsProbabilityMeasure q] in
private theorem off_integrable (hz : Measurable z) {C : ℝ} (hc : ∀ x, ‖z x‖ ≤ C) :
    Integrable (fun p => (K.val p.1 p.2 : ℂ) * (z p.1 * z p.2)) (q.prod q) := by
  let w (p : X × X) := z p.1 * z p.2
  have hm : Measurable w := (hz.comp measurable_fst).mul (hz.comp measurable_snd)
  have hb (p : X × X) : ‖w p‖ ≤ C * C :=
    (norm_mul_le (z p.1) (z p.2)).trans (mul_le_mul (hc p.1) (hc p.2)
      (norm_nonneg _) ((norm_nonneg _).trans (hc p.1)))
  exact bounded_mul K.pairs hm hb

private theorem real_integral (hf : Test f) (n : ℕ) :
    (∫ p, K.val p.1 p.2 - K.val p.1 p.2 * (f p.1 * f p.2) / n ∂q.prod q) =
      -(K.form f f / n) := by
  have hz : ∫ p, uncurry K.val p ∂q.prod q = 0 := by
    rw [integral_prod _ K.pairs]
    simp only [uncurry, K.centered, integral_zero]
  have ha := integral_sub K.pairs ((K.pair_integrable hf hf).div_const (n:ℝ))
  rw [hz, integral_div, zero_sub] at ha
  exact ha

private theorem off_diagonal_eval (hf : Test f) (n : ℕ) :
    (∫ p, (K.val p.1 p.2 : ℂ) * (tile f n p.1 * tile f n p.2) ∂q.prod q).re =
      -(K.form f f / n) := by
  change Complex.reCLM _ = _
  obtain ⟨c, hc⟩ := hf.bounded
  have hi := K.off_integrable (measurable_tile hf n) (tile_bound hc n)
  rw [← Complex.reCLM.integral_comp_comm hi]
  refine Eq.trans (integral_congr_ae ?_) (K.real_integral hf n)
  filter_upwards with p
  simpa only [Complex.reCLM_apply] using tile_eq (f := f) p.1 p.2 n (K.val p.1 p.2)

private theorem entry_eval (hiid : IsIIDSample q Xs P) (hf : Test f)
    (he : ∫ x, f x ∂q = 0) {n i j : ℕ} (hi : i ∈ Finset.range n)
    (hj : j ∈ Finset.range n) :
    (∫ ω, (K.val (Xs i ω) (Xs j ω) : ℂ) * product (tile f n) Xs (Finset.range n) ω ∂P).re =
      if j = i then K.trace else -(K.form f f / n) := by
  by_cases hij : j = i
  · subst j
    rw [ite_eq_left rfl, K.diagonal_test hiid (measurable_tile hf n) (mean_tile hf he n) hi,
      K.diagonal_eval hf]
  rw [ite_eq_right hij, K.off_diagonal_test hiid (measurable_tile hf n) (mean_tile hf he n) hi hj
    (Ne.symm hij), K.off_diagonal_eval hf]

private theorem sum_pairs {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    (n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, if j=i then a else b) =
      a + (n - (1:ℝ))*b := by
  have hu (i) (hi : i ∈ Finset.range n) :
      (∑ j ∈ Finset.range n, if j=i then a else b) = a + (n - (1:ℝ))*b := by
    simp_rw [show ∀ j, (if j=i then a else b) = (if j=i then a-b else 0) + b from
      fun j => by by_cases h : j = i <;> simp [h]]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hi, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hu, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]

private def probe (f : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  (product (tile f n) Xs (Finset.range n) ω).re

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
private theorem measurable_probe (hiid : IsIIDSample q Xs P) (hf : Test f) (n : ℕ) :
    Measurable (probe f Xs n) :=
  Complex.reCLM.continuous.measurable.comp (product_measurable hiid (measurable_tile hf n) _)

omit [MeasurableSpace X] [MeasurableSpace Ω] in
private theorem probe_bound {c : ℝ} (hc : ∀ x, |f x| ≤ c) (Xs : ℕ → Ω → X)
    {n : ℕ} (hn : 0 < n) (ω : Ω) : ‖probe f Xs n ω‖ ≤ exp (c^2) :=
  (Complex.abs_re_le_norm _).trans (product_bound hc Xs hn ω)

private theorem probe_mean (hiid : IsIIDSample q Xs P) (hf : Test f)
    (he : ∫ x, f x ∂q = 0) {n : ℕ} (hn : 0 < n) : ∫ ω, probe f Xs n ω ∂P = 1 := by
  obtain ⟨c, hc⟩ := hf.bounded
  have hm := product_measurable hiid (measurable_tile hf n) (Finset.range n)
  have hi := (integrable_const (exp (c^2))).mono' (hm.aestronglyMeasurable (μ := P))
    (.of_forall (product_bound hc Xs hn))
  change ∫ ω, Complex.reCLM _ ∂P = _
  rw [Complex.reCLM.integral_comp_comm hi, product_mean hiid (measurable_tile hf n)
    (mean_tile hf he n)]
  rfl

private theorem entry_probe (hiid : IsIIDSample q Xs P) (hf : Test f)
    (he : ∫ x, f x ∂q = 0) {n i j : ℕ} (hn : 0 < n)
    (hi : i ∈ Finset.range n) (hj : j ∈ Finset.range n) :
    (∫ ω, K.val (Xs i ω) (Xs j ω) * probe f Xs n ω ∂P) =
      if j = i then K.trace else -(K.form f f / n) := by
  obtain ⟨c, hc⟩ := hf.bounded
  have hm := product_measurable hiid (measurable_tile hf n) (Finset.range n)
  have hk : Integrable (fun ω => (K.val (Xs i ω) (Xs j ω) : ℂ)) P :=
    Complex.ofRealCLM.integrable_comp (K.entry_integrable hiid i j)
  have hu := hk.mul_bdd hm.aestronglyMeasurable (.of_forall (product_bound hc Xs hn))
  refine Eq.trans ?_ (K.entry_eval hiid hf he hi hj)
  refine Eq.trans ?_ (Complex.reCLM.integral_comp_comm hu)
  exact integral_congr_ae (.of_forall fun ω => by simp [probe])

private theorem tested (hiid : IsIIDSample q Xs P) (hf : Test f)
    (he : ∫ x, f x ∂q = 0) {n : ℕ} (hn : 0 < n) :
    (∫ ω, K.statistic Xs (n, ω) * probe f Xs n ω ∂P) =
      K.trace - (1-(n:ℝ)⁻¹)*K.form f f := by
  obtain ⟨c, hc⟩ := hf.bounded
  have hk (i j : ℕ) := (K.entry_integrable hiid i j).mul_bdd
    (measurable_probe hiid hf n).aestronglyMeasurable (.of_forall (probe_bound hc Xs hn))
  have h := sum_pairs hn K.trace (-(K.form f f / n))
  refine Eq.trans ?_ (h.trans (by
    have hp : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring))
  simp only [statistic, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    hk i j))]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (fun j _ => hk i j)]
  exact Finset.sum_congr rfl fun j hj => K.entry_probe hiid hf he hn hi hj

/-- At every positive time, the expectation is exactly the diagonal trace. -/
theorem mean (hiid : IsIIDSample q Xs P) {n : ℕ} (hn : 0 < n) :
    (∫ ω, K.statistic Xs (n, ω) ∂P) = K.trace := by
  simpa [probe, product, tile, form] using K.tested hiid (Test.const 0) (by simp) hn

private theorem in_mean {Y : ℕ × Ω → ℝ} {a : ℝ}
    (hui : UniformIntegrable (fun n ω => Y (n, ω)) 1 P)
    (h : Tendsto Y (inProbability P) (𝓝 a)) :
    Tendsto (fun n => ∫ ω, ‖Y (n, ω) - a‖ ∂P) atTop (𝓝 0) := by
  have hr := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    hui.aestronglyMeasurable (memLp_const a) hui.unifIntegrable (tendsto_inProbability_iff.mp h)
  have hu := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hr
  rw [ENNReal.toReal_zero] at hu
  refine hu.congr fun n => ?_
  have hm : AEStronglyMeasurable (fun ω => Y (n, ω) - a) P :=
    (hui.aestronglyMeasurable n).sub aestronglyMeasurable_const
  simp only [comp_apply, Pi.sub_def]
  rw [eLpNorm_one_eq_lintegral_eNorm hm, integral_norm_eq_lintegral_eNorm hm]

private theorem test_limit (hiid : IsIIDSample q Xs P) {a : ℝ}
    (h : Tendsto (fun n => ∫ ω, ‖K.statistic Xs (n, ω) - a‖ ∂P) atTop (𝓝 0))
    (hf : Test f) (he : ∫ x, f x ∂q = 0) : K.trace - K.form f f = a := by
  obtain ⟨c, hc⟩ := hf.bounded
  have hu : Tendsto (fun n : ℕ => K.trace - (1-(n:ℝ)⁻¹)*K.form f f) atTop
      (𝓝 (K.trace - K.form f f)) := by
    simpa only [sub_zero, one_mul, Pi.inv_apply] using
      (((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_sub 1).mul_const
        (K.form f f)).const_sub K.trace
  refine tendsto_nhds_unique hu (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  have hv := h.mul_const (exp (c^2))
  rw [zero_mul] at hv
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hv
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hi := K.integrable hiid n
  have hm := (measurable_probe hiid hf n).aestronglyMeasurable (μ := P)
  have hb := Eventually.of_forall (f := ae P) (probe_bound hc Xs hn)
  have hd := (integrable_const a).mul_bdd hm hb
  have hh := (hi.sub (integrable_const a)).mul_bdd hm hb
  have ha : ∫ ω, a * probe f Xs n ω ∂P = a := by
    rw [integral_const_mul, probe_mean hiid hf he hn, mul_one]
  rw [← K.tested hiid hf he hn, ← integral_mul_const]
  conv_lhs => rhs; rhs; rw [← ha]
  rw [← integral_sub (hi.mul_bdd hm hb) hd]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [← sub_mul, norm_mul]
  have hu := (hi.sub (integrable_const a)).norm.mul_const (exp (c^2))
  exact integral_mono (by simpa only [Pi.sub_apply, norm_mul] using hh.norm) hu
    (fun ω => mul_le_mul_of_nonneg_left (probe_bound hc Xs hn ω) (norm_nonneg _))

/-- Identifiability of a centered pair statistic. A deterministic
limit forces all of its off-diagonal contributions to vanish. -/
theorem identify (hiid : IsIIDSample q Xs P) {a : ℝ}
    (hui : UniformIntegrable (fun n ω => K.statistic Xs (n, ω)) 1 P)
    (h : Tendsto (K.statistic Xs) (inProbability P) (𝓝 a)) :
    uncurry K.val =ᵐ[q.prod q] 0 ∧ K.trace = a := by
  have he {g : X → ℝ} := K.test_limit (f := g) hiid (in_mean hui h)
  have ht : K.trace = a := by simpa [form] using he (Test.const 0) (by simp)
  refine ⟨K.zero_of_form fun f hf => ?_, ht⟩
  let c := -(∫ x, f x ∂q)
  have hz : (∫ x, f x + c ∂q) = 0 := by
    rw [integral_add hf.integrable (integrable_const _)]
    simp [c]
  have hh := he (hf.add (.const c)) hz
  rw [K.form_center hf, ht] at hh
  linarith

/-- Factorization of every row through the same separable features.
Only continuity in the second argument is required. -/
def Factors {E : Type*} [TopologicalSpace E] (v : X → E) :=
  ∀ x, ∃ g : E → ℝ, Continuous g ∧ ∀ y, K.val x y = g (v y)

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E] {v : X → E}

/-- For continuous features, product-a.e. equality upgrades to a
conull square. This includes repeated observations and arbitrary
couplings of the original marginal. -/
theorem square (hv : Measurable v) (hf : K.Factors v)
    (hz : uncurry K.val =ᵐ[q.prod q] 0) :
    ∃ S ∈ ae q, ∀ x ∈ S, ∀ y ∈ S, K.val x y = 0 := by
  let S := {x | v x ∈ (q.map v).support ∧ ∀ᵐ y ∂q, K.val x y = 0}
  have hs : ∀ᵐ x ∂q, v x ∈ (q.map v).support :=
    ae_of_ae_map hv.aemeasurable Measure.support_mem_ae
  refine ⟨S, hs.and (Measure.ae_ae_of_ae_prod hz), ?_⟩
  intro x hx y hy
  obtain ⟨g, hg, he⟩ := hf x
  have h₀ : {u | g u = 0} ∈ ae (q.map v) := by
    change ∀ᵐ u ∂q.map v, g u = 0
    rw [ae_map_iff hv.aemeasurable (isClosed_eq hg continuous_const).measurableSet]
    exact hx.2.mono fun z hz => (he z).symm.trans hz
  rw [he]
  exact Measure.support_subset_of_isClosed (isClosed_eq hg continuous_const) h₀ hy.1

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem on_stream (hi : ∀ i, MeasurePreserving (Xs i) P q)
    {S : Set X} (hs : S ∈ ae q) (hz : ∀ x ∈ S, ∀ y ∈ S, K.val x y = 0) :
    ∀ᵐ ω ∂P, ∀ n, K.statistic Xs (n, ω) = 0 := by
  have hu : ∀ᵐ ω ∂P, ∀ i, Xs i ω ∈ S :=
    ae_all_iff.mpr fun i => (hi i).quasiMeasurePreserving.ae hs
  filter_upwards [hu] with ω hω n
  have he (i j) := hz _ (hω i) _ (hω j)
  simp only [statistic, he, Finset.sum_const_zero, mul_zero]

/-- No nonzero deterministic shift can survive for a kernel with
continuous features, even though the trace need not vanish for an
arbitrary kernel. Conversely a zero kernel gives exact cancellation
at every horizon on the same stream. -/
theorem constant_iff (hiid : IsIIDSample q Xs P) (hv : Measurable v) (hf : K.Factors v)
    (hui : UniformIntegrable (fun n ω => K.statistic Xs (n, ω)) 1 P) (a : ℝ) :
    Tendsto (K.statistic Xs) (inProbability P) (𝓝 a) ↔
      uncurry K.val =ᵐ[q.prod q] 0 ∧ a = 0 := by
  constructor
  · intro h
    obtain ⟨hz, ha⟩ := K.identify hiid hui h
    obtain ⟨S, hs, he⟩ := K.square hv hf hz
    refine ⟨hz, ha.symm.trans ?_⟩
    exact integral_eq_zero_of_ae (Eventually.mono hs fun x hx => he x hx x hx)
  rintro ⟨hz, rfl⟩
  obtain ⟨S, hs, he⟩ := K.square hv hf hz
  have hh := K.on_stream hiid.measurePreserving hs he
  exact tendsto_const_nhds.congr' (eventually_of_ae
    (.of_forall fun n => hh.mono fun _ e => (e n).symm))

section Feature

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  (L : V →L[ℝ] V →L[ℝ] ℝ) (s : ∀ a b, L a b = L b a)
  {u : X → V} (hm : Measurable u) (hi : MemLp u 2 q) (hz : ∫ x, u x ∂q = 0)

omit [CompleteSpace V] in
include hm in
private theorem measurable_feature :
    Measurable (fun p : X × X => L (u p.1) (u p.2)) := by
  have hf : Measurable (fun p : X × X => (u p.1, u p.2)) :=
    (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  exact L.continuous₂.measurable.comp hf

/-- Any symmetric bounded bilinear form on a centered L² feature map
induces an identifiable pair statistic. -/
def ofBilinear : PairKernel q where
  val x y := L (u x) (u y)
  symm x y := s _ _
  measurable := measurable_feature L hm
  diagonal := by
    have hh := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hi
    refine (hh.const_mul ‖L‖).mono'
      ((measurable_feature L hm).comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [sq, ← mul_assoc]
    exact L.le_opNorm₂ _ _
  pairs := by
    have h := (hi.integrable (by norm_num)).norm
    refine ((h.mul_prod h).const_mul ‖L‖).mono'
      (measurable_feature L hm).aestronglyMeasurable ?_
    filter_upwards with x
    rw [← mul_assoc]
    exact L.le_opNorm₂ _ _
  rows x := (L _).integrable_comp (hi.integrable (by norm_num))
  centered x := by rw [(L _).integral_comp_comm (hi.integrable (by norm_num)), hz, map_zero]

omit [MeasurableSpace Ω] in
theorem ofBilinear_statistic (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    let Z := (√x.1)⁻¹ • ∑ i ∈ Finset.range x.1, u (Xs i x.2)
    L Z Z = (ofBilinear L s hm hi hz).statistic Xs x := by
  dsimp only
  rw [L.map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    inv_pow, sq_sqrt (Nat.cast_nonneg _), map_sum L, sum_apply]
  simp only [map_sum]
  rfl

end Feature

end PairKernel
end Rati.SLT.Phase
