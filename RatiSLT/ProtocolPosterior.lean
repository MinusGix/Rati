/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProtocolRisk
import RatiSLT.ProbeMoments
import RatiSLT.WeakDesign

/-!
# Posterior recovery with feedback

Bounded experiments retain some prior uncertainty. Conversely, under
a sublevel law, growing strength suffices to learn the signal in mean
square. Neither argument treats the observations as independent given
the final list of multipliers.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Protocol
open Rati.Learning SingularLearningTheory MeasureTheory Filter Finset
open scoped Topology ENNReal

variable {n : ℕ} {A : Type*} [Fintype A] (P : Protocol n A)
  {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {g f : W → ℝ}
  {u l m : ℝ}

def meanCost (μ : Measure W) (S : Set W) (g f : W → ℝ) (u : ℝ) :=
  (P.law u).expect (P.cost μ S g f)

theorem cost_nonneg (hS : MeasurableSet S) (hg : ∀ w ∈ S, 0 ≤ g w) (f : W → ℝ) (x : A) :
    0 ≤ P.cost μ S g f x :=
  div_nonneg (setIntegral_nonneg hS fun w hw =>
    mul_nonneg (hg w hw) (likelihood_pos _ _ _).le) (integral_nonneg fun _ =>
      (likelihood_pos _ _ _).le)

theorem meanCost_nonneg (hS : MeasurableSet S) (hg : ∀ w ∈ S, 0 ≤ g w) (f : W → ℝ) (u : ℝ) :
    0 ≤ P.meanCost μ S g f u :=
  Finset.sum_nonneg fun x _ => mul_nonneg ((P.law u).nonneg x) (P.cost_nonneg hS hg f x)

private theorem path_comparison (hP : P.Bounded) (hu : |u| ≤ 1)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (x : A) :
    P.cost μ S g f x ≤ 1 ∧ posteriorMean μ S g (fun _ => 1) ≤
      Real.exp (2 * (2 * |P.score u x| + 2 * P.strength x)) * P.cost μ S g f x := by
  let L w := P.score u x * (f w - u) - divergence (P.design x) u (f w)
  let R := 2 * |P.score u x| + 2 * P.strength x
  have he (w : W) (hw : w ∈ S) : |L w| ≤ R := logRatio_bound (hP x) hu (hb w hw) _
  have hi := integrableOn_exp_of_le hS hμ (L := L)
    ((measurable_const.mul (hf.sub_const _)).sub (measurable_divergence hf _ _))
    (M := R) (fun w hw => (le_abs_self _).trans (he w hw))
  have hj := integrableOn_exp_of_le hS hμ (L := fun _ => 0) measurable_const
    (M := 0) (fun _ _ => le_rfl)
  unfold cost
  rw [designCost_eq_exp _ _ _ _ _ _ u]
  refine ⟨(posteriorMean_exp_mem hS hp hg hg' hi).2, ?_⟩
  have h := posteriorMean_exp_le (δ := R) hS hp hg hg' hj hi
    (fun w hw => by rw [zero_sub, abs_neg]; exact he w hw)
  simp only [Real.exp_zero] at h
  exact h

private theorem path_tilt (x : A) (u : ℝ) {K : ℝ} (hx : P.strength x ≤ K) :
    P.law u x * Real.exp (2 * (2 * |P.score u x| + 2 * P.strength x)) ≤
      Real.exp (12 * K) * (P.law (u + 4) x + P.law (u - 4) x) := by
  have ht (v : ℝ) (hv : (v - u) ^ 2 = 16) (hs : P.score u x * (v - u) = 4 * |P.score u x|) :
      P.law u x * Real.exp (2 * (2 * |P.score u x| + 2 * P.strength x)) ≤
      Real.exp (12 * K) * P.law v x := by
    rw [P.reweight u v, mul_left_comm, ← Real.exp_add]
    have hd : divergence (P.design x) u v ≤ P.strength x * (v - u) ^ 2 / 2 :=
      divergence_upper _ _ _
    rw [hv] at hd
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hd, hx, hs]))
      ((P.law u).nonneg x)
  rcases le_total 0 (P.score u x) with h | h
  · exact (ht (u + 4) (by ring) (by rw [abs_of_nonneg h]; ring)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ((P.law _).nonneg x)) (Real.exp_pos _).le)
  · exact (ht (u - 4) (by ring) (by rw [abs_of_nonpos h]; ring)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ((P.law _).nonneg x)) (Real.exp_pos _).le)

/-- Finite-sample lower bound for every nonnegative bounded decision
cost. It needs no sublevel law and the strength can be data dependent. -/
theorem weakMass_cost (hP : P.Bounded) (hu : |u| ≤ 1)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (K : ℝ) :
    P.weakMass u K ^ 2 * posteriorMean μ S g (fun _ => 1) ≤
      2 * Real.exp (12 * K) * P.meanCost μ S g f u := by
  let c := posteriorMean μ S g (fun _ => 1)
  have hc : 0 ≤ c := div_nonneg
    (setIntegral_nonneg hS fun w hw => mul_nonneg (hg' w hw).1 zero_le_one)
    (integral_nonneg fun _ => zero_le_one)
  have h₁ (x : A) := P.cost_nonneg (μ := μ) hS (g := g) (fun w hw => (hg' w hw).1) f x
  have h₂ (x : A) : 0 ≤ Real.exp (12 * K) * (P.law (u + 4) x + P.law (u - 4) x) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg ((P.law _).nonneg x) ((P.law _).nonneg x))
  have h₃ (x : A) := mul_nonneg ((P.law u).nonneg x) (h₁ x)
  have he (x : A) : ((if P.strength x ≤ K then P.law u x else 0) * Real.sqrt c) ^ 2 ≤
      Real.exp (12 * K) * (P.law (u + 4) x + P.law (u - 4) x) * (P.law u x * P.cost μ S g f x) := by
    rw [mul_pow, Real.sq_sqrt hc]
    by_cases hx : P.strength x ≤ K
    · rw [ite_eq_left hx]
      refine (mul_le_mul_of_nonneg_left
        (P.path_comparison hP hu hS hμ hp hg hg' hf hb x).2 (sq_nonneg _)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (P.path_tilt x u hx) (h₃ x))
      ring
    · rw [ite_eq_right hx, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul]
      exact mul_nonneg (h₂ x) (h₃ x)
  have hs := sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun x _ => h₂ x) (fun x _ => h₃ x) (fun x _ => he x)
  rw [← Finset.sum_mul, mul_pow, Real.sq_sqrt hc, ← Finset.mul_sum, Finset.sum_add_distrib,
    (P.law _).sum_eq_one, (P.law _).sum_eq_one, one_add_one_eq_two, mul_comm _ (2:ℝ)] at hs
  exact hs

private theorem scale_comparison {s B L A : ℝ} (hB : 0 ≤ B) (hA : 0 < A)
    (h : (2 + B) * L ≤ A * (1 + (2 + B)⁻¹ * s ^ 2)) :
    Real.sqrt (2 + B) * L ≤ 2 * A * (Real.exp (s ^ 2 / (2 * (B + 2))) *
      Real.sqrt (2 / (B + 2))) := by
  have ht : 0 < 2 + B := by linarith
  rw [add_comm B 2, ← mul_assoc, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc,
    le_div_iff₀ (by positivity), mul_right_comm, ← sq, Real.sq_sqrt ht.le]
  have hl := Real.add_one_le_exp (s ^ 2 / (2 * (2 + B)))
  have he : 1 + (2 + B)⁻¹ * s ^ 2 ≤ 2 * Real.exp (s ^ 2 / (2 * (2 + B))) := by
    rw [inv_mul_eq_div, show s ^ 2 / (2 + B) = 2 * (s ^ 2 / (2 * (2 + B))) by field_simp]
    linarith only [hl]
  refine h.trans ((mul_le_mul_of_nonneg_left he hA.le).trans ?_)
  rw [mul_left_comm A, ← mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2])

/-- The estimate uses a Gaussian mixture to control the score at the
random realized strength. The same constant works for all protocols. -/
theorem weighted_signal_bound (hu : |u| ≤ 1)
    (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ} {A : Type*} [Fintype A] (P : Protocol n A), P.Bounded →
      (P.law u).expect (fun x => Real.sqrt (2 + P.strength x) *
        P.cost μ S (fun w => (f w - u) ^ 2) f x) ≤ C := by
  obtain ⟨a, ha, he⟩ := signal_cost_bound hu h hS hμ hf hb
  refine ⟨2 * a, by positivity, ?_⟩
  intro n A _ P hP
  have hbound (x : A) := scale_comparison (P.strength_nonneg x) ha
    (he (P.design x) (hP x) (P.actions x))
  have ht := (P.law u).expect_mono hbound
  rw [ProbDist.expect_const_mul] at ht
  exact ht.trans (mul_le_of_le_one_right (by positivity) (P.score_mixture u (by norm_num)))

variable {E : ℕ → Type*} [∀ n, Fintype (E n)] {Q : ∀ n, Protocol n (E n)}

/-- Learning any bounded nonnegative decision cost with positive prior
mean, in the sense of driving it to zero, requires growing strength. -/
theorem grows_of_meanCost (hQ : ∀ n, (Q n).Bounded) (hu : |u| ≤ 1)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hc : 0 < posteriorMean μ S g (fun _ => 1))
    (ht : Tendsto (fun n => (Q n).meanCost μ S g f u) atTop (𝓝 0)) : Grows Q u := by
  intro K hK
  have he := (ht.const_mul (2 * Real.exp (12 * K))).div_const (posteriorMean μ S g (fun _ => 1))
  rw [mul_zero, zero_div] at he
  have hs : Tendsto (fun n => (Q n).weakMass u K ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => sq_nonneg _)
      (fun n => (le_div_iff₀ hc).mpr
        ((Q n).weakMass_cost (hQ n) hu hS hμ hp hg hg' hf hb K))
  simpa only [Real.sqrt_zero, Real.sqrt_sq ((Q _).weakMass_nonneg _ _)] using hs.sqrt

theorem Grows.mean_signal {v : ℝ} (hG : Grows Q v) (hQ : ∀ n, (Q n).Bounded)
    (hu : |u| ≤ 1) (h : HasLLCExponentsOn μ S (fun w => (f w - u) ^ 2) l m)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    Tendsto (fun n => (Q n).meanCost μ S (fun w => (f w - u) ^ 2) f u) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := weighted_signal_bound hu h hS hμ hf hb
  let g := fun w => (f w - u) ^ 2
  have hg (w : W) (hw : w ∈ S) : (1 / 4) * g w ∈ Set.Icc (0 : ℝ) 1 := by
    have hs := (abs_sub (f w) u).trans (add_le_add (hb w hw) hu)
    unfold g
    rw [← sq_abs]
    exact ⟨by positivity, by nlinarith [abs_nonneg (f w - u)]⟩
  have hbound (n : ℕ) (x : E n) : 0 ≤ (Q n).cost μ S g f x ∧ (Q n).cost μ S g f x ≤ 4 := by
    refine ⟨(Q n).cost_nonneg hS (fun _ _ => sq_nonneg _) f x, ?_⟩
    have hl := ((Q n).path_comparison (hQ n) hu hS hμ hp (by unfold g; fun_prop) hg hf hb x).1
    unfold cost designCost at hl ⊢
    rw [posteriorMean_const_mul] at hl
    linarith only [hl]
  refine tendsto_order.mpr ⟨fun _ h' => Eventually.of_forall fun n =>
    h'.trans_le ((Q n).meanCost_nonneg hS (fun _ _ => sq_nonneg _) f u), ?_⟩
  intro ε hε
  obtain ⟨K, hK, hc⟩ := exists_cutoff (half_pos hε) C
  filter_upwards [((hG.at_signal u) K hK).eventually (gt_mem_nhds
    (by positivity : 0 < ε / 8))] with n hn
  exact ((Q n).mean_le_weakMass (hbound n) (hC _ (hQ n)) hK).trans_lt
    (by linarith only [hn, hc])

end Rati.SLT.DiscountProbe.Protocol
