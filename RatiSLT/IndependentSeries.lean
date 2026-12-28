/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Moments.Variance

/-!
# Almost sure convergence of independent, centered series

We need convergence of the ordered partial sums. Almost sure absolute
summability would be too strong for the cumulative design.
-/

namespace Rati.SLT
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- The partial sum through index n is a martingale for the natural
filtration of the observations. -/
theorem partial_sum_martingale (hm : ∀ i, StronglyMeasurable (X i))
    (hi : iIndepFun X P) (hint : ∀ i, Integrable (X i) P)
    (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0) :
    Martingale (fun n => ∑ i ∈ range (n + 1), X i) (Filtration.natural X hm) P := by
  refine martingale_of_condExp_sub_eq_zero_nat ?_ ?_ ?_
  · intro n
    refine Finset.stronglyMeasurable_sum _ fun i h => ?_
    exact (Filtration.stronglyAdapted_natural hm).stronglyMeasurable_le
      (Nat.le_of_lt_succ (mem_range.mp h))
  · exact fun n => integrable_finsetSum' _ fun i _ => hint i
  · intro n
    rw [sum_range_succ _ (n + 1), add_sub_cancel_left]
    simpa only [h0, Pi.zero_def] using hi.condExp_natural_ae_eq_of_lt hm (Nat.lt_succ_self n)

/-- Kolmogorov's criterion for independent centered real summands. -/
theorem ae_tendsto_sum_of_summable_variance (hm : ∀ i, StronglyMeasurable (X i))
    (hi : iIndepFun X P) (h₂ : ∀ i, MemLp (X i) 2 P)
    (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0) (hv : Summable (fun i => variance (X i) P)) :
    ∀ᵐ ω ∂P, ∃ c : ℝ, Tendsto (fun n => ∑ i ∈ range n, X i ω) atTop (𝓝 c) := by
  let S (n : ℕ) := ∑ i ∈ range (n + 1), X i
  have hint (i : ℕ) := (h₂ i).integrable one_le_two
  have hmart := partial_sum_martingale hm hi hint h0
  let V := ∑' i, variance (X i) P
  have hnorm (n : ℕ) : eLpNorm (S n) 1 P ≤ ENNReal.ofReal (1 + V) := by
    have hmem : MemLp (S n) 2 P := memLp_finsetSum' _ fun i _ => h₂ i
    have hsum := hmem.integrable one_le_two
    have hmean : (∫ ω, S n ω ∂P) = 0 := by
      simp only [S, Finset.sum_apply]
      rw [integral_finsetSum _ (fun i _ => hint i)]
      simp [h0]
    have hmom : (∫ ω, S n ω ^ 2 ∂P) ≤ V := by
      rw [← variance_of_integral_eq_zero hmem.aemeasurable hmean,
        show S n = ∑ i ∈ range (n + 1), X i from rfl,
        IndepFun.variance_sum (fun i _ => h₂ i) (fun i _ j _ h => hi.indepFun h)]
      exact hv.sum_le_tsum _ fun _ _ => variance_nonneg _ _
    rw [eLpNorm_one_eq_lintegral_eNorm hsum.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hsum]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      _ ≤ ∫ ω, (1 + S n ω ^ 2) ∂P := by
        refine integral_mono hsum.norm ((integrable_const _).add hmem.integrable_sq) fun ω => ?_
        rw [Real.norm_eq_abs]
        exact abs_le.mpr (by
          constructor <;> nlinarith [sq_nonneg (S n ω + 1), sq_nonneg (S n ω - 1)])
      _ ≤ _ := by
        rw [integral_add (integrable_const _) hmem.integrable_sq]
        simpa using add_le_add_right hmom 1
  have h := hmart.submartingale.exists_ae_tendsto_of_bdd
    (lt_of_le_of_lt (iSup_le hnorm) ENNReal.ofReal_lt_top)
  filter_upwards [h] with ω hω
  obtain ⟨c, hc⟩ := hω
  refine ⟨c, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  simpa only [Finset.sum_apply] using hc

/-- Kronecker's lemma with the weight after observing each term. The
sequence of weights may have flat stretches. -/
theorem normalized_sum_tendsto_zero {a b : ℕ → ℝ} {c : ℝ}
    (hp : ∀ n, 0 < b n) (hm : Monotone b) (ht : Tendsto b atTop atTop)
    (hs : Tendsto (fun n => ∑ i ∈ range n, (b (i + 1))⁻¹ * a i) atTop (𝓝 c)) :
    Tendsto (fun n => (∑ i ∈ range n, a i) / b n) atTop (𝓝 0) := by
  let A (n : ℕ) := ∑ i ∈ range n, a i
  let U (n : ℕ) := (∑ i ∈ range n, (b (i + 1))⁻¹ * a i) - c
  let E (n : ℕ) := A n - b n * U n
  have hE (n : ℕ) : E (n + 1) = E n - (b (n + 1) - b n) * U n := by
    unfold E A U
    rw [sum_range_succ, sum_range_succ, mul_sub, mul_add, ← mul_assoc (b (n + 1)) _ (a n),
      mul_inv_cancel₀ (hp _).ne']
    ring
  have hU : Tendsto U atTop (𝓝 0) := by simpa [U] using hs.sub_const c
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_zero_iff_abs_tendsto_zero _).mp
    hU |>.eventually (gt_mem_nhds hε'))
  have hbound (n : ℕ) (hn : N ≤ n) : |E n| ≤ |E N| + ε / 3 * b n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (mul_nonneg hε'.le (hp _).le)
    | succ n hn ih =>
      have hb : 0 ≤ b (n + 1) - b n := sub_nonneg.mpr (hm (Nat.le_succ n))
      rw [hE]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hb]
      have hn' : |U n| ≤ ε / 3 := (hN n hn).le
      linarith only [ih, mul_le_mul_of_nonneg_left hn' hb]
  have hl := (tendsto_const_nhds (x := |E N|)).div_atTop ht
  filter_upwards [eventually_ge_atTop N, hl.eventually (gt_mem_nhds hε')] with n hn hsmall
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hp n), div_lt_iff₀ (hp n)]
  change |A n| < _
  have hn' : |U n| < ε / 3 := hN n hn
  rw [show A n = E n + b n * U n by unfold E; ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos (hp n)]
  linarith only [hbound n hn, (div_lt_iff₀ (hp n)).mp hsmall,
    mul_lt_mul_of_pos_left hn' (hp n)]

/-- Variance paid at step i can be charged against the drop in the
reciprocal of the total weight. -/
theorem summable_scaled_increments {b : ℕ → ℝ} (hp : ∀ n, 0 < b n) (hm : Monotone b) :
    Summable (fun i => (b (i + 1))⁻¹ ^ 2 * (b (i + 1) - b i)) := by
  have hstep (i : ℕ) : (b (i + 1))⁻¹ ^ 2 * (b (i + 1) - b i) ≤
      (b i)⁻¹ - (b (i + 1))⁻¹ := by
    have h₀ := hp i
    have h₁ := hp (i + 1)
    field_simp
    nlinarith [sq_nonneg (b (i + 1) - b i)]
  refine summable_of_sum_range_le (c := (b 0)⁻¹)
    (fun i => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hm (Nat.le_succ i)))) fun n => ?_
  refine (sum_le_sum fun i _ => hstep i).trans ?_
  rw [sum_range_sub' (fun i => (b i)⁻¹)]
  exact sub_le_self _ (inv_nonneg.mpr (hp _).le)

/-- A strong law at an arbitrary deterministic information scale. -/
theorem ae_normalized_sum_tendsto_zero {b : ℕ → ℝ} (hp : ∀ n, 0 < b n)
    (hm : Monotone b) (ht : Tendsto b atTop atTop)
    (hX : ∀ i, StronglyMeasurable (X i)) (hi : iIndepFun X P)
    (h₂ : ∀ i, MemLp (X i) 2 P) (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0)
    (hv : ∀ i, variance (X i) P ≤ b (i + 1) - b i) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ range n, X i ω) / b n) atTop (𝓝 0) := by
  let Y (i : ℕ) (ω : Ω) := (b (i + 1))⁻¹ * X i ω
  have hmY (i : ℕ) : StronglyMeasurable (Y i) := (hX i).const_mul _
  have hiY : iIndepFun Y P :=
    hi.comp (fun i x => (b (i + 1))⁻¹ * x) fun _ => by fun_prop
  have h0Y (i : ℕ) : (∫ ω, Y i ω ∂P) = 0 := by
    unfold Y
    rw [integral_const_mul, h0 i, mul_zero]
  have hvY : Summable (fun i => variance (Y i) P) := by
    refine (summable_scaled_increments hp hm).of_nonneg_of_le
      (fun _ => variance_nonneg _ _) fun i => ?_
    unfold Y
    rw [variance_const_mul]
    exact mul_le_mul_of_nonneg_left (hv i) (sq_nonneg _)
  filter_upwards [ae_tendsto_sum_of_summable_variance hmY hiY
    (fun i => (h₂ i).const_mul _) h0Y hvY] with ω hω
  obtain ⟨c, hc⟩ := hω
  exact normalized_sum_tendsto_zero hp hm ht hc

end Rati.SLT
