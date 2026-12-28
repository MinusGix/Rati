/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Uniform

/-!
# Stochastic posterior costs

Compare empirical and population losses on one event for the whole parameter
region. Both the original and the cost-weighted integral obey Laplace bounds
on this event. No independence of the two integrals is needed.
-/

namespace Rati.SLT

open SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} {S : Set W} {μ : Measure W} {K g : W → ℝ} {l m l' m' : ℝ}

/-- Two-sided order in probability for a nonnegative statistic. For each
confidence level, fixed positive multiples bound the statistic for every
sufficiently large sample size with at least that confidence. Outer
probabilities allow exceptional sets defined by uncountable unions. -/
def HasRateInProbability (P : Measure Ω) (Y : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
    P {ω | ¬ (a * r n ≤ Y n ω ∧ Y n ω ≤ b * r n)} ≤ ENNReal.ofReal ε

/-- Changing a rate by factors bounded above and away from zero
eventually preserves both probability bounds. -/
theorem HasRateInProbability.of_comparable {Y : ℕ → Ω → ℝ} {r s : ℕ → ℝ}
    (h : HasRateInProbability P Y r) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hcmp : ∀ᶠ n in atTop, c * s n ≤ r n ∧ r n ≤ C * s n) :
    HasRateInProbability P Y s := by
  intro ε hε
  obtain ⟨a, ha, b, hb, he⟩ := h ε hε
  refine ⟨a * c, by positivity, b * C, by positivity, ?_⟩
  filter_upwards [he, hcmp] with n hn hn'
  refine le_trans (measure_mono ?_) hn
  intro ω hbad hgood
  apply hbad
  simp only [mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hn'.1 ha.le).trans hgood.1,
    hgood.2.trans (mul_le_mul_of_nonneg_left hn'.2 hb.le)⟩

/-- Transfer a two-sided order in probability along a deterministic Θ estimate. -/
theorem HasRateInProbability.of_isTheta
    {Y : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (h : HasRateInProbability P Y r) (he : r =Θ[atTop] s)
    (hr : ∀ᶠ n in atTop, 0 ≤ r n) (hs : ∀ᶠ n in atTop, 0 ≤ s n) :
    HasRateInProbability P Y s := by
  obtain ⟨a, ha, hl⟩ := he.2.exists_pos
  obtain ⟨b, hb, hu⟩ := he.1.exists_pos
  refine h.of_comparable (inv_pos.mpr ha) hb ?_
  filter_upwards [hl.bound, hu.bound, hr, hs] with n h₁ h₂ h₃ h₄
  simp only [Real.norm_eq_abs, abs_of_nonneg h₃, abs_of_nonneg h₄] at h₁ h₂
  exact ⟨(inv_mul_le_iff₀ ha).mpr h₁, h₂⟩

/-- The squared fluctuation of the *sum* scales at most as `n K` uniformly
on the region with high probability. `L` is the sample *average*. -/
def HasRelativeFluctuations (P : Measure Ω) (S : Set W) (K : W → ℝ)
    (L : ℕ → Ω → W → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D > (0 : ℝ), ∀ᶠ n in atTop,
    P {ω | ¬ ∀ w ∈ S, (n * L n ω w - n * K w) ^ 2 ≤ D * (n * K w)} ≤ ENNReal.ofReal ε

/-- A vanishing rate gives consistency against a fixed positive alternative. -/
theorem HasRateInProbability.below_threshold {Y : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (h : HasRateInProbability P Y r) (hr : Tendsto r atTop (nhds 0))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, P {ω | c ≤ Y n ω} ≤ ENNReal.ofReal ε := by
  obtain ⟨a, _, b, _, hb⟩ := h ε hε
  have ht : Tendsto (fun n => b * r n) atTop (nhds 0) := by
    simpa using hr.const_mul b
  filter_upwards [hb, ht.eventually (gt_mem_nhds hc)] with n hn hlt
  refine le_trans (measure_mono ?_) hn
  intro ω hω h'
  exact (not_lt.mpr (le_trans (show c ≤ Y n ω from hω) h'.2)) hlt

/-- The scale can depend on the design. It need not diverge, and the
observations need not be identically distributed. -/
theorem posteriorMean_rate {F : ℕ → Ω → W → ℝ} {t : ℕ → ℝ} {c C : ℝ}
    (h : HasLLCExponentsOn μ S K l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hf : μ S ≠ ⊤)
    (hf' : weightedPrior μ g S ≠ ⊤) (hF : ∀ n ω, Measurable (F n ω))
    (hc : 0 < c) (hC : 0 < C) (ht : ∀ᶠ n in atTop, 2 ≤ t n)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ᶠ n in atTop,
      P {ω | ¬ LikelihoodBounds S K (F n ω) c C D (t n)} ≤ ENNReal.ofReal ε) :
    HasRateInProbability P (fun n ω => posteriorMean μ S g (F n ω))
      (fun n => t n ^ (l - l') * Real.log (t n) ^ (m' - m)) := by
  intro ε hε
  obtain ⟨D, he⟩ := hbound ε hε
  obtain ⟨a, ha, b, hb, hcost⟩ :=
    uniform_posteriorMean_bounds h h' hS hg hg₀ hK h₀ hf hf' hc hC D
  refine ⟨a, ha, b, hb, ?_⟩
  filter_upwards [he, ht] with n hn ht'
  refine le_trans (measure_mono ?_) hn
  exact fun ω hbad hok => hbad (hcost _ ht' _ (hF n ω) hok)

/-- The decision rate survives random perturbations controlled relative
to the population loss. The same sample is used for both integrals. -/
theorem empiricalCost_rate {L : ℕ → Ω → W → ℝ}
    (h : HasLLCExponentsOn μ S K l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hf : μ S ≠ ⊤)
    (hf' : weightedPrior μ g S ≠ ⊤) (hL : ∀ n ω, Measurable (L n ω))
    (hrel : HasRelativeFluctuations P S K L) :
    HasRateInProbability P (fun n ω => gibbsCost μ S g (L n ω) n)
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) := by
  refine posteriorMean_rate (F := fun n ω w => Real.exp (-(n * L n ω w)))
    (t := fun n => n) h h' hS hg hg₀ hK h₀ hf hf' (fun n ω => by fun_prop)
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 2) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn using by exact_mod_cast hn
  intro ε hε
  obtain ⟨D, hD, he⟩ := hrel ε hε
  refine ⟨D, ?_⟩
  filter_upwards [he] with n hn
  refine le_trans (measure_mono ?_) hn
  intro ω hbad hgood
  apply hbad
  intro w hw
  have hsq := hgood w hw
  have hnk := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (h₀ w hw)
  rw [Real.exp_le_exp, Real.exp_le_exp]
  constructor <;> nlinarith [sq_nonneg (n * L n ω w - n * K w + D),
    sq_nonneg (n * L n ω w - n * K w - D)]

/-- The lower rate bound is necessary here. It rules out convergence to
zero on any subsequence where the deterministic comparison stays positive. -/
theorem HasRateInProbability.tendstoInMeasure_zero_iff [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (h : HasRateInProbability P Y r)
    (hr : ∀ᶠ n in atTop, 0 ≤ r n) :
    TendstoInMeasure P Y atTop (fun _ => 0) ↔ Tendsto r atTop (nhds 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  simp only [sub_zero, Real.norm_eq_abs]
  constructor
  · intro ht
    obtain ⟨a, ha, b, _, hab⟩ := h (1/3) (by norm_num)
    refine tendsto_order.mpr ⟨fun δ hδ => hr.mono fun _ hn => hδ.trans_le hn, ?_⟩
    intro δ hδ
    filter_upwards [hab, (ht _ (mul_pos ha hδ)).eventually (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/3))] with n hn hsmall
    by_contra! hlarge
    let A := {ω | ¬ (a * r n ≤ Y n ω ∧ Y n ω ≤ b * r n)}
    let B := {ω | a * δ ≤ |Y n ω|}
    have hA : P.real A ≤ 1/3 := ENNReal.toReal_le_of_le_ofReal (by norm_num) hn
    have hB : P.real B < 1/3 := hsmall
    have hu : A ∪ B = Set.univ := Set.eq_univ_of_forall fun ω => by
      by_cases hω : a * r n ≤ Y n ω ∧ Y n ω ≤ b * r n
      · exact Or.inr (((mul_le_mul_of_nonneg_left hlarge ha.le).trans hω.1).trans (le_abs_self _))
      · exact Or.inl hω
    have hu' := measureReal_union_le (μ := P) A B
    rw [hu, measureReal_def, measure_univ, ENNReal.toReal_one] at hu'
    linarith
  · intro ht δ hδ
    refine tendsto_order.mpr
      ⟨fun ε hε => Eventually.of_forall fun _ => hε.trans_le measureReal_nonneg, ?_⟩
    intro ε hε
    obtain ⟨a, ha, b, _, hab⟩ := h (ε / 2) (half_pos hε)
    have hb : Tendsto (fun n => b * r n) atTop (nhds 0) := by simpa using ht.const_mul b
    filter_upwards [hab, hr, hb.eventually (gt_mem_nhds hδ)] with n hn hnr hlt
    refine lt_of_le_of_lt (measureReal_mono ?_) (lt_of_le_of_lt
      (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hn) (half_lt_self hε))
    intro ω hω hgood
    have hy := (mul_nonneg ha.le hnr).trans hgood.1
    exact not_lt_of_ge (show δ ≤ |Y n ω| from hω)
      ((abs_of_nonneg hy).trans_lt (hgood.2.trans_lt hlt))

end Rati.SLT
