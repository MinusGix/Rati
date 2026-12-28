/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinarySurvival
import RatiSLTExamples.HistoryTest

/-!
# Which parts of a power-law mixture remain visible under fair data?

The parameters can be arbitrary and dependent. A candidate survives
in the sense of positive limiting relative evidence precisely via
positive prior mass on zero signal or speeds above 1 / 2. This classifies
posterior costs whenever the denominator has positive limiting evidence.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Rati.Learning BinaryEvidence MeasureTheory SingularLearningTheory Set Filter
open scoped Topology

variable {W : Type*} {f α g : W → ℝ}

def sequence (f α : W → ℝ) (w : W) (i : ℕ) := decay (α w) (i + 1) * f w

def visible (f α : W → ℝ) := {w | f w = 0 ∨ 1 / 2 < α w}

theorem visible_summable {w : W} (hw : w ∈ visible f α) :
    Summable fun i => sequence f α w i ^ 2 := by
  rcases hw with h | h
  · simp [sequence, h]
  have hs : Summable (fun i => decay (α w) i ^ 2) := by
    by_contra hn
    exact h.not_ge ((cumulative_decay_diverges_iff _).mp ((cumulative_diverges_iff _).mpr hn))
  have ht := (summable_nat_add_iff 1).mpr hs
  simp only [sequence, mul_pow]
  exact ht.mul_right _

variable [MeasurableSpace W] {μ : Measure W} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool}
  (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
  (hf : Measurable f) (ha : Measurable α)
  (hb : ∀ᵐ w ∂μ, |f w| ≤ 1 ∧ 0 ≤ α w)

theorem sequence_measurable (hf : Measurable f) (ha : Measurable α) :
    Measurable (sequence f α) := by
  refine Measurable.of_eval fun i => ?_
  have hi : (0 : ℝ) < ↑(i + 1) := by positivity
  exact ((Real.continuous_const_rpow hi.ne').measurable.comp ha.neg).mul hf

def evidence (μ : Measure W) (f α g : W → ℝ) (n : ℕ) (a : Row n) :=
  relative (weight μ (sequence f α) g) n a

def cost (μ : Measure W) (f α g : W → ℝ) (n : ℕ) (a : Row n) :=
  posteriorMean μ univ g (fun w => model (sequence f α) n w a)

include hiid hf ha hb

theorem evidence_limit (hg : Integrable g μ) (h₀ : 0 ≤ g) :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ), Tendsto (fun n => evidence μ f α g n (history X n ω)) atTop (𝓝 c) ∧
      (0 < c ↔ 0 < μ {w | 0 < g w ∧ w ∈ visible f α}) := by
  have hv := sequence_measurable hf ha
  by_cases h : 0 < μ {w | 0 < g w ∧ w ∈ visible f α}
  · have he := ae_positive_limit hiid hv hg h₀
      (h.trans_le (measure_mono fun w hw => ⟨hw.1, visible_summable hw.2⟩))
    filter_upwards [he] with ω hω
    obtain ⟨c, hc, ht⟩ := hω
    exact ⟨c, hc.le, ht, iff_of_true hc h⟩
  have hi : ∀ᵐ w ∂μ, ¬ (0 < g w ∧ w ∈ visible f α) := by
    rw [ae_iff]
    simpa only [not_not] using (not_lt.mp h).antisymm bot_le
  have hl : ∀ᵐ w ∂μ, 0 < g w →
      Tendsto (fun n => (model (sequence f α) n w).expect (accept n)) atTop (𝓝 0) := by
    filter_upwards [hi, hb] with w hw hu
    intro hp
    have h₁ : f w ≠ 0 := fun hz => hw ⟨hp, Or.inl hz⟩
    have h₂ : α w ≤ 1 / 2 := le_of_not_gt fun ht => hw ⟨hp, Or.inr ht⟩
    exact accept_alternative (w := (f w, α w)) ⟨abs_le.mp hu.1, hu.2, h₂⟩ h₁
  filter_upwards [ae_zero_of_test hiid hv hg h₀ accept_mem accept_fair hl] with ω hω
  exact ⟨0, le_rfl, hω, iff_of_false (lt_irrefl _) h⟩

/-- When some alternatives have finite energy, every nonnegative
integrable posterior report has a finite limit, and we know exactly
which reports go to zero. No independence in the prior is assumed. -/
theorem cost_limit [IsFiniteMeasure μ] (hs : 0 < μ (visible f α))
    (hg : Integrable g μ) (h₀ : 0 ≤ g) :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ), Tendsto (fun n => cost μ f α g n (history X n ω)) atTop (𝓝 c) ∧
      (0 < c ↔ 0 < μ {w | 0 < g w ∧ w ∈ visible f α}) := by
  have hd := ae_positive_limit hiid (sequence_measurable hf ha)
    (g := 1) (integrable_const _) (fun _ => zero_le_one)
    (hs.trans_le (measure_mono fun w hw => ⟨zero_lt_one, visible_summable hw⟩))
  filter_upwards [evidence_limit hiid hf ha hb hg h₀, hd] with ω hω hd'
  obtain ⟨c, hc, ht, he⟩ := hω
  obtain ⟨d, hp, hy⟩ := hd'
  refine ⟨c / d, div_nonneg hc hp.le, ?_, (div_pos_iff_of_pos_right hp).trans he⟩
  simp only [cost, posterior_eq]
  exact ht.div hy hp.ne'

end Rati.SLT.DiscountProbe.Ages
