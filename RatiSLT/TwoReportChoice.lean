/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportFull
import RatiSLT.BatchVariance

/-!
# A finite collection of common questions can be strictly weaker

The choice may change arbitrarily between stages. If the available
tables form any fixed finite set, one is used on a subsequence.
This restricts even pointwise consistent decisions to functions of
one of the two moments. Independent private coins with changing
probabilities let a single common table measure their sum.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {D : Type*} [MetricSpace D] {F : Population → D}

def changing (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (d : ℕ → ℝ)
    (Q : ℕ → Question) : Sequence Population (fun i => Fin (N i) → Y i) :=
  fun i => survey L d (Q i) i

theorem finite_tables (hs : Vanishing (design N d)) (hf : Continuous F)
    {I : Type*} [Finite I] (Q : I → Question) (j : ℕ → I) {R}
    (h : Consistent (changing L d (Q ∘ j)) F R) : Depends F 1 ∨ Depends F 2 := by
  have he : ∃ a, ∃ᶠ i in atTop, j i = a := by
    by_contra! hh
    obtain ⟨i, hi⟩ := (eventually_all.mpr hh).exists
    exact hi (j i) rfl
  obtain ⟨a, ha⟩ := he
  have hx (n : ℕ) : ∃ i, n ≤ i ∧ j i = a := by
    obtain ⟨i, hi, hn⟩ := (ha.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨i, hn, hi⟩
  choose φ hφ hj using hx
  have ht := tendsto_atTop_mono hφ tendsto_id
  have hv : Vanishing (design (N ∘ φ) (d ∘ φ)) :=
    ⟨ht.eventually hs.positive, hs.limit.comp ht⟩
  have hc : Consistent (survey (N := N ∘ φ) (Y := fun i => Y (φ i))
      (fun i => L (φ i)) (d ∘ φ) (Q a)) F (fun i => R (φ i)) := by
    have h' := h.subsequence ht
    simp only [changing, Function.comp_apply, hj] at h'
    exact h'
  by_cases h₁ : linear (Q a) = 0
  · by_cases h₂ : quadratic (Q a) = 0
    · exact .inl fun μ ν _ => flat h₁ h₂ hc μ ν
    exact .inr fun _ _ => (tracks_second h₁ h₂).determines hv (by decide) hf hc
  exact .inl fun _ _ => (tracks_mean h₁).determines hv (by decide) hf hc

/-- All deterministic questions about two actions form a finite set. -/
theorem changing_deterministic (hs : Vanishing (design N d)) (hf : Continuous F)
    (b : ℕ → Row 2 → Bool) {R}
    (h : Consistent (changing L d (fun i => Channel.ofDet (b i))) F R) :
    Depends F 1 ∨ Depends F 2 :=
  finite_tables hs hf Channel.ofDet b h

def combined (μ : Population) := moment 1 μ + moment 2 μ

theorem continuous_combined : Continuous combined :=
  (continuous_moment 1).add (continuous_moment 2)

theorem combined_neither : ¬ (Depends combined 1 ∨ Depends combined 2) := by
  rintro (h | h)
  · have he := h extremes (point zeroSignal) (by simp [extremes_mean, point_moment, zeroSignal])
    norm_num [combined, extremes_mean, extremes_second, point_moment, zeroSignal] at he
  have he := h (point high) (point low) (by norm_num [point_moment, high, low])
  norm_num [combined, point_moment, high, low] at he

theorem combined_one (hs : Vanishing (design N d)) (he : LinkEnough (design N d) L 2) :
    OneUniform L (design N d).individual combined := by
  have ha : LinkAvailable (design N d) L 2 := ⟨.of_forall fun _ => le_rfl, he⟩
  have h₁ := SmallScores.of_bias ((ha.lower (show 1 ≤ 2 by decide)).calibrated hs (by decide))
  have h₂ := SmallScores.of_bias (ha.calibrated hs (by decide))
  exact (h₁.add h₂).one he.grows

theorem combined_no_finite (hs : Vanishing (design N d))
    {I : Type*} [Finite I] (Q : I → Question) (j : ℕ → I) :
    ¬ ∃ R, Consistent (changing L d (Q ∘ j)) combined R :=
  fun ⟨_, h⟩ => combined_neither (finite_tables hs continuous_combined Q j h)

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
