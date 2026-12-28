/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Resolution

/-!
# Answering or continuing to sample

A procedure may answer at any prefix. Charge a stream once if any
definite answer is wrong. In particular a user may take the first answer
or select a later one.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A : Type*}

/-- A definite answer or a request for more observations. -/
abbrev Decision (E A : Type*) := Reports E (Option A)

namespace Decision

variable (D : Decision E A)

def answers : PrefixEvent E := fun n w => D n w ≠ none

def wrong (a : A) : PrefixEvent E := fun n w => ∃ b, D n w = some b ∧ b ≠ a

def regions : Regions E A := fun n w =>
  match D n w with
  | none => univ
  | some a => {a}

theorem wrong_eq (a : A) : D.wrong a = D.regions.excludes a := by
  funext n w
  apply propext
  unfold Regions.excludes wrong regions
  cases D n w <;> simp [ne_comm]

theorem answer_short : D.answers.ever ⊆ (D.regions.narrows 1).ever := by
  apply PrefixEvent.ever_mono
  intro n w hw
  rw [Regions.narrows,short_one]
  unfold answers at hw
  unfold regions
  cases he : D n w with
  | none => exact (hw he).elim
  | some a => exact ⟨a,rfl⟩

/-- Probability that a definite answer is ever given. -/
def coverage [Fintype E] [MeasurableSpace E] (p : ProbDist E ℝ) :=
  p.stream.real D.answers.ever

end Decision

open Classical in
/-- Report the unique answer precisely when the set is a singleton. -/
def Regions.decide (C : Regions E A) : Decision E A := fun n w =>
  if h : ∃ a, C n w = {a} then some h.choose else none

theorem Regions.decide_some {C : Regions E A} {n : ℕ} {w : Fin n → E} {a : A} :
    C.decide n w = some a ↔ C n w = {a} := by
  classical
  unfold decide
  split
  · rename_i h
    exact ⟨fun he => (Option.some.inj he) ▸ h.choose_spec,fun ha =>
      congrArg some (singleton_injective (h.choose_spec.symm.trans ha))⟩
  rename_i h
  exact ⟨by simp,fun he => (h ⟨a,he⟩).elim⟩

theorem Regions.decide_answers (C : Regions E A) :
    C.decide.answers = C.narrows 1 := by
  funext n w
  apply propext
  rw [Decision.answers,Regions.narrows,short_one]
  simp only [ne_eq,← Option.isSome_iff_ne_none,Option.isSome_iff_exists,Regions.decide_some]

variable [Fintype E] [MeasurableSpace E] {K : Channel Θ E ℝ} {f : Θ → A} {δ : ℝ}
  {D : Decision E A} {C : Regions E A} {p : ProbDist E ℝ}

/-- Simultaneous control of all wrong answers during the investigation. -/
def Safe (K : Channel Θ E ℝ) (f : Θ → A) (D : Decision E A) (δ : ℝ) : Prop :=
  ∀ θ, (K θ).stream.real (D.wrong (f θ)).ever ≤ δ

theorem Safe.confidence (h : Safe K f D δ) : Confidence K f D.regions δ := by
  intro θ
  rw [← Decision.wrong_eq]
  exact h θ

theorem Confidence.safe (h : Confidence K f C δ) : Safe K f C.decide δ := by
  intro θ
  apply le_trans _ (h θ)
  refine measureReal_mono (PrefixEvent.ever_mono _ ?_)
  rintro n w ⟨b,hb,hn⟩
  rw [Regions.excludes, Regions.decide_some.mp hb]
  exact Ne.symm hn

theorem Safe.selected (h : Safe K f D δ) (θ : Θ) (τ : (ℕ → E) → ℕ) :
    (K θ).stream.real {x | ∃ a, D (τ x) (samplePrefix (τ x) x) = some a ∧ a ≠ f θ} ≤ δ := by
  apply le_trans _ (h θ)
  exact measureReal_mono fun x hx => ⟨τ x,hx⟩

variable [MeasurableSingletonClass E]

theorem Safe.coverage_le (h : Safe K f D δ) (hl : ¬ LocalMenu K f p 1) :
    D.coverage p ≤ 2 * δ := by
  apply (measureReal_mono (μ := p.stream) D.answer_short).trans
  simpa [Regions.resolution, one_add_one_eq_two] using h.confidence.resolution_le_succ hl

theorem Safe.coverage_infinite (h : Safe K f D δ) (hl : ∀ m, ¬ LocalMenu K f p m) :
    D.coverage p ≤ δ :=
  (measureReal_mono (μ := p.stream) D.answer_short).trans
    (h.confidence.resolution_le_of_infinite hl 1)

theorem Safe.coverage_finite (h : Safe K f D δ) {k : ℕ}
    (hk : 1 < k) (hl : ¬ LocalMenu K f p (k-1)) :
    D.coverage p ≤ (k * δ) / ((k : ℝ) - 1) := by
  apply (measureReal_mono (μ := p.stream) D.answer_short).trans
  rw [le_div_iff₀' (sub_pos.mpr (by exact_mod_cast hk) : 0 < (k : ℝ) - 1)]
  simpa [Regions.resolution] using h.confidence.resolution_le hk hl

end Rati.Learning.Classification
