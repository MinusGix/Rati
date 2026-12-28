/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SupportAnswers
import Rati.Learning.SafeStopping

/-!
# Exact stopping with zero probability of a wrong answer

At a realized law even a positive chance of stopping is enough to
characterize the problem. Whenever possible the earliest safe answer
arrives with an exponential tail.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {K : Channel Θ E ℝ} {f : Θ → A} {C : Regions E A} {D : Decision E A}
  {θ : Θ} {m : ℕ}

theorem Confidence.support (h : Confidence K f C 0)
    (hr : 0 < C.resolution (K θ) m) : Short m (supportAnswers K f (K θ)) := by
  by_contra hn
  apply not_le.mpr hr
  rw [Regions.resolution, PrefixEvent.ever_zero_iff]
  rintro n w hw ⟨_,s,hs,hsub⟩
  exact hn ⟨⟨f θ,mem_supportAnswers K f θ⟩,s,hs,
    (support_subset hw).trans (((confidence_zero_iff K f C).mp h n w).trans hsub)⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem support_resolves (h : Short m (supportAnswers K f (K θ))) :
    ((possible K f).narrows m).Exponential (K θ) :=
  (possible_exponential K f (K θ)).mono fun n w he => by
    rwa [Regions.narrows,show possible K f n w = _ from he]

theorem zero_resolution_iff (K : Channel Θ E ℝ) (f : Θ → A) (θ : Θ) (m : ℕ) :
    (∃ C : Regions E A, Confidence K f C 0 ∧ 0 < C.resolution (K θ) m) ↔
      Short m (supportAnswers K f (K θ)) :=
  ⟨fun ⟨_,h,hr⟩ => h.support hr,
    fun h => ⟨_,confidence_possible K f,by
      rw [Regions.resolution,(support_resolves h).ever]
      exact zero_lt_one⟩⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem support_one (K : Channel Θ E ℝ) (f : Θ → A) (θ : Θ) :
    Short 1 (supportAnswers K f (K θ)) ↔ ∀ u, SupportLE (K θ) (K u) → f θ = f u := by
  rw [short_one]
  constructor
  · rintro ⟨a,ha⟩ u hu
    have hθ := mem_supportAnswers K f θ
    have hu' : f u ∈ supportAnswers K f (K θ) := ⟨u,rfl,hu⟩
    rw [ha,mem_singleton_iff] at hθ hu'
    exact hθ.trans hu'.symm
  intro h
  refine ⟨f θ,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_supportAnswers K f θ))⟩
  rintro _ ⟨u,rfl,hu⟩
  exact (h u hu).symm

/-- The fastest zero-error rule gives a definite answer as soon as
there is just one possible answer. -/
def exactDecision (K : Channel Θ E ℝ) (f : Θ → A) : Decision E A :=
  (possible K f).decide

theorem safe_exact (K : Channel Θ E ℝ) (f : Θ → A) : Safe K f (exactDecision K f) 0 :=
  (confidence_possible K f).safe

theorem Safe.exact_earliest (h : Safe K f D 0) (θ : Θ) {n : ℕ} {w : Fin n → E}
    (hw : ((K θ).iid n) w ≠ 0) (hd : D.answers n w) :
    exactDecision K f n w = D n w := by
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hd
  have hs := (confidence_zero_iff K f D.regions).mp h.confidence n w
  simp only [Decision.regions,ha] at hs
  rw [exactDecision, ha, Regions.decide_some]
  have ht : f θ ∈ possible K f n w := ⟨θ,rfl,hw⟩
  have he : f θ = a := hs ht
  rw [he] at ht
  exact Subset.antisymm hs (singleton_subset_iff.mpr ht)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem exact_terminates (h : ∀ u, SupportLE (K θ) (K u) → f θ = f u) :
    (exactDecision K f).answers.Exponential (K θ) := by
  rw [exactDecision,Regions.decide_answers]
  exact support_resolves ((support_one K f θ).mpr h)

theorem zero_stopping_iff (K : Channel Θ E ℝ) (f : Θ → A) (θ : Θ) :
    (∃ D : Decision E A, Safe K f D 0 ∧ 0 < D.coverage (K θ)) ↔
      ∀ u, SupportLE (K θ) (K u) → f θ = f u := by
  refine ⟨fun ⟨D,h,hr⟩ => (support_one K f θ).mp
    (h.confidence.support (hr.trans_le (measureReal_mono D.answer_short))),fun h => ?_⟩
  exact ⟨_,safe_exact K f,by rw [Decision.coverage,(exact_terminates h).ever]; exact zero_lt_one⟩

end Rati.Learning.Classification
