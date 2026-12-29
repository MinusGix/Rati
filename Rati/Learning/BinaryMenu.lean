/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryScores
import Rati.Learning.BinaryVector

/-!
# A prescribed number of randomized questions

Each person is assigned one question before any answers arrive.
Independent coins convert scores into probabilities. A single
allocation of link strength serves all scores simultaneously.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments Real

variable {Θ I D : Type*} [MetricSpace D] {Y U : ℕ → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)] {N : ℕ → ℕ}
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {p : Sequence Θ U} {F : Θ → D}

/-- Pointwise consistency from a list of possibly randomized questions. -/
def Questions (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (I : Type*) (F : Θ → D) :=
  ∃ (b : ∀ i, I → Channel (U i) Bool ℝ) (q : ∀ i, Fin (N i) → I)
    (R : Rule (fun i => Fin (N i) → Y i) D),
    Consistent (fun i x => receive (K i) (q i) (fun j => (p i x).bind (b i j).kernel)) F R

/-- Uniform consistency with the same protocol format. -/
def QuestionsUniform (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (I : Type*) (F : Θ → D) :=
  ∃ (b : ∀ i, I → Channel (U i) Bool ℝ) (q : ∀ i, Fin (N i) → I),
    Estimable (fun i x => receive (K i) (q i) (fun j => (p i x).bind (b i j).kernel)) F

theorem QuestionsUniform.pointwise (h : QuestionsUniform K p I F) : Questions K p I F := by
  obtain ⟨b, q, R, h⟩ := h
  exact ⟨b, q, R, h.consistent⟩

theorem Questions.adaptive (h : Questions K p I F) : Adaptive K p F := by
  obtain ⟨b, q, R, hr⟩ := h
  exact adaptive_of_questions (K := K) (p := p) (fun i j => b i (q i j)) hr

theorem Menu.questions (h : Menu K p I F) : QuestionsUniform K p I F := by
  obtain ⟨b, q, hr⟩ := h
  refine ⟨fun i j => Channel.ofDet (b i j), q, ?_⟩
  simp only [Panel.Survey.bind_question]
  exact hr

theorem QuestionsUniform.transfer [Fintype I] [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    {g : I → Θ → ℝ} (h : QuestionsUniform K p I (fun x j => g j x))
    (hg : ∀ j, Continuous (g j)) (hf : Continuous F)
    (hd : ∀ x y, (∀ j, g j x = g j y) → F x = F y) : QuestionsUniform K p I F := by
  obtain ⟨b, q, R, hu⟩ := h
  refine ⟨b, q, Estimable.of_tests hg (fun j => ⟨fun i w => R i w j, ?_⟩) hf hd⟩
  intro ε hε δ hδ
  filter_upwards [hu ε hε δ hδ] with i hi x
  exact (ProbDist.chance_mono _ (fun w hw => hw.trans (dist_le_pi_dist _ _ j))).trans (hi x)

theorem SmallScores.questions [Fintype I] [Nonempty I] {g : I → Θ → ℝ}
    (h : ∀ j, SmallScores K p (g j)) (hs : Tendsto (fun i => total (K i)) atTop atTop) :
    QuestionsUniform K p I (fun x j => g j x) := by
  let _ : ∀ i, Nonempty (Channel (U i) Bool ℝ) := fun i => ⟨Channel.ofDet fun _ => false⟩
  refine estimate_menu (fun i (b : Channel (U i) Bool ℝ) x => (p i x).bind b.kernel) hs ?_
  intro j ε hε B hB
  let δ := min (ε / 2) (ε / (4 * √B))
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ ε / 2 := min_le_left _ _
  have h₂ := (le_div_iff₀ (by positivity : 0 < 4 * √B)).mp
    (show δ ≤ ε / (4 * √B) from min_le_right _ _)
  filter_upwards [h j δ hδ, hs.eventually (eventually_ge_atTop B)] with i hi he
  obtain ⟨t, ht, hu⟩ := hi
  have hp := hB.trans_le he
  let u := δ * √(total (K i))
  let r := √B / √(total (K i))
  have hr : r ∈ Ioc (0 : ℝ) 1 :=
    ⟨by unfold r; positivity, (div_le_one (by positivity)).mpr (sqrt_le_sqrt he)⟩
  have hR : 0 < 2 * u := by unfold u; positivity
  have hv (w) : t w ∈ Icc (-u) (-u + 2 * u) := by
    rw [show -u + 2 * u = u by ring]
    exact abs_le.mp (ht w)
  have er : 2 * u * r ≤ ε / 2 := by
    unfold u r
    field_simp
    linarith only [h₂]
  refine ⟨ask hR hv, r, fun z => -u + 2 * u * z, hr, ?_, fun x z hz => ?_⟩
  · unfold r
    rw [div_pow, sq_sqrt hB.le, sq_sqrt hp.le, div_mul_cancel₀ _ hp.ne']
  rw [ask_true, ← mul_lt_mul_iff_right₀ hR, ← abs_of_pos hR, ← abs_mul, abs_of_pos hR,
    mul_sub, mul_div_cancel₀ _ hR.ne'] at hz
  have e : |-u + 2 * u * z - (p i x).expect t| < 2 * u * r := by
    convert hz using 2
    ring
  linarith only [e, er, h₁, hu x, abs_sub_le (-u + 2*u*z) ((p i x).expect t) (g j x)]

end Rati.Learning.BinaryLink
