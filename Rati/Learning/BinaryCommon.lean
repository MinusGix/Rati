/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryScores
import Rati.Learning.EstimableFeatures

/-!
# A stage-dependent common question with independent private coins

The same question is asked of every participant in a stage. Its
answer may be randomized, the transmission channels can differ, and
the rule for the next stage is free to change.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments Real

variable {Θ : Type*} {Y U : ℕ → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)]
    {N : ℕ → ℕ} {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {p : Sequence Θ U} {f g : Θ → ℝ}
variable {D : Type*} [MetricSpace D] {F : Θ → D}

/-- One common randomized question and pointwise consistency. -/
def OneQuestion (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (p : Sequence Θ U) (F : Θ → D) :=
  ∃ (Q : ∀ i, Channel (U i) Bool ℝ) (R : Rule (fun i => Fin (N i) → Y i) D),
    Consistent (fun i x => replies (K i) ((p i x).bind (Q i).kernel)) F R

/-- One common randomized question and uniform consistency. -/
def OneUniform (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (p : Sequence Θ U) (F : Θ → D) :=
  ∃ Q : ∀ i, Channel (U i) Bool ℝ,
    Estimable (fun i x => replies (K i) ((p i x).bind (Q i).kernel)) F

theorem OneUniform.pointwise (h : OneUniform K p F) : OneQuestion K p F := by
  obtain ⟨Q, R, hr⟩ := h
  exact ⟨Q, R, hr.consistent⟩

theorem OneQuestion.adaptive (h : OneQuestion K p F) : Adaptive K p F := by
  obtain ⟨Q, R, hr⟩ := h
  exact adaptive_of_questions (fun i _ => Q i) hr

theorem OneUniform.transfer [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    (h : OneUniform K p f) (hc : Continuous f) (hf : Continuous F)
    (hd : ∀ x y, f x = f y → F x = F y) : OneUniform K p F := by
  obtain ⟨Q, he⟩ := h
  exact ⟨Q, Estimable.of_tests (I := Unit) (fun _ => hc) (fun _ => he) hf
    fun x y e => hd x y (e ())⟩

/-- Linearly rescale each score into a probability and flip a coin.
The decoding error is controlled uniformly in x. -/
theorem SmallScores.one (h : SmallScores K p f)
    (hs : Tendsto (fun i => total (K i)) atTop atTop) : OneUniform K p f := by
  let J (i : ℕ) := Channel (U i) Bool ℝ × ℝ × ℝ
  let _ : ∀ i, Nonempty (J i) := fun _ => ⟨Channel.ofDet (fun _ => false), 0, 1⟩
  let A (i : ℕ) (j : J i) (x : Θ) := replies (K i) ((p i x).bind j.1.kernel)
  let d (i : ℕ) (j : J i) := recover (K i) j.2.1 j.2.2
  suffices ∃ j : ∀ i, J i, Uniform (fun i => A i (j i)) f (fun i => d i (j i)) by
    obtain ⟨j, hj⟩ := this
    exact ⟨fun i => (j i).1, _, hj⟩
  apply uniform_select_law A d
  intro ε hε
  obtain ⟨B, hB, hb⟩ := tail_threshold 1 hε
  rw [one_mul] at hb
  let δ := min (ε / 2) (ε / (4 * √B))
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ ε / 2 := min_le_left _ _
  have h₂ := (le_div_iff₀ (by positivity : 0 < 4 * √B)).mp
    (show δ ≤ ε / (4 * √B) from min_le_right _ _)
  filter_upwards [h δ hδ, hs.eventually (eventually_ge_atTop B)] with i hi he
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
  refine ⟨⟨ask hR hv, -u, 2 * u⟩, fun x => ?_⟩
  have e := recover_tail (K i) (p i x) hR hv hr hp
  rw [neg_mul, show r ^ 2 * total (K i) = B by
    unfold r; rw [div_pow, sq_sqrt hB.le, sq_sqrt hp.le, div_mul_cancel₀ _ hp.ne']] at e
  refine (ProbDist.chance_mono _ ?_).trans (e.trans hb.le)
  intro w hw
  change ε ≤ dist (recover (K i) (-u) (2 * u) w) (f x) at hw
  rw [Real.dist_eq] at hw
  linarith only [hw, er, h₁, hu x, abs_sub_le (recover (K i) (-u) (2 * u) w)
    ((p i x).expect t) (f x)]

end Rati.Learning.BinaryLink
