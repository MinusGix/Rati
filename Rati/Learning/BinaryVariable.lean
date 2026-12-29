/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryPrepared
import Rati.Learning.SurveyLink

/-!
# Lists whose sizes vary arbitrarily between stages

Use the smallest recurrent size if one exists. Otherwise, allow
any fixed finite list for each desired level of accuracy.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments Panel.Survey

variable {Θ D : Type*} [MetricSpace D] {I U Y : ℕ → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)] {N : ℕ → ℕ}
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {p : Sequence Θ U} {F : Θ → D}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]

/-- Fit a fixed menu in the available slots, ignoring a finite
initial part of the sequence. -/
theorem QuestionsUniform.enlarge {J : Type*} [Fintype J]
    (h : QuestionsUniform K p J F)
    (hi : ∀ᶠ i in atTop, Fintype.card J ≤ Fintype.card (I i)) : Preassigned K p I F := by
  classical
  obtain ⟨b, q, R, e⟩ := h
  have step (i : ℕ) : ∃ (a : I i → Channel (U i) Bool ℝ) (r : Fin (N i) → I i),
      Fintype.card J ≤ Fintype.card (I i) → ∀ j, a (r j) = b i (q i j) := by
    by_cases h : Fintype.card J ≤ Fintype.card (I i)
    · obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le h
      exact ⟨Function.extend u (b i) (fun _ => Channel.ofDet fun _ => false), u ∘ q i,
        fun _ _ => u.injective.extend_apply _ _ _⟩
    exact ⟨fun _ => Channel.ofDet fun _ => false, fun _ => Classical.arbitrary (I i),
      fun he => (h he).elim⟩
  choose a r he using step
  refine ⟨a, r, R, fun ε hε δ hδ => ?_⟩
  filter_upwards [hi, e ε hε δ hδ] with i hi' h x
  simpa only [error, receive, he i hi'] using h x

/-- Every size occurring as an upper bound infinitely often suffices.
If the sizes diverge, one can increase precision as slowly as needed. -/
theorem preassigned_of_sizes
    (finite : ∀ k : ℕ, 0 < k → (∃ᶠ i in atTop, Fintype.card (I i) ≤ k) →
      QuestionsUniform K p (Fin k) F)
    (growing : Tendsto (fun i => Fintype.card (I i)) atTop atTop → Preassigned K p I F) :
    Preassigned K p I F := by
  classical
  let P (k : ℕ) := ∃ᶠ i in atTop, Fintype.card (I i) ≤ k
  by_cases h : ∃ k, P k
  · let k := Nat.find h
    have hk : P k := Nat.find_spec h
    obtain ⟨i, hi⟩ := hk.exists
    have hp : 0 < k := Fintype.card_pos.trans_le hi
    apply (finite k hp hk).enlarge
    simp only [Fintype.card_fin]
    by_contra! he
    exact (Nat.find_min h (show k-1 < k by omega)) (he.mono fun i hi => by omega)
  apply growing
  refine tendsto_atTop.mpr fun m => ?_
  by_contra! he
  exact h ⟨m, he.mono fun _ hi => hi.le⟩

/-- All assignments and all answers are deterministic. -/
def Planned (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (I : ℕ → Type*) (F : Θ → D) :=
  ∃ s : ∀ i, Plan (U i) (I i) (Y i) D (N i),
    Uniform (fun i x => (s i).transmit (K i) (p i x)) F (fun i => (s i).decode)

omit [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] in
theorem Planned.preassigned (h : Planned K p I F) : Preassigned K p I F := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun i j => Channel.ofDet ((s i).ask j), fun i => (s i).assign,
    fun i => (s i).decode, ?_⟩
  simp only [bind_question]
  exact hs

/-- Any diverging number of slots suffices for all targets
determined by readable statistics. -/
theorem Planned.of_tests [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    {J : Type*} {g : J → Θ → ℝ} (hg : ∀ j, Continuous (g j)) (he : ∀ j, Readable K p (g j))
    (hf : Continuous F) (h : ∀ x y, (∀ j, g j x = g j y) → F x = F y)
    (hi : Tendsto (fun i => Fintype.card (I i)) atTop atTop) : Planned K p I F := by
  classical
  have : Nonempty D := Nonempty.map F inferInstance
  apply uniform_select_law (J := fun i => Plan (U i) (I i) (Y i) D (N i))
    (fun i s x => s.transmit (K i) (p i x)) (fun _ s => s.decode)
  intro ε hε
  obtain ⟨s, r, hr, hd⟩ := finite_tests hg hf h hε
  let v := fun x (j : s) => g j.val x
  have hv : Continuous v := continuous_pi fun j => hg j.val
  obtain ⟨d, hd'⟩ := decode_features hv hd
  cases isEmpty_or_nonempty s with
  | inl a =>
    refine .of_forall fun i => ⟨⟨fun _ _ => false, fun _ => Classical.arbitrary _,
      fun _ => d 0⟩, fun x => ?_⟩
    have hx : dist (d 0) (F x) < ε :=
      hd' 0 x (by rw [show v x = 0 from Subsingleton.elim _ _, dist_self]; exact hr)
    exact (ProbDist.chance_zero _ (fun _ u => hx.not_ge u)).le.trans hε.le
  | inr a =>
    obtain ⟨b, q, R, hu⟩ := Readable.menu (fun j : s => he j.val)
    filter_upwards [hu r hr ε hε, hi.eventually (eventually_ge_atTop (Fintype.card s))]
      with i h₁ h₂
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h₂
    let t := Function.extend e (b i) (fun _ _ => false)
    refine ⟨⟨t, e ∘ q i, fun w => d (R i w)⟩, fun x => ?_⟩
    simp only [Plan.transmit, receive, t, Function.comp_apply, e.injective.extend_apply]
    refine (ProbDist.chance_mono _ ?_).trans (h₁ x)
    exact fun w hw => le_of_not_gt fun he => hw.not_gt (hd' _ x he)

end Rati.Learning.BinaryLink
