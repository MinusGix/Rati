/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ActionCriterion

/-! # Acting correctly at almost every parameter

Compact pieces of the graph of all action losses make the losses
continuous coordinates, even when the original functions are only
measurable. A common optimal action on each feature fiber of a set
of prior probability one suffices for one rule at almost every truth.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ B I : Type*} [Finite B] [Nonempty B]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}
    {f : I → Θ → ℝ} {L : Θ → B → ℝ}
open MeasureTheory

variable [MeasurableSpace Θ] {π : Measure Θ}

def AECommonAction (π : Measure Θ) (f : I → Θ → ℝ) (L : Θ → B → ℝ) : Prop :=
  ∃ s : Set Θ, MeasurableSet s ∧ π sᶜ = 0 ∧ CommonActionOn f L s

omit [Nonempty B] in
theorem Transfers.ae_common (ht : Transfers P f) (hn : ∀ x a, 0 ≤ L x a)
    {u : ℕ → ℕ} {R : Rule A B}
    (h : ∀ᵐ x ∂π, Tendsto (fun i => actionLoss P L R (u i) x) atTop (𝓝 0)) :
    AECommonAction π f L := by
  obtain ⟨s, hs, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  exact ⟨sᶜ, hm.compl, by rwa [compl_compl], ht.common (u := u) (R := R) hn
    fun _ hw => by_contra fun he => hw (hs he)⟩

variable [TopologicalSpace Θ] [T2Space Θ] [IsFiniteMeasure π]
    [OpensMeasurableSpace (Θ × (B → ℝ))]
    [(π.map (fun x => (x, L x))).InnerRegularCompactLTTop]

theorem AECommonAction.acts (h : AECommonAction π f L)
    (hf : ∀ j, Continuous (f j)) (he : ∀ j, Estimable P (f j))
    (hl : Measurable L) {M : ℝ} (hm : 0 ≤ M)
    (hn : ∀ x a, 0 ≤ L x a) (hb : ∀ x a, L x a ≤ M) :
    ∃ R : Rule A B, ∀ᵐ x ∂π, Tendsto (fun n => actionLoss P L R n x) atTop (𝓝 0) := by
  let _ := Fintype.ofFinite B
  obtain ⟨s, hs, hs', h⟩ := h
  obtain ⟨K, hk, hz, ha⟩ := graph_exhaustion hl hs hs'
  let Q (j : ℕ) : Sequence (K j) A := fun n z => P n z.val.1
  let F (j : ℕ) (l : I) (z : K j) := f l z.val.1
  let C (j : ℕ) (z : K j) := z.val.2
  have hv (j l) : Estimable (Q j) (F j l) := by
    obtain ⟨R, hu⟩ := he l
    exact ⟨R, fun ε hε δ hδ => (hu ε hε δ hδ).mono fun i hi z => hi z.val.1⟩
  have hc (j) : CommonActionOn (F j) (C j) univ := by
    intro x _
    obtain ⟨a, ha⟩ := h _ (hz j _ x.property).1
    refine ⟨a, fun y _ hy => ?_⟩
    change y.val.2 a = 0
    rw [(hz j _ y.property).2]
    exact ha _ (hz j _ y.property).1 hy
  have hu (j) : ∃ R, ActsUniformly (Q j) (C j) R := by
    have : CompactSpace (K j) := isCompact_iff_compactSpace.mp (hk j)
    refine (hc j).uniform (fun l => (hf l).comp continuous_subtype_val.fst) (hv j)
      (fun a => (continuous_apply a).comp continuous_subtype_val.snd) hm ?_
    intro z a
    change z.val.2 a ≤ M
    rw [(hz j _ z.property).2]
    exact hb _ _
  choose R hR using hu
  let r (j : ℕ) := 1 / ((j : ℝ) + 1)
  obtain ⟨u, ht, hr⟩ := slow_selection fun j =>
    hR j _ (by unfold r; positivity : 0 < r j)
  refine ⟨fun n => R (u n) n, ?_⟩
  filter_upwards [ha] with x hx
  have ht' : Tendsto (fun n => r (u n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  refine squeeze_zero' (.of_forall fun n =>
    Finset.sum_nonneg fun w _ => mul_nonneg ((P n x).nonneg w) (hn _ _)) ?_ ht'
  filter_upwards [ht.eventually hx, hr] with n hn hr'
  exact hr' ⟨(x, L x), hn⟩

end Rati.Learning.Experiments
