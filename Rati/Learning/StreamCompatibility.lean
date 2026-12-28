/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.StreamDeadlines

/-!
# Passing from equality to equivalence of stream laws

Every label approaching a parameter must be protected there, by
continuity at each finite deadline. Across procedures with summable
error budgets, each such label is eventually protected almost surely
under every equivalent law. A list resolving the question at arbitrarily
small budgets must therefore fit all these labels together.
-/

noncomputable section
namespace Rati.Learning.Classification

open Function Set Filter MeasureTheory ProbDist
open scoped Topology ENNReal

variable {Θ W E A : Type*} [TopologicalSpace W] {m : ℕ}
  {q : Θ → W} {f : Θ → A} {V : Set W}

def required (q : Θ → W) (f : Θ → A) (V : Set W) :=
  {a | ∃ v ∈ V, v ∈ closure (q '' {θ | f θ = a})}

theorem MenuAround.of_required (h : ∀ v ∈ V, MenuAround q f {v} m)
    {s : Finset A} (hs : s.card ≤ m) (ht : required q f V ⊆ ↑s) :
    MenuAround q f V m := by
  let B := q '' {θ | f θ ∉ s}
  refine ⟨(closure B)ᶜ, isClosed_closure.isOpen_compl, ?_, s, hs, ?_⟩
  · intro v hv he
    obtain ⟨U,hu,hm,t,_,hf⟩ := h v hv
    have hall : ∀ᶠ w in 𝓝 v, ∀ a ∈ t, w ∈ q '' {θ | f θ = a} → a ∈ s := by
      refine (eventually_all_finset t).mpr fun a _ => ?_
      by_cases ha : v ∈ closure (q '' {θ | f θ = a})
      · exact Eventually.of_forall fun _ _ => ht ⟨v,hv,ha⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ha] with w hw hx
      exact (hw (subset_closure hx)).elim
    apply mem_closure_iff_frequently.mp he
    filter_upwards [hall, hu.mem_nhds (hm (mem_singleton _))] with w hw hx
    rintro ⟨θ,hθ,rfl⟩
    exact hθ (hw (f θ) (hf θ hx) ⟨θ,rfl,rfl⟩)
  · intro θ hθ
    by_contra he
    exact hθ (subset_closure ⟨θ,he,rfl⟩)

variable [MeasurableSpace E] {P : W → Measure (ℕ → E)} [∀ w, IsProbabilityMeasure (P w)]
  {C : Regions E A} {δ : ℝ} {w : W}

theorem StreamConfidence.at_limit (h : StreamConfidence (P ∘ q) f C δ)
    (hc : PrefixContinuous P) {a : A} (ha : w ∈ closure (q '' {θ | f θ = a})) :
    (P w).real (C.excludes a).ever ≤ δ := by
  refine le_of_tendsto ((C.excludes a).deadline_limit (P w))
    (Eventually.of_forall fun n => ?_)
  have he : IsClosed {v | (P v).real ((C.excludes a).deadline n) ≤ δ} :=
    isClosed_le (hc n {r | (C.excludes a).byTime n r}) continuous_const
  refine closure_minimal ?_ he ha
  rintro _ ⟨θ,hθ,rfl⟩
  change f θ = a at hθ
  subst a
  exact h.deadline θ n

/-- A report can eventually exclude none of the forced labels, one
label at a time, as we decrease the error budget geometrically. -/
theorem protected_at_limit (hc : PrefixContinuous P)
    (hv : ∀ v ∈ V, ae (P v) = ae (P w)) {D : ℕ → Regions E A}
    (hd : ∀ j, StreamConfidence (P ∘ q) f (D j) (1 / 2 / 2 ^ j))
    {a : A} (ha : a ∈ required q f V) :
    ∀ᵐ x ∂P w, ∀ᶠ j in atTop, x ∉ ((D j).excludes a).ever := by
  obtain ⟨v,ht,he⟩ := ha
  rw [← hv v ht]
  apply ae_eventually_notMem
  have hs := hasSum_geometric_two' 1
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum (g := fun j : ℕ =>
    ENNReal.ofReal (1 / 2 / 2 ^ j)) ?_) ?_)
  · intro j
    have hu := ENNReal.ofReal_le_ofReal ((hd j).at_limit hc he)
    rw [ofReal_measureReal] at hu
    exact hu
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
    exact ENNReal.ofReal_lt_top

theorem menu_necessary [Finite E] (hc : PrefixContinuous P)
    (hv : ∀ v ∈ V, ae (P v) = ae (P w))
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : Regions E A, StreamConfidence (P ∘ q) f C δ ∧
      ∀ᵐ x ∂P w, x ∈ (C.narrows m).ever) : MenuAround q f V m := by
  have hu (v : W) (he : v ∈ V) : MenuAround q f {v} m := by
    have hp : 0 < (m : ℝ) + 1 := by positivity
    obtain ⟨C,hC,hr⟩ := h (1 / ((m : ℝ) + 1) / 2) (by positivity)
    rw [← hv v he] at hr
    refine hC.menu (w := v) hc (fun _ ht => by rw [mem_singleton_iff.mp ht]) ?_
    rw [(C.narrows m).ever_full hr]
    field_simp
    norm_num
  choose D hd hr using fun j : ℕ => h (1 / 2 / 2 ^ j) (by positivity)
  suffices ht : ∃ s : Finset A, s.card ≤ m ∧ required q f V ⊆ ↑s by
    obtain ⟨s, hs, he⟩ := ht
    exact MenuAround.of_required hu hs he
  refine finite_menu fun s hs he => ?_
  have ha : ∀ᵐ x ∂P w, ∀ a ∈ s, ∀ᶠ j in atTop, x ∉ ((D j).excludes a).ever :=
    (eventually_all_finset s).mpr fun _ ha => protected_at_limit hc hv hd (hs ha)
  obtain ⟨x,hx,hg⟩ := (ha.and (ae_all_iff.mpr hr)).exists
  obtain ⟨j,hj⟩ := ((eventually_all_finset s).mpr hx).exists
  obtain ⟨n,_,t,ht,hsub⟩ := hg j
  have hst : s ⊆ t := by
    intro a ha
    apply hsub
    by_contra h'
    exact hj a ha ⟨n,h'⟩
  have := Finset.card_le_card hst
  omega

end Rati.Learning.Classification
