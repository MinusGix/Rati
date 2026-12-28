/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ClosedStages

/-!
# Pointwise classification by growing uniform problems

Trim each finite stage from within its region of low overlap.
At a point covered by several trimmed sets, the last stage among
their witnesses controls all of them. This keeps the overlap bound
at every limit, including laws outside the original model.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {m : ℕ}

def submodel (K : Channel Θ E ℝ) (s : Set Θ) : Channel s E ℝ :=
  ⟨fun θ => K θ.val⟩

/-- An increasing cover by problems with a common bound on the
number of labels meeting anywhere in the ambient space. -/
def Exhaustible (K : Channel Θ E ℝ) (f : Θ → A) (m : ℕ) : Prop :=
  ∃ S : ℕ → Set Θ, Monotone S ∧ (∀ θ, ∃ n, θ ∈ S n) ∧
    ∀ n, FiniteOverlap (submodel K (S n)) (f ∘ Subtype.val) m

variable {K : Channel Θ E ℝ} {f : Θ → A}

theorem ClosedLists.exhaustible (h : ClosedLists K f m) : Exhaustible K f m := by
  classical
  obtain ⟨T,ht,hfin,hcl,hcover,hl⟩ := h.stages
  choose H hh hc hsub hex using
    fun i => closed_stages (region_open (hfin i) (hcl i) m)
  let U (n : ℕ) (a : A) := ⋃ i ∈ Iic n, T i a ∩ H i n
  have hu (n : ℕ) (a : A) : IsClosed (U n a) :=
    (finite_Iic n).isClosed_biUnion fun i _ => (hcl i a).inter (hc i n)
  let S (n : ℕ) := {θ | (K θ).prob ∈ U n (f θ)}
  refine ⟨S,?_,?_,fun n => ⟨?_,?_⟩⟩
  · intro n k h θ hθ
    obtain ⟨i,hi,ha,hb⟩ := mem_iUnion₂.mp hθ
    exact mem_iUnion₂.mpr ⟨i,le_trans hi h,ha,hh i h hb⟩
  · intro θ
    obtain ⟨i,hi⟩ := hcover θ
    obtain ⟨j,hj⟩ := hex i _ (hl i θ)
    exact ⟨max i j,mem_iUnion₂.mpr ⟨i,mem_Iic.mpr (le_max_left _ _),hi,
      hh i (le_max_right _ _) hj⟩⟩
  · apply (hfin n).subset
    rintro _ ⟨⟨θ,hθ⟩,rfl⟩
    obtain ⟨i,hi,ha,_⟩ := mem_iUnion₂.mp hθ
    exact ⟨(K θ).prob,ht hi (f θ) ha⟩
  · intro s p hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    have hits (a : A) (ha : a ∈ s) : ∃ i ∈ Iic n, p ∈ T i a ∩ H i n := by
      suffices hp : p ∈ U n a by
        obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
        exact ⟨i,hi,hp⟩
      refine closure_minimal ?_ (hu n a) (hs a ha)
      rintro _ ⟨θ,rfl,rfl⟩
      exact θ.property
    choose! j hj using hits
    obtain ⟨b,hb,hbmax⟩ := s.exists_max_image j hne
    have hreg := hsub (j b) n (hj b hb).2.2
    exact hreg s fun a ha => ht (hbmax a ha) a (hj a ha).2.1

end Rati.Learning.Classification
