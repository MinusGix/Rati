/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ReliableClassification
import Rati.Learning.LocalSeparation

/-!
# Classification when every answer is dense

At every law, each admissible answer occurs arbitrarily close by.
Then the full sample, even with randomization, has exactly the
uniform value of guessing independently of the data.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {N : ℕ} {b δ : ℝ}

def DenseLabels (K : Channel Θ E ℝ) (f : Θ → A) :=
  ∀ θ, ∀ a ∈ range f, (K θ).prob ∈ closure (laws K f a)

variable {K : Channel Θ E ℝ} {f : Θ → A}
  {C : Rule (Fin N → E) A} {D : Procedure E A} {s : Finset A}

theorem DenseLabels.meet (h : DenseLabels K f) (θ : Θ) (hs : ↑s ⊆ range f) :
    MeetAt K f s (K θ).prob :=
  fun a ha => h θ a (hs ha)

/-- For an infinite menu no positive lower bound is possible. -/
theorem uniform_infinite (hf : (range f).Infinite) (N : ℕ) (b : ℝ) :
    (∃ C : Rule (Fin N → E) A, UniformSuccess K f C b) ↔ b ≤ 0 := by
  refine ⟨fun ⟨_,h⟩ => le_of_not_gt fun hb => hf (h.finite hb),?_⟩
  intro hb
  let C : Rule (Fin N → E) A := Rule.guess (fun _ => ∅)
  exact ⟨C,fun θ => hb.trans (C.response_nonneg _ _)⟩

theorem DenseLabels.uniform (h : DenseLabels K f) (θ : Θ)
    (hs : ↑s = range f) (N : ℕ) (b : ℝ) :
    (∃ C : Rule (Fin N → E) A, UniformSuccess K f C b) ↔ b ≤ 1 / (s.card : ℝ) := by
  have hmem (t : Θ) : f t ∈ s := by
    change f t ∈ (s : Set A)
    rw [hs]
    exact mem_range_self t
  have hp : (0 : ℝ) < s.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hmem θ⟩)
  constructor
  · rintro ⟨_,hC⟩
    exact (le_div_iff₀' hp).mpr (hC.card_mul_le (h.meet θ hs.subset))
  intro hb
  rw [one_div] at hb
  exact ⟨_,fun u => hb.trans (uniform_guess K hmem N u)⟩

theorem DenseLabels.answer_bound (h : DenseLabels K f) (θ : Θ)
    (hs : ↑s ⊆ range f) (hm : 1 < s.card) (hd : ∀ n, Reliable K f (D n) δ) :
    Classification.definite D (K θ) ≤ s.card * δ / ((s.card : ℝ) - 1) :=
  definite_limit hd (h.meet θ hs) hm

theorem DenseLabels.infinite_bound (h : DenseLabels K f) (θ : Θ)
    (hi : (range f).Infinite) (hd : ∀ n, Reliable K f (D n) δ) :
    Classification.definite D (K θ) ≤ δ :=
  Classification.definite_infinite hd (hi.mono fun _ ha => h θ _ ha)

theorem DenseLabels.slow (h : DenseLabels K f)
    (hs : ∀ θ u, SameSupport (K θ) (K u)) (hD : Consistent K f D)
    (θ u : Θ) (hu : f θ ≠ f u) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, (D n).response (K θ).prob (f θ) < 1 - b^n := by
  refine hD.slow ?_ hb
  rintro ⟨d,hd,he⟩
  obtain ⟨_,hl,v,hv,rfl⟩ := mem_closure_iff_nhds.mp (h θ _ (mem_range_self u)) _
    (Metric.ball_mem_nhds _ hd)
  exact hu ((he v (hs _ _) (by rw [dist_comm]; exact hl)).trans hv)

end Rati.Learning.Classification
