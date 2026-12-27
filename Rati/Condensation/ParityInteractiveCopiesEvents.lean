/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesBounds
import Rati.Condensation.ParityDiagonalTest
import Rati.Condensation.ParityParallelReduction

/-!
# The event probabilities needed to match the binary price
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Parallel

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
  {n : Noise}

/-- As long as the readers can choose distinct positive event
probabilities below one half, a common binary law may be too restrictive.
This condition says that no such pair exists. -/
def AgreeBelowHalf (μ : Law U) (ν : Law V) :=
  ∀ ⦃p q : ℝ⦄, Weak.HasEvent μ p → Weak.HasEvent ν q →
    p ∈ Ioo (0 : ℝ) (1 / 2) → q ∈ Ioo (0 : ℝ) (1 / 2) → p = q

theorem AgreeBelowHalf.swap (h : AgreeBelowHalf μ ν) : AgreeBelowHalf ν μ :=
  fun _ _ a b l r => (h b a r l).symm

theorem binary (μ : Law Bool) : AgreeBelowHalf μ μ := by
  rintro p q ⟨u,rfl⟩ ⟨v,rfl⟩ l r
  have a := ((atom μ u).2.1 l.2.le).resolve_left l.1.ne'
  exact a.trans (((atom μ v).2.1 r.2.le).resolve_left r.1.ne').symm

/-- A full reply can use an event on either side. Above the crossing,
both readers must be able to make the same mark. -/
def Events (n : Noise) (μ : Law U) (ν : Law V) :=
  (n.p ≤ switchNoise.p ∧ (Weak.HasEvent μ (rate n) ∨ Weak.HasEvent ν (rate n))) ∨
  (Weak.HasEvent μ (rate n) ∧ Weak.HasEvent ν (rate n))

theorem Events.swap (h : Events n μ ν) : Events n ν μ :=
  h.imp (fun a => ⟨a.1,a.2.symm⟩) And.symm

theorem events_same : Events n μ μ ↔ Weak.HasEvent μ (rate n) := by
  simp [Events]

theorem event {u : Bool × U → Bool} (μ : Law U) (b : Bool) :
    Weak.HasEvent μ (Local.rate (Axis.ofMask μ) u b) :=
  ⟨fun w => u (b,w),(Local.rate_ofMask _ _ _).symm⟩

/-- An event of positive mass in a nonempty small cut. -/
theorem member {u : Bool × U → Bool} (h : 0 < width (Axis.ofMask μ) u) :
    ∃ x, Weak.HasEvent μ x ∧ x ∈ Ioc (0:ℝ) (width (Axis.ofMask μ) u) := by
  have a := (Local.rate_mem (Axis.ofMask μ) u false).1
  have b := (Local.rate_mem (Axis.ofMask μ) u true).1
  rcases a.eq_or_lt with e|l
  · exact ⟨_,event (u := u) μ true,by unfold width at *; constructor <;> linarith only [h,e]⟩
  exact ⟨_,event (u := u) μ false,l,le_add_of_nonneg_right b⟩

theorem of_zero {u : Bool × U → Bool}
    (h : Local.rate (Axis.ofMask μ) u false = 0 ∨ Local.rate (Axis.ofMask μ) u true = 0) :
    Weak.HasEvent μ (width (Axis.ofMask μ) u) := by
  unfold width
  rcases h with e|e
  · rw [e,zero_add]
    exact event _ _
  rw [e,add_zero]
  exact event _ _

/-- Once both cuts have positive width below one half, a new cut
either has at most the old width, or fires equally often on both bits. -/
theorem AgreeBelowHalf.cut (h : AgreeBelowHalf μ ν)
    {u : Bool × U → Bool} {v : Bool × V → Bool}
    (a : width (Axis.ofMask μ) u < 1 / 2)
    (b : width (Axis.ofMask ν) v ∈ Ioo (0 : ℝ) (1 / 2)) :
    (width (Axis.ofMask μ) u ≤ width (Axis.ofMask ν) v ∧
      Weak.HasEvent μ (width (Axis.ofMask μ) u)) ∨
    ∃ r, ∀ i, Local.rate (Axis.ofMask μ) u i = r := by
  obtain ⟨q,e,l,w⟩ := member b.1
  let f := Local.rate (Axis.ofMask μ) u
  have x : 0 ≤ f false := (Local.rate_mem _ _ _).1
  have y : 0 ≤ f true := (Local.rate_mem _ _ _).1
  change f false + f true < 1 / 2 at a
  have z (i) : f i = 0 ∨ f i = q := by
    rcases (Local.rate_mem (Axis.ofMask μ) u i).1.eq_or_lt with k|k
    · exact .inl k.symm
    exact .inr (h (event μ i) e ⟨k,show f i < 1 / 2 by cases i <;> linarith only [x,y,a]⟩
      ⟨l,w.trans_lt b.2⟩)
  change (f false + f true ≤ _ ∧ _) ∨ _
  rcases z false with g|g
  · refine .inl ⟨?_,of_zero (.inl g)⟩
    rcases z true with j|j <;> linarith only [w,g,j,l]
  rcases z true with j|j
  · exact .inl ⟨by linarith only [w,g,j],of_zero (.inr j)⟩
  exact Or.inr ⟨q,by rintro (_|_) <;> [exact g; exact j]⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
