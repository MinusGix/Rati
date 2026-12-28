/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ListRecovery

/-!
# How many distinct answers remain possible nearby?

Local finiteness matters even when infinitely many labels approach the
same distribution without any one of them recurring.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}
  {p : ProbDist E ℝ} {m k : ℕ}

/-- One neighborhood of the law requires at most `m` labels.
The law need not occur in the model. -/
def LocalMenu (K : Channel Θ E ℝ) (f : Θ → A) (p : ProbDist E ℝ) (m : ℕ) : Prop :=
  ∃ d > 0, ∃ s : Finset A, s.card ≤ m ∧
    ∀ θ, dist p.prob (K θ).prob < d → f θ ∈ s

theorem LocalMenu.mono (h : LocalMenu K f p m) (hl : m ≤ k) : LocalMenu K f p k := by
  obtain ⟨d,hd,s,hc,h⟩ := h
  exact ⟨d,hd,s,hc.trans hl,h⟩

theorem LocalMenu.of_overlap (h : FiniteOverlap K f m) (p : ProbDist E ℝ) :
    LocalMenu K f p m := by
  obtain ⟨r,hr,S,hc,hS⟩ := h.neighborhood
  exact ⟨r,hr.1,S p,hc p,hS p⟩

theorem LocalMenu.subset (h : LocalMenu K f p m) :
    ∃ s : Finset A, s.card ≤ m ∧
      ∀ a, p.prob ∈ closure (laws K f a) → a ∈ s := by
  obtain ⟨d,hd,s,hc,h⟩ := h
  refine ⟨s,hc,fun a ha => ?_⟩
  obtain ⟨_,⟨θ,rfl,rfl⟩,hl⟩ := Metric.mem_closure_iff.mp ha d hd
  exact h θ hl

theorem LocalMenu.card (h : LocalMenu K f p m) {s : Finset A} (hs : MeetAt K f s p.prob) :
    s.card ≤ m := by
  obtain ⟨_,hc,h'⟩ := h.subset
  exact (Finset.card_le_card fun a ha => h' a (hs a ha)).trans hc

theorem near_answers (h : ¬ LocalMenu K f p (k-1)) {d : ℝ} (hd : 0 < d) :
    ∃ s : Finset A, s.card = k ∧ ∀ a ∈ s, ∃ θ, f θ = a ∧ dist p.prob (K θ).prob < d := by
  let t := {a | ∃ θ, f θ = a ∧ dist p.prob (K θ).prob < d}
  by_cases ht : t.Finite
  · have hcard : k ≤ ht.toFinset.card := by
      by_contra! hl
      exact h ⟨d,hd,ht.toFinset,by omega,fun θ hθ =>
        ht.mem_toFinset.mpr ⟨θ,rfl,hθ⟩⟩
    obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨s,hc,fun _ ha => ht.mem_toFinset.mp (hs ha)⟩
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq ht k
  exact ⟨s,hc,fun _ ha => hs ha⟩

theorem localMenu_one (K : Channel Θ E ℝ) (f : Θ → A) (θ : Θ) :
    LocalMenu K f (K θ) 1 ↔
      ∃ d > 0, ∀ u, dist (K θ).prob (K u).prob < d → f θ = f u := by
  constructor
  · rintro ⟨d,hd,s,hc,h⟩
    exact ⟨d,hd,fun u hl => Finset.card_le_one.mp hc
      _ (h θ (by simpa using hd)) _ (h u hl)⟩
  rintro ⟨d,hd,h⟩
  exact ⟨d,hd,{f θ},by simp,fun u hu => Finset.mem_singleton.mpr (h u hu).symm⟩

theorem LocalMenu.separated {θ : Θ} (h : LocalMenu K f (K θ) 1) :
    SeparatedAt K f θ := by
  obtain ⟨d,hd,he⟩ := (localMenu_one K f θ).mp h
  exact ⟨d,hd,fun u _ => he u⟩

end Rati.Learning.Classification
