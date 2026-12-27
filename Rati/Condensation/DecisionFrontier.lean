/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BinaryErrorFrontier

/-!
# Pareto frontiers for a common deterministic prediction
-/

noncomputable section
namespace Rati.Condensation.Law
open Set

variable {E F I S T : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
  {x : I → E → Bool} {s : E → S} {R Q : Set (I → ℝ)}

/-- Exact Pareto frontier of deterministic predictions. One common
guess is evaluated against every target. The error vectors here are
attainable and none is redundant, even for nonlinear losses. -/
structure DecisionFrontier (μ : Law E) (x : I → E → Bool) (s : E → S)
    (R : Set (I → ℝ)) : Prop where
  attain : ∀ e ∈ R, ∃ d, ∀ i, μ.error (x i) s d = e i
  lower : ∀ d, ∃ e ∈ R, ∀ i, e i ≤ μ.error (x i) s d
  minimal : ∀ ⦃e f⦄, e ∈ R → f ∈ R → e ≤ f → e = f

namespace DecisionFrontier
variable (h : μ.DecisionFrontier x s R)
include h

theorem feasible_iff (b : I → ℝ) :
    (∃ d, ∀ i, μ.error (x i) s d ≤ b i) ↔ ∃ e ∈ R, e ≤ b := by
  constructor
  · rintro ⟨d,a⟩
    obtain ⟨e,k,l⟩ := h.lower d
    exact ⟨e,k,fun i => (l i).trans (a i)⟩
  rintro ⟨e,k,l⟩
  obtain ⟨d,a⟩ := h.attain e k
  exact ⟨d,fun i => (a i).trans_le (l i)⟩

theorem unique (g : μ.DecisionFrontier x s Q) : R = Q := by
  have sub {A B} (a : μ.DecisionFrontier x s A) (b : μ.DecisionFrontier x s B) : A ⊆ B := by
    intro e k
    obtain ⟨f,l,m⟩ := (b.feasible_iff _).mp ((a.feasible_iff e).mpr ⟨e,k,le_rfl⟩)
    obtain ⟨u,v,w⟩ := (a.feasible_iff _).mp ((b.feasible_iff f).mpr ⟨f,l,le_rfl⟩)
    have t := a.minimal v k (w.trans m)
    exact (m.antisymm (t ▸ w)).symm ▸ l
  exact Set.Subset.antisymm (sub h g) (sub g h)

/-- For any increasing objective, a proposed minimum over the
frontier is also an attained global minimum over all decisions. -/
theorem best {α : Type} [Preorder α] {L : (I → ℝ) → α} {a : α} (mono : Monotone L)
    (w : IsLeast (L '' R) a) :
    IsLeast (range fun d => L (fun i => μ.error (x i) s d)) a := by
  constructor
  · obtain ⟨e,k,rfl⟩ := w.1
    obtain ⟨d,t⟩ := h.attain e k
    exact ⟨d,congrArg L (funext t)⟩
  rintro _ ⟨d,rfl⟩
  obtain ⟨e,k,l⟩ := h.lower d
  exact (w.2 ⟨e,k,rfl⟩).trans (mono (show e ≤ fun i => μ.error (x i) s d from l))

theorem pull {p : F → E} (a : ν.Push μ p) :
    ν.DecisionFrontier (fun i => x i ∘ p) (s ∘ p) R :=
  ⟨by simpa only [a.error] using h.attain,by simpa only [a.error] using h.lower,h.minimal⟩

theorem same {t : E → T} (a : ∀ u v, s u = s v ↔ t u = t v) :
    μ.DecisionFrontier x t R := by
  refine ⟨fun e he => ?_,fun d => ?_,h.minimal⟩
  · obtain ⟨d,k⟩ := h.attain e he
    obtain ⟨f,b⟩ := change_decoder (μ := μ) (x := x) (t := t) (fun _ _ => (a _ _).mpr) d
    exact ⟨f,fun i => (b i).trans (k i)⟩
  obtain ⟨f,b⟩ := change_decoder (μ := μ) (x := x) (t := s) (fun _ _ => (a _ _).mp) d
  obtain ⟨e,k,l⟩ := h.lower f
  exact ⟨e,k,fun i => (l i).trans_eq (b i)⟩

theorem reindex {J : Type} (g : J → I) (surj : Function.Surjective g) :
    μ.DecisionFrontier (fun j => x (g j)) s ((fun e => e ∘ g) '' R) := by
  constructor
  · rintro _ ⟨e,k,rfl⟩
    obtain ⟨d,l⟩ := h.attain e k
    exact ⟨d,fun j => l (g j)⟩
  · intro d
    obtain ⟨e,k,l⟩ := h.lower d
    exact ⟨e ∘ g,⟨e,k,rfl⟩,fun j => l (g j)⟩
  rintro _ _ ⟨e,k,rfl⟩ ⟨f,l,rfl⟩ a
  have b : e ≤ f := by
    intro i
    obtain ⟨j,rfl⟩ := surj i
    exact a j
  rw [h.minimal k l b]

end DecisionFrontier

theorem Predicts.pareto {e : I → ℝ} (h : μ.Predicts x s e) :
    μ.DecisionFrontier x s {e} := by
  obtain ⟨d,k⟩ := h
  exact ⟨fun f t => (show f = e from t).symm ▸ ⟨d,fun i => (k i).1⟩,
    fun g => ⟨e,rfl,fun i => (k i).2 g⟩,
    fun _ _ l r _ => (show _ = e from l).trans (show _ = e from r).symm⟩

theorem ErrorFrontier.pareto {x : Bool → E → Bool} {e : Bool → ℝ} {δ : ℝ}
    (h : μ.ErrorFrontier x s e δ) : μ.DecisionFrontier x s (range (favor e δ)) := by
  constructor
  · rintro _ ⟨j,rfl⟩
    exact h.attain j
  · intro d
    obtain ⟨j,k⟩ := h.lower d
    exact ⟨_,⟨j,rfl⟩,k⟩
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ le
  by_cases t : i = j
  · rw [t]
  have z : δ = 0 := le_antisymm
    (by simpa [favor,Ne.symm t] using le j) h.nonneg
  funext b
  simp [z,favor]

end Rati.Condensation.Law
