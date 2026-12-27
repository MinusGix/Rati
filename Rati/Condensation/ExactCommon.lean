/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OptimalComponent
import Rati.Condensation.ExactFrontier
import Rati.Condensation.ObservationInformation

/-!
# Deterministic observations at the optimal price

Returning to the support graph, a deterministic public label
is attainable at the unrestricted price exactly when each
reader could already determine it separately. A randomized
target must have common support on each component.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F S X : Type} [Fintype E] [Fintype F] {ν : Law F} {μ : Law E}
    {p : F → E} {s : F → S} {u v : F} {t : ℝ}
    {x : Bool → E → X}
open Function

variable {D : Type} [Fintype D] {K : Channel E D ℝ}

theorem observe_possible (h : ν.Push μ p) (d : F → D) (z : E) (a : D) :
    0 < h.observe d z a ↔ ∃ w, p w = z ∧ d w = a := by
  rw [← mul_pos_iff_of_pos_left (μ.pos z),h.observe_mass,ν.mass_pos_iff]
  simp only [Prod.mk.injEq]

theorem accessible_support [Nonempty D] (g : ExactAt μ x K (singleRate μ x))
    (z w : E) (b : part x Finset.univ z = part x Finset.univ w) (a : D) :
    0 < K z a → 0 < K w a := by
  obtain ⟨F,B,_,_,ν,p,q,t,h,y,d,rfl⟩ := (exact_iff_dominated.mp g).with_label
  rw [observe_possible,observe_possible]
  rintro ⟨u,rfl,rfl⟩
  obtain ⟨v,l,k⟩ := (optimal_component h (le_antisymm y (price_floor _ _ _)) u w).mpr b
  exact ⟨v,l,d k⟩

theorem common_iff [DecidableEq D] [Nonempty D] (μ : Law E) (x : Bool → E → X) (f : E → D) :
    ExactAt μ x (Channel.ofDet f) (singleRate μ x) ↔
      FactorsThrough f (part x Finset.univ) := by
  classical
  constructor
  · intro g z w h
    have a := accessible_support g z w h (f z) (by simp)
    by_contra ne
    simp [ne] at a
  intro b
  obtain ⟨F,_,ν,p,q,h,o⟩ := floor_attained μ x
  have k : FactorsThrough (f ∘ p) q :=
    optimal_reads h o (fun i _ _ e => b (visible x _ (Finset.mem_univ i) e))
  have j : h.observe (f ∘ p) = Channel.ofDet f := by
    rw [← h.observe_map,observe_state,Channel.comp_id]
    congr
    exact Subsingleton.elim _ _
  rw [← j,← o]
  exact exact_of_read x h q k

theorem readers_iff [DecidableEq D] [Nonempty D] (μ : Law E) (x : Bool → E → X) (f : E → D) :
    ExactAt μ x (Channel.ofDet f) (singleRate μ x) ↔
      ∀ i, FactorsThrough f (x i) := by
  rw [common_iff,universal]
  simp

end Rati.Condensation.TwoReader.Experiment
