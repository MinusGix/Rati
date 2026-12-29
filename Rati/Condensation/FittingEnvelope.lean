/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingReflection

/-!
# A comparison score for any finite decision archive

Select supporting weights at the comparison law, then fit
those weights at the reference law. The two-sided mixture
inequality controls the error of this score in reverse.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

open Experiment

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

variable {X D : Type} [Fintype D] [Nonempty D] {t : ℝ}

theorem design_weights (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (Q : ProbDist E ℝ) :
    ∃ w, weightedRate x K t w Q = designPrice x K t Q := by
  obtain ⟨F,_,ν,p,e⟩ := realize Q
  obtain ⟨w,k⟩ := (worst_weighted ν (fun i => x i ∘ p) (onStates K p) a).1
  exact ⟨w,by rw [weighted_mass x K t w ν p e,design_mass x K t ν p e,k]⟩

theorem design_envelope (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t) :
    Envelope (designPrice x K t) := by
  intro μ R
  obtain ⟨w,v⟩ := design_weights x K a R
  obtain ⟨l,b,e,h⟩ := bounded_weighted_tangent μ x K a w
  have u (S : ProbDist E ℝ) :
      weightedRate x K t w S ≤ S.expect l + chi S.prob μ.p.prob :=
    (h S).trans (add_le_add le_rfl (divergence_bound μ S.nonneg))
  refine ⟨l,⟨b,?_,?_⟩,v.symm.trans_le (u R)⟩
  · rw [e,design_positive]
    exact (worst_weighted μ x K a).2 ⟨w,rfl⟩
  intro Q c
  have g := (reflect_weighted c x K a w).trans (add_le_add
    (add_le_add (weighted_le_design x K a w Q) (u (reflect μ Q c))) le_rfl)
  rw [reflect_chi,reflect_expect,e] at g
  linarith only [g]

theorem rate_envelope (x : Bool → E → X) : Envelope (rate x) := by
  let K : Channel E Unit ℝ := ⟨fun _ => ProbDist.uniform⟩
  have e : rate x = designPrice x K 1 := by
    funext P
    obtain ⟨A,_,ρ,u,h⟩ := realize P
    rw [rate_mass x ρ u h,design_mass x K 1 ρ u h,minimum_one]
  rw [e]
  exact design_envelope x K zero_le_one

end Rati.Condensation.TwoReader.Histogram.Fitting
