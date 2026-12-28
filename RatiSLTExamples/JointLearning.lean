/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DecisionLimit
import RatiSLTExamples.JointPoint

/-!
# Necessary conditions for learning from a retained history

The hidden state space is arbitrary. Only its signal and speed enter
the experiment. Pointwise convergence in probability forces the target
to factor through the representative pair. The induced decision on
these pairs must be of the first Lebesgue class with separable image.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryEvidence Filter Set MeasureTheory TopologicalSpace
open scoped Topology

variable {Θ Y : Type*} [MetricSpace Y]

def pointwise (p : Θ → ℝ × ℝ) (g : Θ → Y) : Prop :=
  ∃ E : ∀ n, Row n → Y, ∀ θ, ConcentratesAt (fun n => experiment n (p θ)) E (g θ)

def strongCode (p : Θ → ℝ × ℝ) (g : Θ → Y) : Prop :=
  ∃ D : ∀ n, Code n → Y, ∀ θ, ∀ᵐ s ∂actions (p θ),
    Tendsto (fun n => D n (pack n (ProbDist.samplePrefix n s))) atTop (𝓝 (g θ))

def factors (p : Θ → ℝ × ℝ) (g : Θ → Y) : Prop :=
  ∃ f : ℝ × ℝ → Y, (∀ θ, f (representative (p θ)) = g θ) ∧
    IsSeparable (range g) ∧ LebesgueOneOn f (range (representative ∘ p))

variable {p : Θ → ℝ × ℝ} {g : Θ → Y} {E : ∀ n, Row n → Y}
  {y : Y} {w v : ℝ × ℝ}

theorem sameClass.transfer (hs : sameClass w.1 w.2 v.1 v.2)
    (he : ConcentratesAt (fun n => experiment n v) E y) :
    ConcentratesAt (fun n => experiment n w) E y := by
  intro ε hε
  have ht := (he ε hε).sqrt.mul_const (Real.exp
    (energyGap (path w.1 w.2) (path v.1 v.2) / 2))
  rw [Real.sqrt_zero, zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => ProbDist.chance_nonneg _ _) fun n => ?_
  have hh := prefix_compare (difference_iff.mpr hs) n {a | ε ≤ dist (E n a) y}
  rw [stream_chance, stream_chance] at hh
  exact hh

theorem strongCode.pointwise (h : strongCode p g) : pointwise p g := by
  obtain ⟨D, hd⟩ := h
  let E (n : ℕ) := D n ∘ pack n
  refine ⟨E, fun θ ε hε => ?_⟩
  let u := path (p θ).1 (p θ).2
  let F (n : ℕ) := E n ∘ ProbDist.samplePrefix n
  have ht : TendstoInMeasure (streamLaw u) F atTop (fun _ => g θ) := by
    refine tendstoInMeasure_of_tendsto_ae_of_measurable_edist ?_ (hd θ)
    intro n
    exact ((measurable_of_finite (fun a => edist (E n a) (g θ))).comp
      (prefix_preserving u n).measurable).aemeasurable
  have hs := tendstoInMeasure_iff_measureReal_dist.mp ht ε hε
  refine hs.congr (fun n => ?_)
  exact stream_chance u n {a | ε ≤ dist (E n a) (g θ)}

theorem pointwise.equal (h : pointwise p g) {θ φ : Θ}
    (he : sameClass (p θ).1 (p θ).2 (p φ).1 (p φ).2) : g θ = g φ := by
  obtain ⟨E, hE⟩ := h
  exact (hE θ).unique (he.transfer (hE φ))

theorem pointwise.factors (h : pointwise p g) : factors p g := by
  classical
  obtain ⟨E, hE⟩ := h
  let q := representative ∘ p
  have hc (θ : Θ) : ConcentratesAt (fun n => experiment n (q θ)) E (g θ) :=
    (representative_class (p θ)).transfer (hE θ)
  let f (w : ℝ × ℝ) := if hw : w ∈ range q then g hw.choose else E 0 (fun _ => false)
  have he (θ : Θ) : f (q θ) = g θ := by
    have hm : q θ ∈ range q := mem_range_self θ
    have hu := hc hm.choose
    rw [show q hm.choose = q θ from hm.choose_spec] at hu
    rw [show f (q θ) = g hm.choose from dite_eq_left hm]
    exact hu.unique (hc θ)
  have ht : ∀ w ∈ range q, ConcentratesAt (fun n => experiment n w) E (f w) := by
    rintro _ ⟨θ, rfl⟩
    rw [he]
    exact hc θ
  refine ⟨f, he, ?_,
    ConcentratesAt.lebesgueOneOn (K := experiment) ht continuous_experiment⟩
  refine (ConcentratesAt.separable (K := experiment) (g := f) ht).mono ?_
  rintro _ ⟨θ, rfl⟩
  exact ⟨q θ, mem_range_self _, he θ⟩

end Rati.SLT.DiscountProbe.Ages.SpeedBand
