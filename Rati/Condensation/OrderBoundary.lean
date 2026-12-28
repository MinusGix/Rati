/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TagLearning
import Rati.Learning.HalfBoundary

/-!
# Approaching and attaining one half

Consider any question about the exact inspection order. For
a mixed source on an open bias window every answer is dense.
A nonconstant question cannot eventually beat half success.
With three answers even eventually reaching half is impossible.
The lower bound approaching one half needs no mixing.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Filter Topology Rati.Learning Rati.Learning.Classification Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {I : Set ℝ} {A : Type*}

theorem order_rate (σ : Law E) (h : I ⊆ Ioo (0 : ℝ) 1) (g : WithTop ℕ → A)
    {u : ℕ → ℝ} (hu : Tendsto (fun n => u n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ C : Procedure Bool A, ∀ x : I, ∀ᶠ n in atTop,
      1 / 2 - 2 * Real.exp (-u n) ≤
        (C n).response (biasChannel h x).prob (g (tagOrder σ x)) := by
  obtain ⟨C,hC⟩ := (order_exceptions σ h g).closedLists.exhaustible.attains_rate
    (by decide) hu
  refine ⟨C,fun x => ?_⟩
  filter_upwards [hC x] with n hn
  simp only [rate,Fintype.card_bool,Nat.cast_ofNat,Function.comp_apply] at hn
  linarith only [hn]

variable (m : Mixed σ) (h : I ⊆ Ioo (0 : ℝ) 1) (ho : IsOpen I)
include m ho

theorem order_dense (g : WithTop ℕ → A) :
    DenseLabels (biasChannel h) (g ∘ tagOrder σ ∘ Subtype.val) :=
  order_dense_labels m h (L := univ) ho (by simp [inter_eq_left.mpr h]) g

theorem order_half_iff (g : WithTop ℕ → A) (x : I) :
    (∃ D, EventuallyHalf (biasChannel h) (g ∘ tagOrder σ ∘ Subtype.val) D) ↔
      ∃ a b, ∀ y : I, g (tagOrder σ y) = a ∨ g (tagOrder σ y) = b :=
  (biasStatistic h).half_iff (g := g ∘ tagOrder σ) x
    (by rw [Subtype.range_coe]; exact ho.baireSpace) (order_dense m h ho g)

theorem order_beats_iff (g : WithTop ℕ → A) (x : I) :
    Beats (biasChannel h) (g ∘ tagOrder σ ∘ Subtype.val) 1 ↔
      ∀ y : I, g (tagOrder σ y) = g (tagOrder σ x) :=
  (biasStatistic h).beats_iff_constant (g := g ∘ tagOrder σ) x
    (by rw [Subtype.range_coe]; exact ho.baireSpace) (order_dense m h ho g)

end Rati.Condensation.TwoReader.Experiment
