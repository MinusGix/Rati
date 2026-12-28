/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TagOrder
import Rati.Learning.CountableExceptions
import Rati.Learning.DenseLabels

/-!
# The promise changes the learnability of the exact order

Without any promise reserve one answer for cutoff zero. The
remaining biases form a countable set. If the promise already
excludes zero, a single answer suffices. Both statements apply
also to every function of the order.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Filter Topology Rati.Learning Rati.Learning.Classification Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {I : Set ℝ} {A : Type*}

theorem order_exceptions (σ : Law E) (h : I ⊆ Ioo (0 : ℝ) 1) (g : WithTop ℕ → A) :
    Beats (biasChannel h) (g ∘ tagOrder σ ∘ Subtype.val) 2 := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨fun _ => Classification.Rule.guess (fun _ => ∅),fun t => t.property.elim⟩
  apply (biasStatistic h).countable_exceptions (g := g ∘ tagOrder σ) (a := g 0) ⟨x,hx⟩
  apply (finiteBits_countable σ 0).mono
  rintro z ⟨_,hz⟩
  by_contra ht
  exact hz (congrArg g (tagOrder_zero.mpr ht))

/-- The exact answer can be learned pointwise once an ordinary
draw of the proposed bias is promised. -/
theorem learn_order_of_draw (σ : Law E) (h : I ⊆ Ioo (0 : ℝ) 1)
    (hd : I ⊆ finiteBits σ 0) (g : WithTop ℕ → A) :
    Learnable (biasChannel h) (g ∘ tagOrder σ ∘ Subtype.val) :=
  bias_countable h ((finiteBits_countable σ 0).mono hd) _

theorem bias_same_support (h : I ⊆ Ioo (0 : ℝ) 1) (x y : I) :
    SameSupport (biasChannel h x) (biasChannel h y) :=
  fun i => iff_of_false ((toss _ (h x.property)).pos i).ne' ((toss _ (h y.property)).pos i).ne'

/-- Permit any set of orders inside any open bias window.
Every allowed label that occurs meets every law in the model. -/
theorem order_dense_labels {σ : Law E} (m : Mixed σ)
    (h : I ⊆ Ioo (0 : ℝ) 1) {V : Set ℝ} (ho : IsOpen V)
    {L : Set (WithTop ℕ)} (he : I = V ∩ Ioo (0 : ℝ) 1 ∩ tagOrder σ ⁻¹' L)
    (g : WithTop ℕ → A) :
    DenseLabels (biasChannel h) (g ∘ tagOrder σ ∘ Subtype.val) := by
  classical
  rintro x _ ⟨y,rfl⟩
  let T := biasStatistic h
  let a := g (tagOrder σ y)
  have contact : x.val ∈ closure (range (Subtype.val : I → ℝ) ∩
      (g ∘ tagOrder σ) ⁻¹' {a}) := by
    rw [Subtype.range_coe,mem_closure_iff]
    intro W hw hx
    have hy : y.val ∈ V ∩ Ioo (0 : ℝ) 1 ∩ tagOrder σ ⁻¹' L := he ▸ y.property
    have hv : x.val ∈ V ∩ Ioo (0 : ℝ) 1 ∩ tagOrder σ ⁻¹' L := he ▸ x.property
    obtain ⟨z,⟨hz,hz'⟩,ht,hf⟩ := tagOrder_dense m (x := y.val) rfl (W ∩ V)
      (hw.inter ho) ⟨x,⟨hx,hv.1.1⟩,hv.1.2⟩
    refine ⟨z,hz,?_,congrArg g hf⟩
    rw [he]
    exact ⟨⟨hz',ht⟩,by rw [Set.mem_preimage,hf]; exact hy.2⟩
  have meet := T.meet x (s := {a}) (g := g ∘ tagOrder σ)
    (fun b hb => (Finset.mem_singleton.mp hb).symm ▸ contact)
  rw [T.through] at meet
  exact meet a (Finset.mem_singleton_self _)

end Rati.Condensation.TwoReader.Experiment
