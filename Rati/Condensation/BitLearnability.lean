/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitClasses
import Rati.Condensation.BiasLearning

/-!
# No pointwise test for nontrivial exact sampling on an interval

The obstruction persists on every open subinterval, even for
randomized procedures allowed a vanishing advantage over chance.
No arithmetic assumption is needed for isolation at a given order
or repeatability.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Filter Topology Rati.Learning Rati.Learning.Classification Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {I S : Set ℝ} {σ : Law E}

/-- Distinguish whether a proposed tag satisfies the property `S`
from independent samples of that tag. -/
def Testable (h : I ⊆ Ioo (0 : ℝ) 1) (S : Set ℝ) :=
  Beats (biasChannel h) (memberBit S ∘ Subtype.val) 1

theorem testable_iff_empty (h : I ⊆ Ioo (0 : ℝ) 1) (ho : IsOpen I) (hi : I.Nonempty)
    (hc : S.Countable) (hd : S.Nonempty → DenseBiases S) : Testable h S ↔ S = ∅ := by
  rw [Testable,← learnable_iff_beats]
  constructor
  · intro hl
    by_contra hn
    refine dense_unlearnable h ho hi hc ?_ hl
    intro V hv hne hs
    obtain ⟨x,hx⟩ := hne
    exact hd (nonempty_iff_ne_empty.mpr hn) V hv ⟨x,hx,h (hs hx)⟩
  rintro rfl
  refine ⟨fun _ => Classification.Rule.pure (fun _ => false),fun θ => ?_⟩
  have ht : (memberBit ∅ ∘ Subtype.val) θ = false := by simp [memberBit]
  simp only [ht,Classification.Rule.response_eq,Classification.Rule.pure,
    ite_true,ProbDist.expect_const]
  exact tendsto_const_nhds

theorem frequent_failure (h : I ⊆ Ioo (0 : ℝ) 1) (ho : IsOpen I) (hi : I.Nonempty)
    (hc : S.Countable) (hd : DenseBiases S) (C : Procedure Bool Bool) :
    ∃ x : I, ∃ᶠ n in atTop,
      (C n).response (biasChannel h x).prob (memberBit S x) ≤ 1/2 := by
  by_contra! hn
  have ha : ¬ Learnable (biasChannel h) (memberBit S ∘ Subtype.val) := by
    refine dense_unlearnable h ho hi hc fun V hv hne hs => hd V hv ?_
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,h (hs hx)⟩
  apply ha
  rw [learnable_iff_beats]
  refine ⟨C,fun θ => ?_⟩
  simpa only [Function.comp_apply,Nat.cast_one,one_add_one_eq_two] using hn θ

variable (h : I ⊆ Ioo (0 : ℝ) 1) (ho : IsOpen I) (hi : I.Nonempty)
include ho hi

theorem test_order_iff (σ : Law E) (r : ℕ) :
    Testable h (finiteBits σ r) ↔ finiteBits σ r = ∅ :=
  testable_iff_empty h ho hi (finiteBits_countable σ r) fun hx _ => finiteBits_dense hx

theorem test_repeatable_iff (σ : Law E) :
    Testable h (splitValues σ) ↔ splitValues σ = ∅ :=
  testable_iff_empty h ho hi (splitValues_countable σ) splitValues_dense

theorem test_cutoff_iff (m : Mixed σ) (r : ℕ) :
    Testable h (cutoffBits σ (r+1)) ↔ cutoffBits σ (r+1) = ∅ :=
  testable_iff_empty h ho hi (cutoffBits_countable σ r) fun hx _ => cutoff_dense m hx

end Rati.Condensation.TwoReader.Experiment
