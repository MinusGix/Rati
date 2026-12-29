/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PosteriorDecision
import Rati.Learning.ScalarObservation
import Rati.Learning.FeatureActions

/-! # Essential actions in a finite decision problem

An action is essential when at some state it wins outright up to
actions with identical payoff functions. Under affine payoffs on
a mixture space, the essential actions attain the full information
value at every state. This also covers duplicate actions.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Channel Filter Set Rati.Math
open scoped Topology

variable {Θ B I : Type*} [Fintype B] [Nonempty B] {u : Θ → B → ℝ}
    {a b : B} {x y : Θ} {f : I → Θ → ℝ}

def actionRegret (u : Θ → B → ℝ) (x : Θ) (a : B) :=
  finMax (u x) - u x a

theorem actionRegret_nonneg (u : Θ → B → ℝ) (x : Θ) (a : B) : 0 ≤ actionRegret u x a :=
  sub_nonneg.mpr (le_finMax _ _)

theorem actionRegret_zero : actionRegret u x a = 0 ↔ stateOptimal u x a := by
  rw [actionRegret, sub_eq_zero]
  exact ⟨fun h b => (le_finMax _ b).trans_eq h,
    fun h => le_antisymm (finMax_le_iff.mpr h) (le_finMax _ _)⟩

def Essential (u : Θ → B → ℝ) (a : B) :=
  ∃ x, stateOptimal u x a ∧ ∀ b, stateOptimal u x b → ∀ y, u y b = u y a

omit [Fintype B] [Nonempty B] in
theorem essential_of_strict (h : ∀ b, b ≠ a → u x b < u x a) : Essential u a := by
  refine ⟨x, fun b => ?_, fun b hb y => ?_⟩
  · by_cases he : b = a
    · rw [he]
    exact (h b he).le
  exact congrArg (u y) (by_contra fun he => (h b he).not_ge (hb a))

variable [TopologicalSpace Θ] {M : Mixtures Θ}

theorem continuous_action_value (hu : ∀ a, Continuous (fun x => u x a)) :
    Continuous (fun x => finMax (u x)) :=
  Continuous.finset_sup'_apply (f := fun a x => u x a) Finset.univ_nonempty (fun a _ => hu a)

theorem continuous_actionRegret (hu : ∀ a, Continuous (fun x => u x a)) (a : B) :
    Continuous (fun x => actionRegret u x a) :=
  (continuous_action_value hu).sub (hu a)

omit [Fintype B] [Nonempty B] in
theorem optimal_eventually [Finite B] (hu : ∀ a, Continuous (fun x => u x a))
    (M : Mixtures Θ) (x y : Θ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, stateOptimal u (M.mix x y t) a → stateOptimal u x a := by
  refine eventually_all.mpr fun a => ?_
  by_cases h : stateOptimal u x a
  · exact .of_forall fun _ _ => h
  unfold stateOptimal at h
  push Not at h
  obtain ⟨b, hb⟩ := h
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), u (M.mix x y t) a < u (M.mix x y t) b :=
    ((hu a).comp (M.line x y)).continuousAt.eventually_lt
      ((hu b).comp (M.line x y)).continuousAt (by simpa only [Function.comp_apply, M.left] using hb)
  exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ h' h => False.elim (h'.not_ge (h b))

omit [Fintype B] in
/-- Minimize the set of tied maximizers among those contained in
the initial set. A small perturbation toward any state preserves
this minimal set, so all remaining actions agree everywhere. -/
theorem essential_optimal [Finite B] (hu : ∀ a, Continuous (fun x => u x a))
    (ha : ∀ a, M.Affine (fun x => u x a)) (x : Θ) :
    ∃ a, Essential u a ∧ stateOptimal u x a := by
  let _ := Fintype.ofFinite B
  let best (x : Θ) := {a | stateOptimal u x a}
  let K := {s : Set B | s ∈ range best ∧ s ⊆ best x}
  obtain ⟨s, ⟨⟨z, rfl⟩, hs⟩, hmin⟩ :=
    (toFinite K).exists_minimal ⟨best x, ⟨x, rfl⟩, Subset.rfl⟩
  obtain ⟨a, he⟩ := finMax_exists (u z)
  have hz : stateOptimal u z a := actionRegret_zero.mp (sub_eq_zero.mpr he)
  refine ⟨a, ⟨z, hz, fun b hb y => ?_⟩, hs hz⟩
  obtain ⟨t, ht, h⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 from
    Ioc_mem_nhdsGT zero_lt_one).and (optimal_eventually hu M z y)).exists
  have hm : best (M.mix z y t) ⊆ best z := fun c hc => h c hc
  have hr : best z ⊆ best (M.mix z y t) :=
    hmin (y := best (M.mix z y t)) ⟨⟨_, rfl⟩, hm.trans hs⟩ hm
  have hu' : u (M.mix z y t) b = u (M.mix z y t) a := le_antisymm (hr hz b) (hr hb a)
  have he' : u z b = u z a := le_antisymm (hz b) (hb a)
  have hi : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have eq (c) : u (M.mix z y t) c = (1 - t) * u z c + t * u y c := ha c _ _ _ hi
  rw [eq b, eq a, he'] at hu'
  exact mul_left_cancel₀ ht.1.ne' (add_left_cancel hu')

end Rati.Learning.Experiments
