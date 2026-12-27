/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# One finite set of optimizers for all affine objectives

Choose a feasible representative of each possible set of binding
inequalities. At a maximizer, every representative satisfying those
equalities is also optimal. This avoids choosing bases, including
when the feasible region is lower dimensional.
-/

public section
namespace Rati.Math
open Set Filter Topology

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [Finite I]

/-- Affinity along the line from two arbitrary points. -/
def AlongLines (f : V → ℝ) : Prop :=
  ∀ (x y : V) (t : ℝ), f ((1 + t) • x + (-t) • y) = (1 + t) * f x - t * f y

/-- One arbitrary point for each possible active set suffices,
independently of the objective being maximized. -/
theorem finite_maximizers (s : Set V) (ne : s.Nonempty) (c : IsCompact s)
    (r : I → V → ℝ) (aff : ∀ i, AlongLines (r i))
    (mem : ∀ x, x ∈ s ↔ ∀ i, 0 ≤ r i x) :
    ∃ p : Finset I → V, (∀ a, p a ∈ s) ∧
      ∀ f : V → ℝ, Continuous f → AlongLines f → ∃ a, IsMaxOn f s (p a) := by
  classical
  let := Fintype.ofFinite I
  let active := fun x => Finset.univ.filter fun i => r i x = 0
  have pick (a : Finset I) : ∃ x ∈ s, (∃ y ∈ s, active y = a) → active x = a := by
    by_cases h : ∃ y ∈ s, active y = a
    · obtain ⟨y,v,e⟩ := h
      exact ⟨y,v,fun _ => e⟩
    exact ⟨ne.choose,ne.choose_spec,fun k => (h k).elim⟩
  choose p feasible same using pick
  refine ⟨p,feasible,fun f hf lin => ?_⟩
  obtain ⟨x,hx,opt⟩ := c.exists_isMaxOn ne hf.continuousOn
  let y := p (active x)
  have key : active y = active x := same _ ⟨x,hx,rfl⟩
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ r i ((1 + t) • x + (-t) • y) := by
    apply eventually_all.mpr
    intro i
    have b := (mem x).mp hx i
    rcases b.eq_or_lt with h|h
    · have v : i ∈ active y := key.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i,h.symm⟩
      exact Eventually.of_forall fun t => by rw [aff,h.symm,(Finset.mem_filter.mp v).2]; simp
    have cont : Continuous (fun t : ℝ => (1 + t) * r i x - t * r i y) := by fun_prop
    have l : (0:ℝ) < (1 + 0) * r i x - 0 * r i y := by simpa using h
    filter_upwards [(cont.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (Ioi_mem_nhds l)] with t ht
    rw [aff]
    exact le_of_lt ht
  obtain ⟨t,pos,u⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and e).exists
  have l : f ((1 + t) • x + (-t) • y) ≤ f x := opt ((mem _).mpr u)
  rw [lin] at l
  have h : f x ≤ f y := le_of_mul_le_mul_left (by linarith only [l]) pos
  exact ⟨active x,fun _ v => le_trans (opt v) h⟩

end Rati.Math
