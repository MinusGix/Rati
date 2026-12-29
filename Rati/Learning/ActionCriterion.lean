/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FeatureActions
import Rati.Learning.PrefixComparison

/-! # Necessity of a common optimal action

Assume equal feature values give mutually uniformly absolutely
continuous experiments. Under any sequence of rules, actions with
positive loss at some truth in a fiber must have probability tending
to zero throughout the fiber if conditional risk vanishes there.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ B I : Type*} [Finite B] [Nonempty B]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}
    {f : I → Θ → ℝ} {L : Θ → B → ℝ}

/-- Coordinatewise equality guarantees uniform absolute continuity
in both directions, by swapping x and y. -/
def Transfers (P : Sequence Θ A) (f : I → Θ → ℝ) :=
  ∀ x y, (∀ j, f j x = f j y) → UniformAC (fun n => P n x) (fun n => P n y)

variable {u : ℕ → ℕ} {R : Rule A B} {s : Set Θ}

omit [Finite B] [Nonempty B] in
theorem action_rare (hn : ∀ x a, 0 ≤ L x a) {x : Θ} {a : B} (ha : 0 < L x a)
    (h : Tendsto (fun i => actionLoss P L R (u i) x) atTop (𝓝 0)) :
    Tendsto (fun i => (P (u i) x).chance (fun w => R (u i) w = a)) atTop (𝓝 0) := by
  have ht := h.div_const (L x a)
  rw [zero_div] at ht
  refine squeeze_zero (fun _ => ProbDist.chance_nonneg _ _)
    (fun i => (le_div_iff₀ ha).mpr ?_) ht
  rw [ProbDist.chance, ← ProbDist.expect_mul_const]
  apply ProbDist.expect_mono
  intro w
  split
  · rename_i hw
    rw [one_mul, hw]
  rw [zero_mul]
  exact hn _ _

omit [Nonempty B] in
theorem Transfers.common (ht : Transfers P f) (hn : ∀ x a, 0 ≤ L x a)
    (h : ∀ x ∈ s, Tendsto (fun i => actionLoss P L R (u i) x) atTop (𝓝 0)) :
    CommonActionOn f L s := by
  classical
  let _ := Fintype.ofFinite B
  intro x hx
  by_contra! he
  choose y hy hf hl using he
  have hr (a : B) : Tendsto
      (fun i => (P (u i) x).chance (fun w => R (u i) w = a)) atTop (𝓝 0) :=
    (ht x (y a) (hf a)).transfer (E := fun i w => R (u i) w = a)
      (action_rare hn (lt_of_le_of_ne' (hn _ a) (hl a)) (h _ (hy a)))
  have hh := tendsto_finsetSum Finset.univ (fun a _ => hr a)
  rw [Finset.sum_const_zero] at hh
  have hu (i) : 1 ≤ ∑ a, (P (u i) x).chance (fun w => R (u i) w = a) := by
    refine le_trans ?_ ((P (u i) x).chance_union (fun a w => R (u i) w = a))
    simp [ProbDist.chance, ProbDist.expect_const]
  exact one_pos.not_ge (ge_of_tendsto hh (.of_forall hu))

omit [Nonempty B] in
theorem Transfers.common_of_acts (ht : Transfers P f) (hn : ∀ x a, 0 ≤ L x a)
    (h : Acts P L R) : CommonActionOn f L univ :=
  ht.common (u := id) (R := R) hn fun x _ => h x

variable [TopologicalSpace Θ] [CompactSpace Θ]

theorem uniform_action_iff (ht : Transfers P f) (hf : ∀ j, Continuous (f j))
    (he : ∀ j, Estimable P (f j)) (hl : ∀ a, Continuous (fun x => L x a))
    {M : ℝ} (hm : 0 ≤ M) (hn : ∀ x a, 0 ≤ L x a) (hb : ∀ x a, L x a ≤ M) :
    (∃ R, ActsUniformly P L R) ↔ CommonActionOn f L univ :=
  ⟨fun ⟨_, hr⟩ => ht.common_of_acts hn (hr.acts hn),
    fun h => h.uniform hf he hl hm hb⟩

theorem pointwise_action_iff (ht : Transfers P f) (hf : ∀ j, Continuous (f j))
    (he : ∀ j, Estimable P (f j)) (hl : ∀ a, Continuous (fun x => L x a))
    {M : ℝ} (hm : 0 ≤ M) (hn : ∀ x a, 0 ≤ L x a) (hb : ∀ x a, L x a ≤ M) :
    (∃ R, Acts P L R) ↔ CommonActionOn f L univ := by
  refine ⟨fun ⟨_, hr⟩ => ht.common_of_acts hn hr, fun h => ?_⟩
  obtain ⟨R, hr⟩ := h.uniform hf he hl hm hb
  exact ⟨R, hr.acts hn⟩

end Rati.Learning.Experiments
