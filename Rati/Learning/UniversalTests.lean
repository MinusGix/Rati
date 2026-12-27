/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.MenuTables
import Rati.Learning.ConvexTests

/-!
# A fixed finite family computes deficiency from any finite experiment

The reference chooses all the priors, payoffs and action spaces
before the rival is specified. No linear independence is needed.
The construction gives loose cardinality bounds.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

variable {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    (K : Channel X Y ℝ) (L : Channel X Z ℝ)

namespace Menu

abbrev Tests (X Y : Type*) := Finset (Constraints X Y (Actions X Y))

variable {A : Type*}

/-- Holding a rival's rule fixed makes the advantage over the
sum of the caps an affine objective on tables. -/
def margin (d : Z → A) (t : Table X Y A) :=
  L.payoff t.2.2 d - ∑ y, t.2.1 y

omit [Nonempty X] in
theorem margin_lines (d : Z → A) : AlongLines (margin (Y := Y) L d) := by
  intro u v t
  have g : L.payoff ((1 + t) • u + (-t) • v).2.2 d =
      (1 + t) * L.payoff u.2.2 d + (-t) * L.payoff v.2.2 d :=
    score_mix L (fun x z => u.2.2 x (d z)) (fun x z => v.2.2 x (d z)) _ _
  unfold margin
  rw [g]
  simp only [Prod.snd_add,Prod.smul_snd,Prod.fst_add,Prod.smul_fst,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

omit [Nonempty X] in
theorem margin_continuous (d : Z → A) : Continuous (margin (Y := Y) L d) := by
  unfold margin payoff score ProbDist.expect
  fun_prop

/-- Choose one test per possible active set in the polytope of
normalized problems on a fixed action alphabet. -/
theorem select (A : Type*) [Finite A] [Nonempty A] :
    ∃ p : Finset (Constraints X Y A) → Table X Y A,
      (∀ i, p i ∈ feasible K A) ∧
      ∀ {D : Type*} [Fintype D] (M : Channel X D ℝ) (d : D → A),
        ∃ i, IsMaxOn (margin M d) (feasible K A) (p i) := by
  obtain ⟨p,h,e⟩ := finite_maximizers _ (nonempty K A) (compact K A)
    (slack K) (lines K) (mem K)
  exact ⟨p,h,fun M d => e _ (margin_continuous M d) (margin_lines M d)⟩

end Menu

open Menu

/-- Fix a finite reference channel. One finite list of priors
and unit reward tables computes the exact worst simulation error
for all finite rivals, even with arbitrarily many observations. -/
theorem finite_tests [Nonempty Y] :
    ∃ (π : Tests X Y → ProbDist X ℝ) (u : Tests X Y → X → Actions X Y → ℝ),
      (∀ i, UnitPayoff (u i)) ∧
      ∀ {D : Type*} [Fintype D] [Nonempty D] (M : Channel X D ℝ),
        K.deficiency M = finMax fun i =>
          M.bayesValue (π i) (u i) - K.bayesValue (π i) (u i) := by
  classical
  obtain ⟨p,h,chooseTest⟩ := Menu.select K (Actions X Y)
  let π := fun i => prior K (h i)
  choose u b same using fun i => utilities K (h i)
  refine ⟨π,u,b,?_⟩
  intro D f g M
  apply le_antisymm
  · obtain ⟨w,v,c,gap⟩ := (worst_problem K M).1
    obtain ⟨t,m,l,r⟩ := Menu.reduce K w c
    obtain ⟨d,e⟩ := finMax_exists (M.payoff t.2.2)
    obtain ⟨i,s⟩ := chooseTest M d
    refine le_trans ?_ (le_finMax (fun j =>
      M.bayesValue (π j) (u j) - K.bayesValue (π j) (u j)) i)
    rw [gap,← l]
    refine le_trans (sub_le_sub (r M) le_rfl) ?_
    change finMax (M.payoff t.2.2) - _ ≤ _
    rw [e]
    refine le_trans (s m) ?_
    unfold margin bayesValue π
    rw [same]
    exact sub_le_sub (le_finMax (M.payoff _) d) (capped K (h i).2.2)
  exact finMax_le_iff.mpr fun i =>
    sub_le_iff_le_add'.mpr ((best_simulation K M).1.bayes deficiency_nonneg (π i) (b i))

theorem Menu.action_count (X Y : Type*) [Fintype X] [Fintype Y] :
    Fintype.card (Actions X Y) = 2 ^ (2 * Fintype.card X + Fintype.card Y) := by
  simp only [Actions,Fintype.card_finset,Fintype.card_sum,two_mul,add_assoc]

theorem Menu.test_count (X Y : Type*) [Fintype X] [Fintype Y] :
    Fintype.card (Tests X Y) =
      let r := 2 * Fintype.card X + Fintype.card Y
      2 ^ (2 * Fintype.card Y + 2 + 2 ^ r * r) := by
  simp only [Tests,Constraints,Fintype.card_finset,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,two_mul,add_assoc]

/-- One witness list for all rivals and all real tolerances,
including the exact Blackwell order at zero. -/
theorem finite_simulation_tests [Nonempty Y] :
    ∃ (π : Tests X Y → ProbDist X ℝ) (u : Tests X Y → X → Actions X Y → ℝ),
      (∀ i, UnitPayoff (u i)) ∧
      ∀ {D : Type*} [Fintype D] [Nonempty D] (M : Channel X D ℝ) (ε : ℝ),
        K.Simulates M ε ↔ ∀ i, M.bayesValue (π i) (u i) ≤ K.bayesValue (π i) (u i) + ε := by
  obtain ⟨π,u,h,e⟩ := finite_tests K
  refine ⟨π,u,h,fun M ε => ?_⟩
  rw [simulates_iff_deficiency,e,finMax_le_iff]
  simp only [sub_le_iff_le_add']

end Rati.Learning.Channel
