/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.UniformRare

/-! # Directed disagreement outside exceptional times

If one decision implies the other outside a small exceptional set,
the positive difference of their deployment fractions estimates
the frequency of deploying only the first. Neither fraction has
to converge.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w T Z : ℕ → ℝ} {p : ℕ → Prop} {i k n : ℕ} {x y z ε δ : ℝ}
variable {X Y : ℕ → ℝ} {e : ℕ → Prop}

/-- Except on e, the first cost is strictly above its price, or both
costs are strictly below their prices. -/
def Nested (X Y : ℕ → ℝ) (x y : ℝ) (e : ℕ → Prop) :=
  ∀ i, ¬e i → x < X i ∨ (X i < x ∧ Y i < y)

theorem nested_bound (hw : ∀ n, 0 ≤ w n) (h : Nested X Y x y e ∨ Nested Y X y x e) (n : ℕ) :
    |max 0 (fraction w (fun i => X i < x) n - fraction w (fun i => Y i < y) n) -
      fraction w (fun i => X i < x ∧ y < Y i) n| ≤ fraction w e n := by
  let p := fun i => X i < x
  let q := fun i => Y i < y
  let r := fun i => X i < x ∧ y < Y i
  change |max 0 (fraction w p n - fraction w q n) - fraction w r n| ≤ fraction w e n
  have hp : fraction w p n - fraction w q n ≤ fraction w (fun i => r i ∨ e i) n := by
    apply fraction_sub_le hw
    intro i hi hj
    apply or_iff_not_imp_right.mpr
    intro he
    rcases h with h | h
    · exact (hj ((h i he).resolve_left (not_lt.mpr hi.le)).2).elim
    exact ⟨hi, (h i he).resolve_right fun hn => hj hn.1⟩
  have hu : fraction w (fun i => r i ∨ e i) n - fraction w r n ≤ fraction w e n :=
    fraction_sub_le hw (fun _ h₁ h₂ => h₁.resolve_left h₂) _
  rw [abs_le, sub_le_iff_le_add, max_le_iff]
  refine ⟨?_, add_nonneg (fraction_mem hw _ _).1 (fraction_mem hw _ _).1,
    by linarith only [hp, hu]⟩
  rcases h with h | h
  · have hl : fraction w r n ≤ fraction w e n := by
      refine fraction_mono hw (fun i hi => of_not_not fun he => ?_) n
      exact ((h i he).resolve_left hi.1.not_gt).2.not_ge hi.2.le
    linarith only [hl, le_max_left (0 : ℝ) (fraction w p n - fraction w q n)]
  have hl : fraction w q n - fraction w (fun i => p i ∧ q i) n ≤ fraction w e n := by
    refine fraction_sub_le hw (fun i hi hn => of_not_not fun he => ?_) n
    exact hn ⟨((h i he).resolve_left hi.not_gt).2, hi⟩
  have hh : fraction w r n ≤ fraction w p n - fraction w (fun i => p i ∧ q i) n :=
    fraction_diff hw (fun _ hi => hi.1) (fun _ hi hj => hi.2.not_ge hj.2.le) (fun _ hi => hi.1) _
  linarith only [hl, hh, le_max_right (0 : ℝ) (fraction w p n - fraction w q n)]

/-- A uniform estimate using the observed marginal frequencies at the
same horizon, with no presumed limiting distribution. -/
def EmpiricalComparison (w X Y : ℕ → ℝ) :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x y,
    |max 0 (fraction w (fun i => X i < x) n - fraction w (fun i => Y i < y) n) -
      fraction w (fun i => X i < x ∧ y < Y i) n| < ε

theorem empirical_of_nested {A : Type*} {E : A → ℕ → Prop} (hw : Weights w) (h : UniformRare w E)
    (he : ∀ x y, ∃ a, Nested X Y x y (E a) ∨ Nested Y X y x (E a)) :
    EmpiricalComparison w X Y ∧ EmpiricalComparison w Y X := by
  constructor
  · intro ε hε
    filter_upwards [h ε hε] with n hn x y
    obtain ⟨a, ha⟩ := he x y
    exact (nested_bound hw.nonneg ha n).trans_lt (hn a)
  intro ε hε
  filter_upwards [h ε hε] with n hn y x
  obtain ⟨a, ha⟩ := he x y
  exact (nested_bound hw.nonneg ha.symm n).trans_lt (hn a)

end Rati.Learning.Occupation
