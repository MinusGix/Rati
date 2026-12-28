/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PlaceApproximation

/-!
# Approximating a whole row without changing its support

At each visible embedding we can specify a different target
distribution with the same support. Draw every coordinate
slightly short, then assign the deficit to one fixed label.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E D : Type} [Fintype E] [Fintype D] {σ : Law E} {ε δ : ℝ}

private theorem deficit (p : ProbDist D ℝ) (d₀ : D) (b : 0 < δ) (r : Fintype.card D * δ < ε)
    (g : D → ℝ) (w : ∀ d, (0 < g d ↔ 0 < p d) ∧ 0 ≤ g d ∧ g d ≤ p d ∧ p d - g d < δ) :
    ∀ d, ∀ z ∈ ({g d, g d + (1 - ∑ c, g c)} : Set ℝ), 0 ≤ z ∧ |z - p d| < ε := by
  have l : 0 ≤ 1 - ∑ d, g d := by
    rw [← p.sum_eq_one,← sum_sub_distrib]
    exact sum_nonneg fun d _ => sub_nonneg.mpr (w d).2.2.1
  have u : 1 - ∑ d, g d < ε := by
    rw [← p.sum_eq_one,← sum_sub_distrib]
    apply lt_of_le_of_lt _ r
    simpa using sum_le_sum (s := univ) fun d _ => (w d).2.2.2.le
  have en : δ < ε := by
    have : Nonempty D := ⟨d₀⟩
    have h : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast (Fintype.card_pos (α := D))
    exact (le_mul_of_one_le_left b.le h).trans_lt r
  intro d z k
  obtain ⟨_,i,j,t⟩ := w d
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at k
  rcases k with rfl|rfl <;> constructor
  all_goals first | linarith | (rw [abs_lt]; constructor <;> linarith)

theorem approximate_rows (a : (splitValues σ).Nonempty) (p : places σ → ProbDist D ℝ)
    (s : ∀ i j d, 0 < p i d ↔ 0 < p j d) (e : 0 < ε) :
    ∃ x : D → sourceField σ, ∑ d, x d = 1 ∧ (∀ d, (x d).val ∈ sourceRing σ) ∧
      ∀ (i : places σ) d, 0 ≤ i.val (x d) ∧ (0 < i.val (x d) ↔ 0 < p i d) ∧
        |i.val (x d) - p i d| < ε := by
  classical
  obtain ⟨_,q,m,t⟩ := split_data a
  let i₀ : places σ := ⟨realPlace σ,realPlace_mem σ⟩
  obtain ⟨d₀,_,l⟩ := exists_ne_zero_of_sum_ne_zero
    ((p i₀).sum_eq_one.trans_ne one_ne_zero)
  have h := lt_of_le_of_ne ((p i₀).nonneg d₀) l.symm
  let δ := ε / (Fintype.card D + 1)
  have r : 0 < δ := by unfold δ; positivity
  have u : Fintype.card D * δ < ε := by
    unfold δ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
  have v (d : D) : ∃ y : sourceField σ, y.val ∈ sourceRing σ ∧
      ∀ i : places σ, (0 < i.val y ↔ 0 < p i d) ∧
        0 ≤ i.val y ∧ i.val y ≤ p i d ∧ p i d - i.val y < δ := by
    by_cases b : 0 < p i₀ d
    · let U (i : places σ) := Set.Ioo (max 0 (p i d - δ)) (p i d)
      have n (i : places σ) : (U i).Nonempty :=
        Set.nonempty_Ioo.mpr (max_lt ((s _ _ d).mp b) (sub_lt_self _ r))
      obtain ⟨y,c,w⟩ := place_interpolation m _ t U (fun _ => isOpen_Ioo) n
      refine ⟨y,c,fun i => ?_⟩
      obtain ⟨l,z⟩ := max_lt_iff.mp (w i).1
      exact ⟨iff_of_true l ((s _ _ d).mp b),l.le,(w i).2.le,by linarith⟩
    refine ⟨0,zero_mem _,fun i => ?_⟩
    have z : p i d = 0 := le_antisymm (not_lt.mp (mt (s i i₀ d).mp b)) ((p i).nonneg d)
    simp [z,r]
  choose g k w using v
  let x (d : D) := g d + (if d = d₀ then 1 - ∑ c, g c else 0)
  refine ⟨x,?_,?_,fun i d => ?_⟩
  · simp [x,sum_add_distrib]
  · intro d
    unfold x
    split
    · change (sourceField σ).subtype (g d + (1 - ∑ c, g c)) ∈ sourceRing σ
      rw [map_add,map_sub,map_one,map_sum]
      exact add_mem (k d) (sub_mem (one_mem _) (sum_mem fun j _ => k j))
    simpa using k d
  let f := fun j => i.val (g j)
  have l := deficit (p i) d₀ r u f (fun j => w j i) d
  by_cases z : d = d₀
  · subst d
    have b := (s i₀ i d₀).mp h
    have g₀ := ((w d₀ i).1).mpr b
    have d : 0 ≤ 1 - ∑ j, f j :=
      sub_nonneg.mpr ((sum_le_sum fun j _ => (w j i).2.2.1).trans_eq (p i).sum_eq_one)
    have y := l (f d₀ + (1 - ∑ j, f j)) (by simp)
    simp only [x,ite_true,map_add,map_sub,map_one,map_sum]
    exact ⟨y.1,iff_of_true (add_pos_of_pos_of_nonneg g₀ d) b,y.2⟩
  have y := l (f d) (by simp)
  simp only [x,z,ite_false,add_zero]
  exact ⟨y.1,(w d i).1,y.2⟩

end Rati.Condensation.Law.Marginal.Arithmetic
