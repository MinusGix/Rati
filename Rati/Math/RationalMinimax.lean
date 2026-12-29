/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Function.Iterate

/-!
# Exact minimax for finite rational games

Elimination of nonnegative variables gives the rational Farkas alternative
and a finite family of tests valid simultaneously for all right-hand sides.
Apply it to a skew-symmetric game on pairs of pure actions. The two marginals
of one rational equilibrium supply both minimax strategies, with no appeal
to limits, rounding, or a real-valued separation theorem.
-/

public section

namespace Rati.Math

open Finset

section Elimination

variable {V K : Type} [Fintype K]

private def dot (x f : K → ℚ) := ∑ i, x i * f i

/-- Eliminate a single nonnegative variable from the inequalities
`d i ≤ t * g i`. The rows of `P` check each nonpositive coefficient and
compare each lower bound with each upper bound. -/
private theorem eliminate (g : K → ℚ) :
    ∃ P : K ⊕ (K × K) → K → ℚ,
      (∀ j i, 0 ≤ P j i) ∧ (∀ j, dot (P j) g ≤ 0) ∧
      ∀ d : K → ℚ, (∀ j, dot (P j) d ≤ 0) → ∃ t : ℚ, 0 ≤ t ∧ ∀ i, d i ≤ t * g i := by
  classical
  -- Inapplicable rows are zero, so the row count is independent of g.
  let P : K ⊕ (K × K) → K → ℚ := Sum.elim
    (fun i k => if g i ≤ 0 ∧ i = k then 1 else 0)
    (fun ij k => if 0 < g ij.1 ∧ g ij.2 < 0 then
      (if ij.1 = k then 1 / g ij.1 else 0) + (if ij.2 = k then 1 / (-g ij.2) else 0)
      else 0)
  have single (i : K) (hi : g i ≤ 0) (d : K → ℚ) :
      dot (P (.inl i)) d = d i := by
    simp [dot, P, hi, ite_mul]
  have pair (i j : K) (hi : 0 < g i) (hj : g j < 0) (d : K → ℚ) :
      dot (P (.inr (i,j))) d = d i / g i + d j / (-g j) := by
    simp [dot, P, hi, hj, add_mul, ite_mul, sum_add_distrib, div_eq_mul_inv]
    simp [mul_comm]
  refine ⟨P, ?_, ?_, ?_⟩
  · rintro (i | ⟨i,j⟩) k
    · simp only [P, Sum.elim_inl]
      split <;> simp
    · simp only [P, Sum.elim_inr]
      split
      next h =>
        apply add_nonneg
        · split
          · exact div_nonneg zero_le_one h.1.le
          · exact le_rfl
        · split
          · exact div_nonneg zero_le_one (neg_nonneg.mpr h.2.le)
          · exact le_rfl
      exact le_rfl
  · rintro (i | ⟨i,j⟩)
    · by_cases h : g i ≤ 0
      · rw [single i h]
        exact h
      · simp [dot, P, h]
    · by_cases h : 0 < g i ∧ g j < 0
      · rw [pair i j h.1 h.2, div_neg, div_self h.1.ne', div_self h.2.ne, add_neg_cancel]
      · simp [dot, P, h]
  · intro d h
    let L := {i : K // 0 < g i}
    let low : Option L → ℚ := fun o => o.elim 0 fun i => d i.val / g i.val
    let t := univ.sup' univ_nonempty low
    refine ⟨t, le_sup' low (mem_univ none), fun j => ?_⟩
    rcases lt_or_ge 0 (g j) with hj | hj
    · exact (div_le_iff₀ hj).mp (le_sup' low (mem_univ (some (⟨j,hj⟩ : L))))
    have hd : d j ≤ 0 := (single j hj d) ▸ h (.inl j)
    rcases hj.eq_or_lt with he | hneg
    · simpa [he] using hd
    have upper : t ≤ -d j / (-g j) := by
      apply sup'_le
      rintro (_ | i) _
      · exact div_nonneg (neg_nonneg.mpr hd) (neg_nonneg.mpr hj)
      · have e := h (.inr (i.val,j))
        rw [pair i.val j i.property hneg] at e
        rw [neg_div]
        exact (le_sub_iff_add_le.mpr e).trans_eq (zero_sub _)
    have e := (le_div_iff₀ (neg_pos.mpr hneg)).mp upper
    rwa [mul_neg, neg_le_neg_iff] at e

private theorem dot_sum (s : Finset V) (x : V → ℚ) (M : V → K → ℚ) (y : K → ℚ) :
    dot y (fun k => ∑ v ∈ s, x v * M v k) = ∑ v ∈ s, x v * dot y (M v) := by
  simp only [dot, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Uniform row count after eliminating `v` variables from `k` inequalities.
Each stage retains one slot per old row and one per ordered pair of rows.
Zero and repeated tests are allowed. -/
@[expose] def farkasBound (v k : ℕ) : ℕ := (fun m : ℕ => m + m * m)^[v] k

/-- Lift the entire family of tests for the projected system by taking
nonnegative linear combinations of the projection rows. -/
private theorem finite_rows (s : Finset V) :
    ∀ {K : Type} [Fintype K] (M : V → K → ℚ),
    ∃ y : Fin (farkasBound s.card (Fintype.card K)) → K → ℚ,
      (∀ j k, 0 ≤ y j k) ∧ (∀ j v, v ∈ s → dot (y j) (M v) ≤ 0) ∧
      ∀ r : K → ℚ, (∀ j, dot (y j) r ≤ 0) →
        ∃ x : V → ℚ, (∀ v, 0 ≤ x v) ∧ ∀ k, r k ≤ ∑ v ∈ s, x v * M v k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro K _ M
    simp only [card_empty, farkasBound, Function.iterate_zero_apply]
    let e := Fintype.equivFin K
    refine ⟨fun j k => if e k = j then 1 else 0, ?_, by simp, fun r hr => ?_⟩
    · intro j k
      dsimp only
      split <;> simp
    · refine ⟨fun _ => 0, fun _ => le_rfl, fun i => ?_⟩
      simpa [dot, ite_mul] using hr (e i)
  | @insert a s ha ih =>
    intro K _ M
    obtain ⟨P, hp, col, lift⟩ := eliminate (M a)
    have count : farkasBound (insert a s).card (Fintype.card K) =
        farkasBound s.card (Fintype.card (K ⊕ (K × K))) := by
      rw [card_insert_of_notMem ha, Fintype.card_sum, Fintype.card_prod]
      rfl
    rw [count]
    obtain ⟨z,hz,hcol,step⟩ := ih (fun v j => dot (P j) (M v))
    let y := fun t i => ∑ j, z t j * P j i
    have e (t) (f : K → ℚ) : dot (y t) f = dot (z t) (fun j => dot (P j) f) := by
      simp only [y, dot, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    refine ⟨y, fun t i => sum_nonneg fun j _ => mul_nonneg (hz t j) (hp j i), ?_, ?_⟩
    · intro t v hv
      rw [e]
      rcases mem_insert.mp hv with rfl | hv
      · exact sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hz t j) (col j)
      · exact hcol t v hv
    intro r hr
    obtain ⟨x,hx,hsol⟩ := step (fun j => dot (P j) r) fun t => (e t r) ▸ hr t
    obtain ⟨t,ht,hfit⟩ := lift (fun i => r i - ∑ v ∈ s, x v * M v i) (by
      intro j
      rw [show dot (P j) (fun i => r i - ∑ v ∈ s, x v * M v i) =
          dot (P j) r - dot (P j) (fun i => ∑ v ∈ s, x v * M v i) by
            simp only [dot, mul_sub, sum_sub_distrib],
        dot_sum, sub_nonpos]
      exact hsol j)
    refine ⟨fun v => if v = a then t else x v, fun v => ?_, fun i => ?_⟩
    · dsimp only
      split
      · exact ht
      · exact hx v
    · simp only [sum_insert ha]
      have rest : (∑ v ∈ s, (if v = a then t else x v) * M v i) = ∑ v ∈ s, x v * M v i :=
        sum_congr rfl fun v hv => by rw [ite_eq_right (ne_of_mem_of_not_mem hv ha)]
      rw [rest]
      exact sub_le_iff_le_add.mp (hfit i)

/-- For every matrix a fixed finite family of nonnegative row combinations
detects infeasibility for every right-hand side. Its size depends only on
the two dimensions. -/
theorem rational_farkas_bank [Fintype V] (M : V → K → ℚ) :
    ∃ y : Fin (farkasBound (Fintype.card V) (Fintype.card K)) → K → ℚ,
      (∀ j k, 0 ≤ y j k) ∧ (∀ j v, ∑ k, y j k * M v k ≤ 0) ∧
      ∀ r : K → ℚ, (∀ j, ∑ k, y j k * r k ≤ 0) →
        ∃ x : V → ℚ, (∀ v, 0 ≤ x v) ∧ ∀ k, r k ≤ ∑ v, x v * M v k := by
  simpa only [dot, card_univ, mem_univ, true_implies] using finite_rows univ M

/-- The number of tests can be chosen even before the matrix is known. -/
theorem rational_farkas_finite (V K : Type) [Fintype V] [Fintype K] :
    ∃ n : ℕ, ∀ M : V → K → ℚ, ∃ y : Fin n → K → ℚ,
      (∀ j k, 0 ≤ y j k) ∧ (∀ j v, ∑ k, y j k * M v k ≤ 0) ∧
      ∀ r : K → ℚ, (∀ j, ∑ k, y j k * r k ≤ 0) →
        ∃ x : V → ℚ, (∀ v, 0 ≤ x v) ∧ ∀ k, r k ≤ ∑ v, x v * M v k :=
  ⟨_, rational_farkas_bank⟩

/-- A finite system `Mᵀ x ≥ r, x ≥ 0` has a rational solution exactly
when no nonnegative combination of its rows gives a contradiction. -/
theorem rational_farkas [Fintype V] (M : V → K → ℚ) (r : K → ℚ) :
    (∃ x : V → ℚ, (∀ v, 0 ≤ x v) ∧ ∀ i, r i ≤ ∑ v, x v * M v i) ↔
      ∀ y : K → ℚ, (∀ i, 0 ≤ y i) → (∀ v, ∑ i, y i * M v i ≤ 0) → ∑ i, y i * r i ≤ 0 := by
  constructor
  · rintro ⟨x,hx,h⟩ y hy hcol
    calc
      _ ≤ dot y (fun i => ∑ v, x v * M v i) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hy i)
      _ = _ := dot_sum _ _ _ _
      _ ≤ 0 := sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (hx v) (hcol v)
  · intro h
    obtain ⟨y,hn,hM,cert⟩ := rational_farkas_bank M
    exact cert r fun j => h (y j) (hn j) (hM j)

end Elimination

/-- A finite skew-symmetric game admits a rational mixture guaranteeing
zero. A separating witness would have to lose strictly against itself. -/
private theorem skew_mixture {S : Type} [Fintype S] [Nonempty S]
    (g : S → S → ℚ) (skew : ∀ a b, g a b = -g b a) :
    ∃ p : S → ℚ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ ∀ b, 0 ≤ ∑ a, p a * g a b := by
  let M := fun a (o : Option S) => o.elim 1 (g a)
  let r := fun o : Option S => o.elim (1 : ℚ) fun _ => 0
  have noSep (y : Option S → ℚ) (hy : ∀ i, 0 ≤ y i)
      (hc : ∀ a, ∑ i, y i * M a i ≤ 0) : ∑ i, y i * r i ≤ 0 := by
    suffices y none ≤ 0 by simpa [Fintype.sum_option, r]
    let w := fun a => y (some a)
    have bounds : ∀ a, y none + ∑ b, w b * g a b ≤ 0 := by
      simpa [Fintype.sum_option, M, w] using hc
    have self : (∑ a, w a * ∑ b, w b * g a b) = 0 := by
      let f := fun a b => w a * (w b * g a b)
      have e : (∑ a, ∑ b, f a b) = -∑ a, ∑ b, f a b := by
        conv_lhs => rw [sum_comm]
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun b _ => ?_
        simp only [f]
        rw [skew b a, mul_neg, mul_neg, mul_left_comm]
      simp only [mul_sum]
      exact eq_zero_of_neg_eq e.symm
    have nn : ∀ a, 0 ≤ w a := fun a => hy (some a)
    rcases (sum_nonneg fun a _ => nn a : 0 ≤ ∑ a, w a).eq_or_lt with zero | pos
    · have he := (sum_eq_zero_iff_of_nonneg fun a _ => nn a).mp zero.symm
      have e : ∀ a, w a = 0 := fun a => he a (mem_univ a)
      simpa [e] using bounds (Classical.arbitrary S)
    · have e := sum_nonpos (s := univ) fun a _ =>
        mul_nonpos_of_nonneg_of_nonpos (nn a) (bounds a)
      simp only [mul_add, sum_add_distrib, ← sum_mul, self, add_zero] at e
      exact nonpos_of_mul_nonpos_right e pos
  obtain ⟨x,hx,h⟩ := (rational_farkas M r).mpr noSep
  have pos : 0 < ∑ a, x a := lt_of_lt_of_le zero_lt_one (by simpa [r, M] using h none)
  refine ⟨fun a => x a / ∑ b, x b, fun a => div_nonneg (hx a) pos.le, ?_, fun b => ?_⟩
  · rw [← sum_div, div_self pos.ne']
  · simp only [div_mul_eq_mul_div, ← sum_div]
    exact div_nonneg (h (some b)) pos.le

/-- Finite rational minimax. Both players attain the same value with
rational probabilities, for arbitrary signed rational payoffs. -/
theorem rational_minimax {A I : Type} [Fintype A] [Fintype I] [Nonempty A] [Nonempty I]
    (u : A → I → ℚ) :
    ∃ (p : A → ℚ) (w : I → ℚ) (z : ℚ),
      ((∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1) ∧ ((∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1) ∧
      (∀ i, z ≤ ∑ a, p a * u a i) ∧ (∀ a, ∑ i, w i * u a i ≤ z) := by
  let g := fun x y : A × I => u x.1 y.2 - u y.1 x.2
  obtain ⟨q,hq,one,win⟩ := skew_mixture g (fun _ _ => (neg_sub _ _).symm)
  let p := fun a => ∑ i, q (a,i)
  let w := fun i => ∑ a, q (a,i)
  have gap (a : A) (i : I) : ∑ j, w j * u a j ≤ ∑ b, p b * u b i := by
    have h := win (a,i)
    simp only [g, mul_sub, sum_sub_distrib, sub_nonneg] at h
    rw [Fintype.sum_prod_type_right (fun x : A × I => q x * u a x.2),
      Fintype.sum_prod_type (fun x : A × I => q x * u x.1 i)] at h
    simpa only [p, w, sum_mul] using h
  let f := fun a => ∑ i, w i * u a i
  refine ⟨p, w, univ.sup' univ_nonempty f,
    ⟨fun a => sum_nonneg fun i _ => hq (a,i), ?_⟩,
    ⟨fun i => sum_nonneg fun a _ => hq (a,i), ?_⟩, fun i => ?_, fun a => ?_⟩
  · exact (Fintype.sum_prod_type q).symm.trans one
  · exact (Fintype.sum_prod_type_right q).symm.trans one
  · exact sup'_le _ _ fun a _ => gap a i
  · exact le_sup' f (mem_univ a)

end Rati.Math
