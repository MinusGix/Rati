/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitWindow
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Interpolating finite probability partitions at every root
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set Filter
variable {D : Type} [Fintype D] {Q : ℤ[X]} {p : ℝ}

/-- Add any residual to one distinguished label. -/
def fill [DecidableEq D] (u : D) (H : D → ℤ[X]) (d : D) :=
  H d + if d = u then 1 - ∑ i, H i else 0

theorem sum_fill [DecidableEq D] (u : D) (H : D → ℤ[X]) :
    ∑ d, fill u H d = 1 := by
  simp [fill, Finset.sum_add_distrib]

theorem fill_eval [DecidableEq D] (u : D) (H : D → ℤ[X])
    (s : ∑ i, aeval p (H i) = 1) (d : D) :
    aeval p (fill u H d) = aeval p (H d) := by
  by_cases h : d = u <;> simp [fill,h,s]

private theorem small_base (D : Type) [Fintype D] :
    ∃ m : ℕ, ∀ A : D → ℤ[X], (∀ d, A d = 0 ∨ A d = cross ^ m) →
      ∀ t ∈ Icc (0 : ℝ) 1, aeval t (∑ i, A i) < 1 := by
  obtain ⟨m,b⟩ := damp (A := C (Fintype.card D : ℤ)) (B := cross) (fun t v _ => by
    rw [abs_of_nonneg (cross_le v).1]
    exact (cross_le v).2.trans_lt (by norm_num))
  refine ⟨m, fun A a t l => ?_⟩
  have h := (abs_lt.mp (b t l)).2
  rw [map_mul,aeval_C] at h
  have s : ∑ _ : D, aeval t (cross ^ m) =
      algebraMap ℤ ℝ (Fintype.card D : ℤ) * aeval t (cross ^ m) := by simp
  rw [map_sum]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (s.trans_lt h)
  rcases a i with u|u
  · rw [u,map_zero,map_pow]
    exact pow_nonneg (cross_le l).1 _
  rw [u]

/-- Simultaneous interpolation with integer coefficients. At the roots,
each nonzero label is positive. Elsewhere a fallback distribution takes
over, preserving the total and making all word counts nonnegative. -/
theorem lift_partition (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q))
    {H : D → ℤ[X]} (s : ∑ i, H i = 1)
    (a : ∀ d, H d ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, aeval t Q = 0 → 0 < aeval t (H d)) :
    ∃ P : D → ℤ[X], (∑ d, P d = 1) ∧ (∀ d, Admissible (P d)) ∧
      ∀ d, Q ^ 2 ∣ P d - H d := by
  classical
  obtain ⟨W,w⟩ := window l r
  obtain ⟨u,h⟩ : ∃ u, H u ≠ 0 := by
    by_contra! e
    simp [e] at s
  obtain ⟨m,b⟩ := small_base D
  let A (d : D) := if H d = 0 then (0 : ℤ[X]) else cross ^ m
  have v (d) : A d = 0 ∨ A d = cross ^ m := by unfold A; split <;> simp
  let B := fill u A
  let P (k : ℕ) (d : D) := B d + (cross * W)^k * (H d - B d)
  have good : ∀ᶠ k : ℕ in atTop, ∀ d, Admissible (P k d) := by
    refine eventually_all.mpr fun d => ?_
    by_cases e : d = u
    · subst d
      have c (t : ℝ) (y : t ∈ Icc (0 : ℝ) 1) : 0 < aeval t (B u) := by
        simp only [B,fill,ite_true,map_add,map_sub,map_one,A,h,ite_false,map_pow]
        exact add_pos_of_nonneg_of_pos (pow_nonneg (cross_le y).1 _)
          (sub_pos.mpr (b A v t y))
      simpa only [pow_zero,one_mul,P] using w.mix 0 c (a u h)
    by_cases f : H d = 0
    · have c : Admissible 0 := ⟨0,fun n _ k => by simp [layer]⟩
      exact Eventually.of_forall fun k => by simpa [P,B,fill,e,A,f] using c
    have g : B d = cross ^ m := by simp [B,fill,e,A,f]
    have c (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : 0 < aeval t (1 : ℤ[X]) := by simp
    simpa only [P,g,mul_one] using w.mix m c (a d f)
  obtain ⟨k,c⟩ := good.exists
  refine ⟨P k,?_,c,fun d => ?_⟩
  · simp only [P, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      B, sum_fill,s,sub_self,mul_zero,add_zero]
  rw [show P k d - H d = ((cross * W)^k - 1) * (H d - B d) by unfold P; ring]
  exact dvd_mul_of_dvd_left (w.flat.trans (sub_one_dvd_pow_sub_one _ _)) _

/-- The integer polynomial value ring of a real bias. -/
def Value (p y : ℝ) := ∃ H : ℤ[X], aeval p H = y

/-- A zero label, or a value represented by an integer polynomial
positive at every interior root. For a full partition this also enforces
the upper bound via the other labels. -/
def PositiveValue (Q : ℤ[X]) (p y : ℝ) :=
  ∃ H : ℤ[X], aeval p H = y ∧
    (H ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1, aeval t Q = 0 → 0 < aeval t H)

theorem PositiveValue.value {y : ℝ} (a : PositiveValue Q p y) : Value p y := by
  obtain ⟨H,h,_⟩ := a
  exact ⟨H,h⟩

theorem Value.positive {y : ℝ} (a : Value p y) (h : 0 ≤ y)
    (u : ∀ t ∈ Ioo (0 : ℝ) 1, aeval t Q = 0 → t = p) :
    PositiveValue Q p y := by
  obtain ⟨H,b⟩ := a
  rcases h.eq_or_lt with rfl|c
  · exact ⟨0,map_zero _,fun e => (e rfl).elim⟩
  exact ⟨H,b, fun _ t l z => by rw [u t l z,b]; exact c⟩

/-- A relation between values holds at every real conjugate. -/
theorem transfer_zero (i : Irreducible Q) (z : aeval p Q = 0)
    {H : ℤ[X]} (h : aeval p H = 0) {t : ℝ} (b : aeval t Q = 0) :
    aeval t H = 0 := by
  obtain ⟨A,rfl⟩ := int_dvd i z h
  rw [map_mul,b,zero_mul]

theorem inside_root (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : aeval t Q = 0) : t ∈ Ioo (0 : ℝ) 1 := by
  rw [aeval_def,eval₂_eq_eval_map] at k
  refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
  · rintro rfl
    have v := eval_map_apply (p := Q) (algebraMap ℤ ℝ) 0
    rw [map_zero,k] at v
    exact (l.map (algebraMap ℤ ℝ)).ne_zero v.symm
  rintro rfl
  have v := eval_map_apply (p := Q) (algebraMap ℤ ℝ) 1
  rw [map_one,k] at v
  exact (r.map (algebraMap ℤ ℝ)).ne_zero v.symm

theorem congruent_values {P H : ℤ[X]} (z : aeval p Q = 0) (h : Q ^ 2 ∣ P - H) :
    aeval p P = aeval p H ∧ aeval p (derivative P) = aeval p (derivative H) := by
  obtain ⟨G,e⟩ := h
  rw [← sub_eq_zero, ← map_sub, e, ← sub_eq_zero (a := aeval p (derivative P)), ← map_sub,
    ← map_sub, e]
  simp [pow_two,derivative_mul,z]

theorem interpolate (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q))
    {H : D → ℤ[X]} (e : ∑ d, aeval p (H d) = 1)
    (a : ∀ d, H d ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1, aeval t Q = 0 → 0 < aeval t (H d)) :
    ∃ P : D → ℤ[X], (∑ d, P d = 1) ∧ (∀ d, Admissible (P d)) ∧
      (∀ d, aeval p (P d) = aeval p (H d)) ∧
      ((∀ d, aeval p (derivative (H d)) = 0) → ∀ d, aeval p (derivative (P d)) = 0) := by
  classical
  obtain ⟨u,_,g⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
  have m : H u ≠ 0 := fun b => g (by rw [b,map_zero])
  have w : aeval p ((∑ d, H d) - 1) = 0 := by rw [map_sub,map_sum,e,map_one,sub_self]
  have c (d) (b : fill u H d ≠ 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (k : aeval t Q = 0) : 0 < aeval t (fill u H d) := by
    have o := inside_root l r ht k
    have f := transfer_zero i z w k
    rw [map_sub,map_sum,map_one,sub_eq_zero] at f
    rw [fill_eval u H f]
    apply a d _ t o k
    by_cases j : d = u
    · exact j.symm ▸ m
    simpa [fill,j] using b
  obtain ⟨P,q,b,t⟩ := lift_partition l r (sum_fill u H) c
  refine ⟨P,q,b,fun d => (congruent_values z (t d)).1.trans (fill_eval u H e d),?_⟩
  intro h d
  rw [(congruent_values z (t d)).2]
  by_cases v : d = u <;> simp [fill,v,h, map_sum]

theorem lift_values (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q))
    {y : D → ℝ} (s : ∑ d, y d = 1) (h : ∀ d, PositiveValue Q p (y d)) :
    ∃ P : D → ℤ[X], (∑ d, P d = 1) ∧ (∀ d, Admissible (P d)) ∧
      ∀ d, aeval p (P d) = y d := by
  choose H v a using h
  have e : ∑ d, aeval p (H d) = 1 := by simp only [v,s]
  obtain ⟨P,q,b,t,_⟩ := interpolate i z l r e a
  exact ⟨P,q,b, fun d => (t d).trans (v d)⟩

end Rati.Condensation.Law.BitPoly
