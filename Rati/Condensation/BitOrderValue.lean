/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitHigher
public import Rati.Condensation.BitSlope

/-!
# Integer polynomial representatives for all finite inspection orders
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set
variable {Q P : ℤ[X]} {p y : ℝ} {r : ℕ} {D : Type} [Fintype D]

/-- A row entry for r further inspections. Its representative has
r vanishing derivatives and is positive at all interior conjugates
unless the entry is zero. -/
def OrderValue (Q : ℤ[X]) (p : ℝ) (r : ℕ) (y : ℝ) : Prop :=
  ∃ F : ℤ[X], aeval p F = y ∧ Q ^ r ∣ derivative F ∧
    (F ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1, aeval t Q = 0 → 0 < aeval t F)

theorem OrderValue.positive (h : OrderValue Q p r y) : PositiveValue Q p y := by
  obtain ⟨F,v,_,l⟩ := h
  exact ⟨F,v,l⟩

theorem OrderValue.mono (h : OrderValue Q p r y) {s : ℕ} (l : s ≤ r) :
    OrderValue Q p s y := by
  obtain ⟨F,v,b,u⟩ := h
  exact ⟨F,v,(pow_dvd_pow _ l).trans b,u⟩

@[simp] theorem order_zero : OrderValue Q p 0 y ↔ PositiveValue Q p y := by
  simp [OrderValue,PositiveValue]

theorem order_one (i : Irreducible Q) (z : aeval p Q = 0) :
    OrderValue Q p 1 y ↔ FlatValue Q p y := by
  unfold OrderValue FlatValue
  simp only [pow_one]
  refine exists_congr fun F => and_congr_right fun _ => and_congr_left fun _ =>
    ⟨?_,int_dvd i z⟩
  rintro ⟨A,a⟩
  rw [a,map_mul,z,zero_mul]

theorem order_value_iff (i : Irreducible Q) (z : aeval p Q = 0) :
    OrderValue Q p r y ↔ PositiveValue Q p y ∧ ∃ P, Contact p y (r+1) P := by
  refine ⟨fun h => ⟨h.positive,?_⟩,?_⟩
  · obtain ⟨P,b,d,_⟩ := h
    exact ⟨P,contact_of_slope z b d⟩
  rintro ⟨⟨H,v,a⟩,P,b⟩
  by_cases e : y = 0
  · exact ⟨0,by rw [map_zero,e],by simp,fun h => (h rfl).elim⟩
  have n : H ≠ 0 := fun l => e (by rw [← v,l,map_zero])
  obtain ⟨l,u⟩ := (contact_iff i z).mp b
  refine ⟨P,l,u,fun _ t c g => ?_⟩
  have h := transfer_zero i z (H := P-H) (by rw [map_sub,l,v,sub_self]) g
  rw [map_sub,sub_eq_zero] at h
  exact h.symm ▸ a n t c g

theorem Contact.fill_row [DecidableEq D] {H : D → ℤ[X]} {y : D → ℝ}
    (s : ∑ d, y d = 1) (h : ∀ d, Contact p (y d) r (H d)) (u d : D) :
    Contact p (y d) r (fill u H d) := by
  by_cases e : d = u
  · have a := (h d).add ((contact_C p r 1).sub (Contact.sum h))
    simpa [s,fill,e] using a
  simpa [fill,e] using h d

/-- Simultaneous interpolation keeping the full prescribed order. -/
theorem lift_order (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) (b : IsUnit (eval 1 Q))
    {y : D → ℝ} (s : ∑ d, y d = 1) (h : ∀ d, OrderValue Q p r (y d)) :
    ∃ P : D → ℤ[X], (∑ d, P d = 1) ∧ (∀ d, FullLayers (P d)) ∧
      ∀ d, Contact p (y d) (r+1) (P d) := by
  classical
  choose H v g a using h
  obtain ⟨u,_,m⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s.trans_ne one_ne_zero)
  have n : H u ≠ 0 := fun e => m (by rw [← v,e,map_zero])
  have w : aeval p ((∑ d, H d) - 1) = 0 := by simp only [map_sub,map_sum,v,s,map_one,sub_self]
  have c (d) (f : fill u H d ≠ 0) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (k : aeval t (Q ^ (r+1)) = 0) : 0 < aeval t (fill u H d) := by
    have e : aeval t Q = 0 := by rw [map_pow] at k; exact eq_zero_of_pow_eq_zero k
    have y := transfer_zero i z w e
    rw [map_sub,map_sum,map_one,sub_eq_zero] at y
    rw [fill_eval u H y]
    apply a d _ t (inside_root l b ht e) e
    by_cases j : d = u
    · exact j.symm ▸ n
    simpa [fill,j] using f
  obtain ⟨P,e,j,t⟩ := lift_full (Q := Q ^ (r+1)) (by rw [eval_pow]; exact l.pow _)
    (by rw [eval_pow]; exact b.pow _) (sum_fill u H) c
  refine ⟨P,e,j, fun d => ?_⟩
  have h' := Contact.fill_row s (fun d => contact_of_slope z (v d) (g d)) u d
  exact h'.replace z ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (t d))

end Rati.Condensation.Law.BitPoly
