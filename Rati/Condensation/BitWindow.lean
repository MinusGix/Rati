/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitInverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Localizing probabilities near the conjugate biases
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set Finset
variable {Q P W H : ℤ[X]}

/-- An integer polynomial in [0,1] peaking exactly on the specified
roots. It vanishes to first order at both endpoints. -/
structure Window (Q W : ℤ[X]) : Prop where
  pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < aeval x W
  le : ∀ x ∈ Icc (0 : ℝ) 1, aeval x (cross * W) ≤ 1
  peak : ∀ x ∈ Icc (0 : ℝ) 1, aeval x (cross * W) = 1 ↔ aeval x Q = 0
  flat : Q ^ 2 ∣ cross * W - 1

theorem Window.nonneg (w : Window Q W) (x : ℝ) (l : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ aeval x (cross * W) := by
  rw [map_mul]
  exact mul_nonneg (cross_le l).1 (w.pos x l).le

theorem window (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) :
    ∃ W, Window Q W := by
  obtain ⟨U,b⟩ := cross_dvd l r
  have c : Continuous (fun x : ℝ => -(aeval x U)) := U.continuous_aeval.neg
  obtain ⟨x,_,a⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    c.continuousOn
  obtain ⟨m,h⟩ := exists_nat_gt (-(aeval x U))
  let D := 1 - cross
  let G := ∑ i ∈ range m, D ^ i
  let W := G + U * D ^ m
  have y (t : ℝ) (v : t ∈ Icc (0 : ℝ) 1) :
      0 < aeval t D ∧ aeval t D ≤ 1 := by
    have e := cross_le v
    simp only [D,map_sub,map_one]
    constructor <;> linarith only [e.1,e.2]
  have e : cross * W = 1 - Q ^ 2 * D ^ m := by
    have f : G * (D - 1) = D ^ m - 1 := geom_sum_mul D m
    rw [show D - 1 = -cross by unfold D; ring] at f
    unfold W
    linear_combination -f - D ^ m * b
  refine ⟨W,?_,?_,?_,⟨-(D ^ m),by rw [e]; ring⟩⟩
  · intro t v
    have z := mul_lt_mul_of_pos_right ((a v).trans_lt h) (pow_pos (y _ v).1 m)
    have u : (m : ℝ) * aeval t D ^ m ≤ aeval t G := by
      unfold G
      rw [map_sum, ← nsmul_eq_mul, ← card_range m, ← sum_const]
      simp only [card_range]
      exact sum_le_sum fun i w => by
        rw [map_pow]
        exact pow_le_pow_of_le_one (y t v).1.le (y t v).2 (mem_range.mp w).le
    unfold W
    rw [map_add,map_mul,map_pow]
    linarith only [u,z]
  · intro t v
    rw [e,map_sub,map_one,map_mul,map_pow,map_pow]
    exact sub_le_self _ (mul_nonneg (sq_nonneg _) (pow_nonneg (y _ v).1.le _))
  intro t v
  have d := (pow_pos (y _ v).1 m).ne'
  simp [e,d]

open Filter

/-- Keep a correction at the roots, shrink it elsewhere. A single
power works everywhere, including near the roots. -/
theorem Window.correct (w : Window Q W) (a : ∀ t ∈ Icc (0 : ℝ) 1, 0 < aeval t P)
    (b : ∀ t ∈ Icc (0 : ℝ) 1, aeval t Q = 0 → 0 < aeval t (P + H)) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) 1, 0 < aeval t (P + (cross * W)^k * H) := by
  let U (k : ℕ) := {x : Icc (0 : ℝ) 1 | 0 < aeval x.val (P + (cross * W)^k * H)}
  have op (k) : IsOpen (U k) := isOpen_lt continuous_const
    ((P + (cross * W)^k * H).continuous_aeval.comp continuous_subtype_val)
  have cover : (Set.univ : Set (Icc (0 : ℝ) 1)) ⊆ ⋃ k, U k := by
    rintro ⟨t,v⟩ _
    apply mem_iUnion.mpr
    by_cases q : aeval t Q = 0
    · exact ⟨0,by simpa [U] using b t v q⟩
    rcases le_or_gt 0 (aeval t H) with h|h
    · exact ⟨0,by simpa [U] using add_pos_of_pos_of_nonneg (a _ v) h⟩
    have l := (w.le t v).lt_of_ne (mt (w.peak t v).mp q)
    obtain ⟨k,g⟩ := exists_pow_lt_of_lt_one (div_pos (a _ v) (neg_pos.mpr h)) l
    refine ⟨k,?_⟩
    change 0 < aeval t _
    rw [map_add,map_mul,map_pow]
    rw [lt_div_iff₀ (neg_pos.mpr h),mul_neg] at g
    exact neg_lt_iff_pos_add.mp g
  have mono {k m : ℕ} (i : k ≤ m) : U k ⊆ U m := by
    rintro ⟨t,v⟩ h
    simp only [U, mem_ofPred_eq, map_add,map_mul,map_pow] at h ⊢
    rcases le_total 0 (aeval t H) with s|s
    · exact add_pos_of_pos_of_nonneg (a _ v) (mul_nonneg (pow_nonneg
        (by rw [← map_mul]; exact w.nonneg _ v) _) s)
    have g := mul_le_mul_of_nonpos_right
      (pow_le_pow_of_le_one (w.nonneg _ v) (w.le _ v) i) s
    rw [map_mul] at g
    exact h.trans_le (add_le_add_right g _)
  obtain ⟨k,h⟩ := isCompact_univ.elim_directed_cover U op cover
    (fun i j => ⟨max i j, mono (le_max_left _ _), mono (le_max_right _ _)⟩)
  exact (eventually_ge_atTop k).mono fun _ l t v =>
    mono l (h (mem_univ (⟨t,v⟩ : Icc (0 : ℝ) 1)))

theorem Admissible.cross_pow (a : Admissible P) (m : ℕ) :
    Admissible (cross ^ m * P) := by
  induction m with
  | zero => simpa using a
  | succ m ih =>
    rw [pow_succ',mul_assoc,cross,mul_assoc]
    exact ih.right.left

/-- A fallback label of probability T^m P can be replaced near
the roots by any integer polynomial positive there. -/
theorem Window.mix_factor (w : Window Q W) (m : ℕ)
    (a : ∀ t ∈ Icc (0 : ℝ) 1, 0 < aeval t P)
    (b : ∀ t ∈ Icc (0 : ℝ) 1, aeval t Q = 0 → 0 < aeval t H) :
    ∀ᶠ k : ℕ in atTop, ∃ A : ℤ[X],
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < aeval t A) ∧
      cross ^ m * P + (cross * W) ^ k * (H - cross ^ m * P) = cross ^ m * A := by
  have h := w.correct (H := W ^ m * (H - cross ^ m * P)) a (by
    intro t v q
    have y := (w.peak t v).mpr q
    rw [map_mul] at y
    rw [show P + W ^ m * (H - cross ^ m * P) =
      W ^ m * H + (1 - (cross * W)^m) * P by rw [mul_pow]; ring]
    rw [map_add,map_mul,map_mul,map_sub,map_pow,map_pow,map_mul,y,one_pow,map_one,
      sub_self,zero_mul,add_zero]
    exact mul_pos (pow_pos (w.pos t v) _) (b t v q))
  obtain ⟨N,s⟩ := eventually_atTop.mp h
  refine (eventually_ge_atTop (N + m)).mono fun k l => ?_
  let d := k - m
  refine ⟨_, s d (by unfold d; omega), ?_⟩
  rw [show k = d + m by unfold d; omega, pow_add, mul_pow]
  ring

theorem Window.mix (w : Window Q W) (m : ℕ)
    (a : ∀ t ∈ Icc (0 : ℝ) 1, 0 < aeval t P)
    (b : ∀ t ∈ Icc (0 : ℝ) 1, aeval t Q = 0 → 0 < aeval t H) :
    ∀ᶠ k : ℕ in atTop, Admissible
      (cross ^ m * P + (cross * W) ^ k * (H - cross ^ m * P)) := by
  refine (w.mix_factor m a b).mono fun _ h => ?_
  obtain ⟨A,v,e⟩ := h
  rw [e]
  exact (of_positive v).cross_pow m

end Rati.Condensation.Law.BitPoly
