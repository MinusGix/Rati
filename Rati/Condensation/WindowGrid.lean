/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.HighPowers
public import Rati.Condensation.IntegerMesh
import Mathlib.RingTheory.Bezout
import Mathlib.Tactic.Ring

/-!
# Repairing the constant moment with a realizable denominator

The integral relation for the constant in the high window has a
gcd g. The same coefficients certify both an adjustment on the
1/g grid and an integer polynomial representing 1/g.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial BitPoly
variable {Q : ℤ[X]} {p : ℝ} {L g : ℕ}

theorem Bias.grid (h : Bias Q p) {u : Node Q → ℂ} {N : ℕ}
    (t : ∀ j : Fin Q.natDegree, Mesh N (window (point Q) L u j))
    (k : ℕ) (l : k < L + Q.natDegree) : Mesh N (moment (point Q) u k) := by
  obtain ⟨a,w⟩ := h.high_moment L l
  rw [w]
  exact Mesh.sum fun j _ => Mesh.times _ (t j)

theorem Bias.grid_sum (h : Bias Q p) {u : Node Q → ℂ} {N : ℕ}
    (t : ∀ j : Fin Q.natDegree, Mesh N (window (point Q) L u j)) : Mesh N (∑ i, u i) := by
  simpa [moment] using h.grid t 0 (Nat.add_pos_right _ h.pos)

structure Anchor (Q : ℤ[X]) (L g : ℕ) where
  value : Node Q → ℂ
  total : ∑ i, value i = 1
  grid : ∀ j : Fin Q.natDegree, Mesh g (window (point Q) L value j)

namespace Bias

theorem anchor (h : Bias Q p) (L : ℕ) :
    ∃ g : ℕ, 0 < g ∧ IsCoprime Q (C (g:ℤ)) ∧ Nonempty (Anchor Q L g) := by
  obtain ⟨a,t⟩ := h.lift_power (k := 0) L (Nat.add_pos_right _ h.pos)
  let m := univ.gcd a
  let g := m.natAbs
  have div (j) : (g:ℤ) ∣ a j := Int.natAbs_dvd.mpr (gcd_dvd (mem_univ j))
  choose b c using div
  let F : ℤ[X] := ∑ j, C (b j) * X ^ (L + j.val)
  have v : (g:ℝ) * aeval p F = 1 := by
    have w := t h.main
    rw [main_point,pow_zero] at w
    apply Complex.ofReal_injective
    simp only [F,map_sum,map_mul,aeval_C,aeval_X,map_pow,algebraMap_int_eq,Int.coe_castRingHom,
      Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_one,
      Complex.ofReal_natCast,Complex.ofReal_intCast,mul_sum]
    rw [w]
    exact sum_congr rfl fun j _ => by rw [c,Int.cast_mul,Int.cast_natCast,mul_assoc]
  have pos : 0 < g := Nat.pos_of_ne_zero (by intro z; simp [z] at v)
  have cop : IsCoprime Q (C (g:ℤ)) := by
    obtain ⟨G,u⟩ := int_dvd h.irred h.root (H := 1 - C (g:ℤ) * F) (by
      rw [map_sub,map_one,map_mul,aeval_C,map_natCast,v,sub_self])
    exact ⟨G,F,by rw [mul_comm G,mul_comm F,← u,sub_add_cancel]⟩
  obtain ⟨y,d⟩ := univ.gcd_eq_sum_mul a
  let z (j) := m.sign * y j
  have w : ∑ j, a j * z j = (g:ℤ) := by
    unfold z
    simp only [mul_left_comm (a _) m.sign,← mul_sum,← d]
    exact Int.sign_mul_self m
  let r (j) := (z j:ℂ) / g
  let u := recover (point Q) L r
  have e : window (d := Q.natDegree) (point Q) L u = r :=
    window_recover (node_inj Q) h.nonzero h.count _ _
  have l : ∀ j : Fin Q.natDegree, Mesh g (window (point Q) L u j) := by
    rw [e]
    exact fun j => ⟨z j,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr pos.ne')⟩
  refine ⟨g,pos,cop,⟨u,?_,l⟩⟩
  have f (i) : 1 = ∑ j, (a j:ℂ) * point Q i ^ (L + j.val) := by simpa using t i
  calc
    ∑ i, u i = ∑ j, (a j:ℂ) * window (point Q) L u j := by
      simp only [window,moment,mul_sum]
      rw [sum_comm (s := univ) (t := univ)]
      refine sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← mul_one (u i),f i,mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = 1 := by
      rw [e]
      simp only [r,← mul_div_assoc,← sum_div,← Int.cast_mul,← Int.cast_sum,w,Int.cast_natCast]
      exact div_self (Nat.cast_ne_zero.mpr pos.ne')

end Bias

end Rati.Condensation.Law.Marginal.Consensus
