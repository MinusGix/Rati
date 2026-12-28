/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.TransferWeights
import Mathlib.Tactic.Positivity

/-!
# A small uniform perturbation on the interior nodes

Map all exterior nodes to the same interior default. Only their
total weight then enters the result, so every output weight is real.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
open scoped ComplexOrder ComplexConjugate

variable {Q : ℤ[X]} {δ : ℝ} {I : Type} [Fintype I]

section
variable {U : Type} {V : U → Prop}

open scoped Classical in
def prefer (d : Subtype V) (i : U) : Subtype V :=
  if v : V i then ⟨i,v⟩ else d

theorem prefer_visible (d i : Subtype V) : prefer d i.val = i := by
  rw [prefer,dite_eq_left i.property]

def blur [DecidableEq I] (δ : ℝ) (i j : I) : ℝ :=
  δ / Fintype.card I + if i = j then 1-δ else 0

theorem blur_total [DecidableEq I] (δ : ℝ) (i : I) : ∑ j, blur δ i j = 1 := by
  have t : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  simp only [blur,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,mem_univ,
    ↓reduceIte,mul_div_cancel₀ _ t,add_sub_cancel]

theorem blur_floor [DecidableEq I] (l : δ ≤ 1) (i j : I) :
    δ / (Fintype.card I : ℝ) ≤ blur δ i j := by
  unfold blur
  exact le_add_of_nonneg_right (by split <;> first | exact sub_nonneg.mpr l | exact le_rfl)

variable [Fintype (Subtype V)] [DecidableEq U]

def channel (d : Subtype V) (δ : ℝ) (i : U) (j : Subtype V) : ℂ :=
  blur δ (prefer d i) j

theorem channel_row (d : Subtype V) (g : 0 ≤ δ) (l : δ ≤ 1) (i : U) :
    Simplex (channel d δ i) := by
  constructor
  · unfold channel
    rw [← Complex.ofReal_sum,blur_total,Complex.ofReal_one]
  · intro j
    exact Complex.nonneg_iff.mpr ⟨(div_nonneg g (Nat.cast_nonneg _)).trans (blur_floor l _ _),rfl⟩

theorem channel_off (d : Subtype V) (g : 0 ≤ δ) {i : U} {j : Subtype V}
    (v : V i) (b : i ≠ j.val) : ‖channel d δ i j‖ ≤ δ := by
  have c : prefer d i ≠ j := by
    rw [prefer,dite_eq_left v]
    exact fun l => b (congrArg Subtype.val l)
  have z : (1 : ℝ) ≤ Fintype.card (Subtype V) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨d⟩
  rw [channel,blur,ite_eq_right c,add_zero,Complex.norm_of_nonneg (by positivity)]
  exact div_le_self g z

variable [Fintype U]

theorem push_real {u : U → ℂ} (a : ∑ i, u i = 1)
    (t : ∀ i, V i → ((u i).re : ℂ) = u i)
    (d : Subtype V) (δ : ℝ) (j : Subtype V) : conj (push u (channel d δ) j) =
      push u (channel d δ) j := by
  let c := channel d δ d.val j
  have e : push u (channel d δ) j = c + ∑ i, u i * (channel d δ i j - c) := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,a,one_mul,add_sub_cancel,push]
  have r : conj c = c := Complex.conj_ofReal _
  rw [e,map_add,r,map_sum]
  refine congrArg (c + ·) (sum_congr rfl fun i _ => ?_)
  by_cases l : V i
  · rw [map_mul,map_sub,r,Complex.conj_eq_iff_re.mpr (t i l),channel,Complex.conj_ofReal]
  · have w : channel d δ i j = c := by
      unfold c channel
      rw [prefer_visible,prefer,dite_eq_right l]
    rw [w,sub_self,mul_zero,map_zero]

theorem push_close {J : Type} [Fintype J] [DecidableEq I] {u : I → ℂ} {K : I → J → ℂ}
    {ε : ℝ} {i : I} (a : ∀ k, ‖u k - hit i k‖ ≤ ε) (b : ∀ k, Simplex (K k)) (j : J) :
    ‖push u K j - K i j‖ ≤ Fintype.card I * ε := by
  have e : push u K j - K i j = ∑ k, (u k - hit i k) * K k j := by
    simp only [push,sub_mul,sum_sub_distrib,hit,ite_mul,one_mul,zero_mul,
      sum_ite_eq,mem_univ,↓reduceIte]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (g := fun _ : I => ε) (fun k _ =>
      (norm_mul (u k - hit i k) (K k j)).le.trans
        ((mul_le_of_le_one_right (norm_nonneg _) ((b k).bound j)).trans (a k))))

theorem blurred {u : U → ℂ} {ε : ℝ} (a : ∑ i, u i = 1)
    (t : ∀ i, V i → ((u i).re : ℂ) = u i)
    (h : ∃ i : Subtype V, ∀ k, ‖u k - hit i.val k‖ ≤ ε)
    (d : Subtype V) (g : 0 ≤ δ) (l : δ ≤ 1)
    (e : Fintype.card U * ε ≤ δ / (Fintype.card (Subtype V) : ℝ)) :
    Simplex (push u (channel d δ)) := by
  refine ⟨push_total a (fun i => (channel_row d g l i).total),fun j => ?_⟩
  obtain ⟨i,b⟩ := h
  have z := (push_close b (channel_row d g l) j).trans (e.trans (blur_floor l (prefer d i.val) j))
  apply Complex.nonneg_iff.mpr
  refine ⟨?_,(Complex.conj_eq_iff_im.mp (push_real a t d δ j)).symm⟩
  have w := ((abs_le.mp ((Complex.abs_re_le_norm _).trans z)).1)
  rw [Complex.sub_re,channel,Complex.ofReal_re] at w
  linarith only [w]

end

variable {ε : ℝ} {K N : ℕ}

theorem Block.blurred (B : Block Q K N ε) (d : Interior Q) (g : 0 ≤ δ) (l : δ ≤ 1)
    (e : Fintype.card (Node Q) * ε ≤ δ / (Fintype.card (Interior Q) : ℝ))
    (x : Input B.size) : Simplex (push (B.u x) (channel d δ)) :=
  Consensus.blurred (B.exact_rows.total _) (B.real x) (B.near x) d g l e

end Rati.Condensation.Law.Marginal.Consensus
