/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentGrid
import Rati.Condensation.SpectrumTests

/-!
# Reading the profile from finitely many moments

Exact dual tests give coordinates for the indicator of each profile.
Independence of the orbit vectors then forces both the conjugation
rule and the normalization rule for those coordinates.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
open scoped ComplexConjugate
variable {D K J : Type} [Fintype D] {κ : Law D} {P : Spectrum κ K} [Fintype J]
    {b : J → ℝ} {β : K → J → ℂ}

def decode (β : K → J → ℂ) (v : J → ℂ) (k : K) := ∑ j, β k j * v j

variable [DecidableEq K]

def Decodes (P : Spectrum κ K) (b : J → ℝ) (β : K → J → ℂ) :=
  ∀ i k, decode β (fun j => act i (b j)) k = hit (P.node i) k

theorem decoder {A : Type} [Fintype A] {m : A → ℝ} (t : ∀ a, InLattice b (m a))
    {f : A → K → ℂ} (u : ∀ i k, ∑ a, act i (m a) * f a k = hit (P.node i) k) :
    ∃ β, Decodes P b β := by
  choose c e using t
  refine ⟨fun k j => ∑ a, (c a j : ℂ) * f a k,fun i k => ?_⟩
  simp only [decode,sum_mul]
  rw [sum_comm,← u i k]
  refine sum_congr rfl fun a _ => ?_
  rw [← InLattice.act_eq (e a),sum_mul]
  exact sum_congr rfl fun j _ => mul_right_comm ..

namespace Decodes

variable (l : Decodes P b β)
include l

theorem bar (h : LinearIndependent ℤ b) (k : K) (j : J) :
    β (P.bar k) j = conj (β k j) := by
  have z (i : Aut) : ∑ a, (β (P.bar k) a - conj (β k a)) * act i (b a) = 0 := by
    have e := congrArg (starRingEnd ℂ) (l (reflect i) k)
    simp only [decode,map_sum,map_mul,reflect_apply,starRingEnd_self_apply] at e
    have w : P.node i = P.bar k ↔ P.node (reflect i) = k := by
      rw [← P.bar_node,← (show Injective P.bar from
        (show LeftInverse P.bar P.bar from P.bar_bar).injective).eq_iff (a := P.node i)
          (b := P.bar k),P.bar_bar]
    unfold Decodes decode at l
    simp only [sub_mul,sum_sub_distrib,l,e,hit,w,apply_ite conj,map_one,map_zero,sub_self]
  exact sub_eq_zero.mp (independent_sum h z j)

theorem real {v : J → ℂ} (h : LinearIndependent ℤ b) (r : ∀ j, ((v j).re : ℂ) = v j)
    (k : P.Physical) : ((decode β v k.val).re : ℂ) = decode β v k.val := by
  apply Complex.conj_eq_iff_re.mp
  simp only [decode,map_sum,map_mul,← l.bar h,P.fixed,fun j => Complex.conj_eq_iff_re.mpr (r j)]

theorem read_re (h : LinearIndependent ℤ b) (v : J → ℂ) (k : K) :
    decode β (fun j => ((v j).re : ℂ)) k =
    (decode β v k + conj (decode β v (P.bar k))) / 2 := by
  simp only [decode,map_sum,map_mul,l.bar h,starRingEnd_self_apply,Complex.re_eq_add_conj,
    ← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]

variable [Fintype K]

theorem total (h : LinearIndependent ℤ b) {c : J → ℤ}
    (u : ∑ j, (c j : ℝ) * b j = 1) (v : J → ℂ) : ∑ k, decode β v k = normed c v := by
  have w (i : Aut) : ∑ j, ((∑ k, β k j) - (c j : ℂ)) * act i (b j) = 0 := by
    simp only [sub_mul,sum_sub_distrib,InLattice.act_eq u,map_one,sum_mul]
    rw [sum_comm]
    unfold Decodes decode at l
    simp only [l,hit_total,sub_self]
  unfold decode normed
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_mul,sub_eq_zero.mp (independent_sum h w j)]

end Decodes

end Rati.Condensation.Law.Marginal.Arithmetic
