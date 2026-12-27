/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.VanishingPairs
public import Rati.Condensation.NodeBounds

/-!
# Corrections whose coefficients are free to change

On the smaller agreement balls each basis element vanishes
separately. The expansion only bounds these basis elements, so
the size of a chosen integral representative is immaterial.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {p A : ℝ} {t r : ℕ} {x : Config Q t}

structure Protected (r : ℕ) (A : ℝ) (f : Config Q t → ℂ) : Prop where
  degree : Box (point Q) (fun _ => Q.natDegree) f
  vanish : ∀ y i, Tolerates r y i → f y = 0
  size : ∀ y, ‖f y‖ ≤ A^(10*t)

abbrev Index (Q : ℤ[X]) (t : ℕ) := Config Q t × Powers Q t

namespace Bounds

variable (s : Bounds Q A)
include s

theorem basis {f : Config Q t → ℂ} (g : Box (point Q) (fun _ => 1) f)
    (v : ∀ y i, Tolerates r y i → f y = 0) (l : ∀ y, ‖f y‖ ≤ A ^ (r + 1))
    (m : 0 < t) (b : 2 * r ≤ t) (k : Powers Q t) :
    Protected r A (fun y => powerTerm k y * f y) := by
  refine ⟨((power_box k).mul g).mono ?_,fun y i a => by rw [v y i a,mul_zero],fun y => ?_⟩
  · intro i
    have e : 0 < Q.natDegree := Nat.zero_lt_of_lt (k i).isLt
    exact Nat.le_of_eq (Nat.sub_add_cancel e)
  · rw [norm_mul]
    have a := s.toScale.pos
    refine (mul_le_mul (s.terms _ _) (l y) (norm_nonneg _) (pow_nonneg a.le _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ s.toScale.one (by omega)

theorem isolate (h : Bias Q p) (m : 0 < t) (b : 2 * r ≤ t)
    {c : ℂ} (u : (∃ i, Near x i) → c = 0) :
    ∃ a : Powers Q t → ℂ, ∃ f : Powers Q t → Config Q t → ℂ, (∀ k, Protected r A (f k)) ∧
      ∀ y, ∑ k, a k * f k y = hit x y * c := by
  by_cases w : ∃ i, Near x i
  · exact ⟨fun _ => 0,fun _ _ => 0,fun _ => ⟨Box.zero,by simp,
      fun _ => by rw [norm_zero]; exact pow_nonneg s.toScale.pos.le _⟩,by simp [u w]⟩
  obtain ⟨T,g,e,l,v⟩ := vanisher m w (node_inj Q) s.differences s.toScale.pos.le b
  refine ⟨fun k => lagrange x k * (c / T x),fun k y => powerTerm k y * T y,
    s.basis g v l m b,fun y => ?_⟩
  simp only [mul_mul_mul_comm (lagrange x _) (c / T x),← sum_mul,h.point_indicator]
  by_cases z : x = y
  · subst y
    rw [div_mul_cancel₀ _ e]
  · rw [hit,ite_eq_right z,zero_mul,zero_mul]

theorem expansion (h : Bias Q p) (m : 0 < t) (b : 2 * r ≤ t)
    {F G : Config Q t → ℂ} (e : ∀ y i, Near y i → F y = G y) :
    ∃ a : Index Q t → ℂ, ∃ f : Index Q t → Config Q t → ℂ, (∀ k, Protected r A (f k)) ∧
      ∀ y, F y = G y + ∑ k, a k * f k y := by
  have u (x : Config Q t) (w : ∃ i, Near x i) : F x - G x = 0 :=
    sub_eq_zero.mpr (e _ _ w.choose_spec)
  choose a f l z using fun x => s.isolate h m b (u x)
  refine ⟨fun k => a k.1 k.2,fun k => f k.1 k.2,fun k => l _ _,fun y => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [z,hit,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,add_sub_cancel]

end Bounds

end Rati.Condensation.Law.Marginal.Consensus
