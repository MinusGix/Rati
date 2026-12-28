/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BlurChannel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A single accuracy for every order of inspection

A bounds the sizes of both alphabets and the size of a target
entry at every conjugate. The leakage and the uniform noise are
fixed once, independently of the number of slots.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {A : ℝ} {K N : ℕ}

variable {U : Type} {V : U → Prop}

structure VoteScale {U : Type} [Fintype U] (V : U → Prop) [Fintype (Subtype V)] (A : ℝ) : Prop where
  large : 2 ≤ A
  nodes : (Fintype.card (U) : ℝ) ≤ A
  interior : (Fintype.card (Subtype V) : ℝ) ≤ A

def noise (A : ℝ) : ℝ := 1 / (4 * A^26)
def accuracy (A : ℝ) : ℝ := noise A / A^2

structure VoteRow [Fintype U] [DecidableEq U] (V : U → Prop) (ε : ℝ) (u : U → ℂ) : Prop where
  total : ∑ i, u i = 1
  real : ∀ i, V i → ((u i).re : ℂ) = u i
  near : ∃ i : Subtype V, ∀ k, ‖u k - hit i.val k‖ ≤ ε

variable [Fintype U] [Fintype (Subtype V)]

namespace VoteScale

variable (s : VoteScale V A)
include s

theorem one : 1 ≤ A := one_le_two.trans s.large

theorem pos : 0 < A := zero_lt_one.trans_le s.one

theorem noise_pos : 0 < noise A := one_div_pos.mpr (mul_pos (by norm_num) (pow_pos s.pos _))

theorem noise_le : noise A ≤ 1 := by
  unfold noise
  exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ s.one))

theorem accuracy_pos : 0 < accuracy A := div_pos s.noise_pos (pow_pos s.pos _)

theorem accuracy_le : accuracy A ≤ noise A := div_le_self s.noise_pos.le (one_le_pow₀ s.one)

variable [DecidableEq U] {u : U → ℂ} (a : VoteRow V (accuracy A) u) (d : Subtype V)
include a

theorem simplex : Simplex (push (u) (channel d (noise A))) := by
  refine blurred a.total a.real a.near d s.noise_pos.le s.noise_le ?_
  have z : (0:ℝ) < Fintype.card (Subtype V) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨d⟩
  rw [le_div_iff₀ z,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul s.nodes s.interior (Nat.cast_nonneg _) s.pos.le).trans_eq (sq A).symm)
    s.accuracy_pos.le).trans_eq ?_
  exact mul_div_cancel₀ _ (pow_ne_zero _ s.pos.ne')

theorem local_bound (i : U) : ‖u i‖ ≤ A := by
  obtain ⟨j,c⟩ := a.near
  have t := (c i).trans (s.accuracy_le.trans s.noise_le)
  exact (norm_le_norm_sub_add _ (hit j.val i)).trans
    ((add_le_add t ((Simplex.row _).bound _)).trans (by rw [one_add_one_eq_two]; exact s.large))

theorem change_bound (i : U) (j : Subtype V) (b : i ≠ j.val) :
    ‖u i * channel d (noise A) i j‖ ≤ A * noise A := by
  rw [norm_mul]
  by_cases w : V i
  · exact mul_le_mul (s.local_bound a _) (channel_off d s.noise_pos.le w b)
      (norm_nonneg _) s.pos.le
  obtain ⟨k,c⟩ := a.near
  have u := c i
  rw [hit,ite_eq_right (show k.val ≠ i from fun e => w (e ▸ k.property)),sub_zero] at u
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((channel_row d s.noise_pos.le s.noise_le i).bound j)).trans
      ((u.trans s.accuracy_le).trans (le_mul_of_one_le_left s.noise_pos.le s.one))

end VoteScale

structure Scale (Q : ℤ[X]) (A : ℝ) : Prop where
  large : 2 ≤ A
  nodes : (Fintype.card (Node Q) : ℝ) ≤ A
  interior : (Fintype.card (Interior Q) : ℝ) ≤ A

theorem Block.voteRow {ε : ℝ} (B : Block Q K N ε) (x : Input B.size) :
    VoteRow (Visible (Q := Q)) ε (B.u x) := ⟨B.exact_rows.total x,B.real x,B.near x⟩

namespace Scale

variable (s : Scale Q A)
include s

theorem sizes : VoteScale (Visible (Q := Q)) A := ⟨s.large,s.nodes,s.interior⟩

theorem one : 1 ≤ A := s.sizes.one
theorem pos : 0 < A := s.sizes.pos
theorem noise_pos : 0 < noise A := s.sizes.noise_pos
theorem noise_le : noise A ≤ 1 := s.sizes.noise_le
theorem accuracy_pos : 0 < accuracy A := s.sizes.accuracy_pos
theorem accuracy_le : accuracy A ≤ noise A := s.sizes.accuracy_le

variable (B : Block Q K N (accuracy A)) (d : Interior Q)

theorem simplex (x : Input B.size) : Simplex (push (B.u x) (channel d (noise A))) :=
  s.sizes.simplex (B.voteRow x) d

theorem local_bound (x : Input B.size) (i : Node Q) : ‖B.u x i‖ ≤ A :=
  s.sizes.local_bound (B.voteRow x) i

theorem change_bound (x : Input B.size) (i : Node Q) (j : Interior Q) (b : i ≠ j.val) :
    ‖B.u x i * channel d (noise A) i j‖ ≤ A * noise A :=
  s.sizes.change_bound (B.voteRow x) d i j b

end Scale

end Rati.Condensation.Law.Marginal.Consensus
