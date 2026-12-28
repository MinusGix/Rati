/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.VoteNoise
public import Rati.Condensation.SlotMajority
public import Rati.Condensation.TensorBounds
public import Rati.Condensation.VanishingPairs

/-!
# One common convex mixture for every requested moment

Each slot votes after the same channel. Once the transfers to
interior nodes are nonnegative, the final vote has an ordinary
probability law, independent of the chosen test.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {A : ℝ} {K N t : ℕ}

variable {U : Type} {V : U → Prop} [Fintype (Subtype V)] [DecidableEq U]

def smooth (d : Subtype V) (δ : ℝ) (H : U → ℂ) (x : Slot t → U) :=
  response (channel d δ ∘ x) fun y => H (vote d y).val

variable [Fintype U]

def mixture (d : Subtype V) (δ : ℝ) (u : Slot t → U → ℂ) :=
  push (tensor (fun v => push (u v) (channel d δ))) (fun y => hit (vote d y))

theorem mixture_eq (d : Subtype V) (δ : ℝ) (u : Slot t → U → ℂ) (H : U → ℂ) :
    response u (smooth d δ H) = ∑ j, mixture d δ u j * H j.val := by
  rw [show smooth (t := t) d δ H = fun x => response (channel d δ ∘ x)
    (fun y => H (vote d y).val) from rfl,transfer]
  unfold mixture push response
  simp only [sum_mul,mul_assoc]
  rw [sum_comm (s := univ (α := Subtype V)) (t := univ (α := Slot t → Subtype V))]
  simp only [← mul_sum,hit,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]

namespace VoteScale

variable (s : VoteScale V A) {u : Slot t → U → ℂ}
    (c : ∀ v, VoteRow V (accuracy A) (u v)) (d : Subtype V)
include s c

theorem mixture_law :
    Simplex (mixture d (noise A) u) :=
  (Simplex.product fun v => s.simplex (c v) d).apply fun y => Simplex.row (vote d y)

theorem wrong_vote {x : Slot t → U} {i : U}
    (a : Tolerates (3 * t) x i) (y : Slot t → Subtype V) (m : i ≠ (vote d y).val) :
    ‖tensor u x * tensor (channel d (noise A) ∘ x) y‖ ≤
      A ^ (8*t) * noise A ^ t := by
  obtain ⟨R,q,e⟩ := a
  obtain ⟨S,r,b⟩ := change_set_of e d Subtype.val Subtype.val_injective y m
  unfold tensor
  rw [← prod_mul_distrib]
  conv_rhs => rw [← Fintype.card_fin (8*t)]
  refine prod_small s.pos.le s.noise_pos.le s.noise_le (fun v => ?_)
    (show t ≤ S.card by omega) (fun v h => s.change_bound (c v) d _ _ (b v h).2)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((channel_row d s.noise_pos.le s.noise_le (x v)).bound (y v))).trans (s.local_bound (c v) _)

theorem vote_error {x : Slot t → U} {i : U}
    (a : Tolerates (3 * t) x i) {H : U → ℂ} (l : ∀ i, ‖H i‖ ≤ A ^ t) (p : 0 < t) :
    ‖tensor u x * (H i - smooth d (noise A) H x)‖ ≤
      A ^ (8*t) * (A ^ (8*t) * noise A ^ t * A ^ (2*t)) := by
  have h : ∀ v, ∑ j, (channel d (noise A) ∘ x) v j = 1 :=
    fun _ => (channel_row d s.noise_pos.le s.noise_le _).total
  have e : H i - smooth d (noise A) H x = response (channel d (noise A) ∘ x)
      (fun y => H i - H (vote d y).val) := by rw [response_sub,response_const h]; rfl
  have z := s.pos
  have f := s.noise_pos
  rw [e,response,mul_sum]
  refine sum_bound (by positivity) (fun y => ?_) (count_slots s.interior)
  rw [← mul_assoc,norm_mul]
  by_cases m : i = (vote d y).val
  · rw [← m,sub_self,norm_zero,mul_zero]
    positivity
  refine mul_le_mul (s.wrong_vote c d a y m) ?_ (norm_nonneg _) (by positivity)
  refine ((norm_sub_le _ _).trans (add_le_add (l _) (l _))).trans ?_
  rw [← two_mul,two_mul t,pow_add]
  exact mul_le_mul_of_nonneg_right (s.large.trans (le_self_pow₀ s.one p.ne')) (pow_nonneg z.le _)

end VoteScale

namespace Scale

variable (s : Scale Q A) (B : Block Q K N (accuracy A)) (d : Interior Q)
include s

theorem mixture_law (w : Slot t → Input B.size) :
    Simplex (mixture d (noise A) (B.u ∘ w)) :=
  s.sizes.mixture_law (fun v => B.voteRow (w v)) d

theorem wrong_vote (w : Slot t → Input B.size) {x : Slot t → Node Q} {i : Node Q}
    (a : Near x i) (y : Slot t → Interior Q) (m : i ≠ (vote d y).val) :
    ‖tensor (B.u ∘ w) x * tensor (channel d (noise A) ∘ x) y‖ ≤
      A ^ (8*t) * noise A ^ t := by
  obtain ⟨S,l,b⟩ := a
  exact s.sizes.wrong_vote (u := B.u ∘ w) (fun v => B.voteRow (w v)) d ⟨S,by omega,b⟩ y m

theorem vote_error (w : Slot t → Input B.size) {x : Slot t → Node Q} {i : Node Q}
    (a : Near x i) {H : Node Q → ℂ} (l : ∀ i, ‖H i‖ ≤ A ^ t) (p : 0 < t) :
    ‖tensor (B.u ∘ w) x * (H i - smooth d (noise A) H x)‖ ≤
      A ^ (8*t) * (A ^ (8*t) * noise A ^ t * A ^ (2*t)) := by
  obtain ⟨S,r,b⟩ := a
  exact s.sizes.vote_error (u := B.u ∘ w) (fun v => B.voteRow (w v)) d ⟨S,by omega,b⟩ l p

end Scale

end Rati.Condensation.Law.Marginal.Consensus
