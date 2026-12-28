/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.VoteMixture

/-!
# Combining exact values near agreement with a convex approximation elsewhere

Replace the vote by the required value on every almost constant
assignment. After contraction with the local blocks the change is
exponentially small on every input.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {A : ℝ} {K N t : ℕ}

open scoped Classical in
def patch (G F : (Slot t → Node Q) → ℂ) (x : Slot t → Node Q) :=
  if ∃ i, Near x i then G x else F x

theorem patch_eq {x : Slot t → Node Q} {i} (b : Near x i) (G F : (Slot t → Node Q) → ℂ) :
    patch G F x = G x := by rw [patch,ite_eq_left (show ∃ j, Near x j from ⟨i,b⟩)]

namespace VoteScale

variable {U : Type} {V : U → Prop} [Fintype U] [Fintype (Subtype V)]
variable (s : VoteScale V A)
include s

theorem error_eq (t : ℕ) :
    A ^ (8*t) * (A ^ (8*t) * (A ^ (8*t) * noise A ^ t * A ^ (2*t))) = (1 / 4 : ℝ)^t := by
  calc
    _ = A^(26*t) * noise A ^ t := by
      rw [show 26*t = 8*t + (8*t + (8*t + 2*t)) by omega]
      simp only [pow_add]
      ring
    _ = _ := by
      rw [pow_mul,← mul_pow,noise]
      congr 1
      have := s.pos
      field_simp

/-- The table can override the smooth vote when all but 3t entries
agree. One further change in each of at least t slots is then needed
for the vote to go wrong. -/
theorem patched [DecidableEq U] {u : Slot t → U → ℂ}
    (c : ∀ v, VoteRow V (accuracy A) (u v)) (d : Subtype V) (p : 0 < t)
    {H : U → ℂ} (l : ∀ i, ‖H i‖ ≤ A ^ t) {F : (Slot t → U) → ℂ}
    (a : ∀ x, F x = smooth d (noise A) H x ∨
      ∃ i, Tolerates (3 * t) x i ∧ F x = H i) :
    ‖response u F - ∑ j, mixture d (noise A) u j * H j.val‖ ≤ (1 / 4 : ℝ)^t := by
  have z := s.pos
  have b := s.noise_pos
  rw [← mixture_eq,← response_sub,← s.error_eq,response]
  refine sum_bound (by positivity) (fun x => ?_) (count_slots s.nodes)
  rcases a x with h|⟨i,h,e⟩
  · rw [h,sub_self,mul_zero,norm_zero]
    positivity
  rw [e]
  exact s.vote_error c d h l p

end VoteScale

namespace Scale

variable (s : Scale Q A)
include s

theorem error_eq (t : ℕ) :
    A ^ (8*t) * (A ^ (8*t) * (A ^ (8*t) * noise A ^ t * A ^ (2*t))) = (1 / 4 : ℝ)^t :=
  s.sizes.error_eq t

theorem patched (B : Block Q K N (accuracy A)) (d : Interior Q) (p : 0 < t)
    {H : Node Q → ℂ} (l : ∀ i, ‖H i‖ ≤ A ^ t)
    {G : (Slot t → Node Q) → ℂ} (v : ∀ i x, Near x i → G x = H i)
    (w : Slot t → Input B.size) :
    ‖response (B.u ∘ w) (patch G (smooth d (noise A) H)) -
      ∑ j, mixture d (noise A) (B.u ∘ w) j * H j.val‖ ≤ (1 / 4 : ℝ)^t := by
  refine s.sizes.patched (u := B.u ∘ w) (fun j => B.voteRow (w j)) d p l (fun x => ?_)
  by_cases b : ∃ i, Near x i
  · obtain ⟨i,h⟩ := b
    refine Or.inr ⟨i,?_,(patch_eq h _ _).trans (v _ _ h)⟩
    obtain ⟨S,e,r⟩ := h
    exact ⟨S,by omega,r⟩
  exact Or.inl (ite_eq_right b)

end Scale

end Rati.Condensation.Law.Marginal.Consensus
