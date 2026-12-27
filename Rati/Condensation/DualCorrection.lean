/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.DualRows
import Mathlib.Tactic.Positivity

/-!
# Correcting the pilot on two fresh blocks

The first block isolates a row. The second block damps its
residual without changing its own average.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {n m k : ℕ} {Q : ℤ[X]} {p ε : ℝ}

def kick (u : Input m → Node Q → ℂ) (f : Input n → Interior Q) (k : ℕ)
    (w : Input (m + k)) (j : Node Q) :=
  ∑ i, u (left m k w) i * damp (point Q i) (right m k w) * residual f i j

theorem kick_total (u : Input m → Node Q → ℂ) (f : Input n → Interior Q) (k : ℕ)
    (w : Input (m + k)) : ∑ j, kick u f k w j = 0 := by
  unfold kick
  rw [sum_comm]
  simp only [← mul_sum,residual_total,mul_zero,sum_const_zero]

theorem Exact.kick_avg {u : Input m → Node Q → ℂ} (e : Exact u)
    (f : Input n → Interior Q) (k : ℕ) (i j : Node Q) :
    avg (point Q i) (fun w => kick u f k w j) = residual f i j := by
  have t (a : Node Q) := avg_block (point Q i) (fun w => u w a) (damp (point Q a) (n := k))
  simp only [kick,avg_sum,avg_mul,t,e.row,hit,ite_mul,one_mul,zero_mul,sum_ite_eq,
    mem_univ,↓reduceIte,damp_avg]

theorem kick_bound (u : Input m → Node Q → ℂ) (f : Input n → Interior Q)
    (a : ∀ i j (x : Input k), ‖damp (point Q i) x * residual f i j‖ < ε)
    (w : Input (m + k)) (j : Node Q) :
    ‖kick u f k w j‖ ≤ (∑ i, ‖u (left m k w) i‖) * ε := by
  rw [kick,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_left (a _ _ _).le (norm_nonneg _)

def signal (u : Input m → Node Q → ℂ) (f : Input n → Interior Q) (k : ℕ)
    (w : Input (n + (m + k))) (j : Node Q) :=
  hit (f (left n (m+k) w)).val j + kick u f k (right n (m+k) w) j

theorem Exact.signal_exact {u : Input m → Node Q → ℂ} (e : Exact u)
    (f : Input n → Interior Q) (k : ℕ) : Exact (signal u f k) := by
  constructor
  · intro w
    simp only [signal,sum_add_distrib,hit_total,kick_total,add_zero]
  · intro i j
    unfold signal
    rw [avg_add,avg_left _ (fun x => hit (f x).val j) (m+k),
      avg_right _ n (fun w => kick u f k w j),e.kick_avg,residual,add_sub_cancel]

theorem Bias.signal (h : Bias Q p) (l : 0 < ε) (M : ℕ) :
    ∃ s ≥ M, ∃ u : Input s → Node Q → ℂ, Exact u ∧
      ∀ w, ∃ i : Interior Q, ∀ j, ‖u w j - hit i.val j‖ ≤ ε := by
  obtain ⟨g,_,_,⟨a⟩⟩ := h.anchor 0
  let u := a.retract
  have e : Exact u := ⟨a.retract_total,a.retract_avg h⟩
  obtain ⟨C,t⟩ := Finite.bddAbove_range fun x => ∑ j, ‖u x j‖
  let D := max 1 C
  have d : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨n,m,f,k,c⟩ := h.pilot (div_pos l d) M
  refine ⟨_,Nat.le_add_right_of_le m,_,e.signal_exact f k,
    fun w => ⟨f (Consensus.left n (0 + Q.natDegree + k) w),fun j => ?_⟩⟩
  rw [Consensus.signal,add_sub_cancel_left]
  refine (kick_bound _ _ c _ _).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ d,mul_comm ε]
  exact mul_le_mul_of_nonneg_right ((t (Set.mem_range_self _)).trans (le_max_right _ _)) l.le

theorem blend_le {u : Node Q → ℂ} {i : Interior Q}
    (h : ∀ j, ‖u j - hit i.val j‖ ≤ ε) (j : Node Q) :
    ‖blend u j - hit i.val j‖ ≤ ε := by
  have b : i.val = bar j ↔ i.val = j := by
    rw [← i.property.fixed]
    exact (bars Q).injective.eq_iff.trans (by rw [i.property.fixed])
  have c : reflect u j - hit i.val j = (starRingEnd ℂ) (u (bar j) - hit i.val (bar j)) := by
    simp only [reflect,map_sub,hit,b,apply_ite (starRingEnd ℂ),map_one,map_zero]
  have d : ‖reflect u j - hit i.val j‖ ≤ ε := by rw [c,Complex.norm_conj]; exact h _
  rw [show blend u j - hit i.val j =
    ((u j - hit i.val j) + (reflect u j - hit i.val j)) / 2 by unfold blend; ring,
    norm_div,Complex.norm_two,div_le_iff₀ zero_lt_two,mul_two]
  exact (norm_add_le _ _).trans (add_le_add (h _) d)

structure Approximation (v : Input n → Node Q → ℂ) (ε : ℝ) : Prop extends Exact v where
  real : ∀ x k, ((moment (point Q) (v x) k).re : ℂ) = moment (point Q) (v x) k
  near : ∀ x, ∃ i : Interior Q, ∀ j, ‖v x j - hit i.val j‖ ≤ ε

theorem Bias.approximate (h : Bias Q p) (l : 0 < ε) (M : ℕ) :
    ∃ s ≥ M, ∃ u : Input s → Node Q → ℂ, Approximation u ε := by
  obtain ⟨s,m,u,c,t⟩ := h.signal l M
  refine ⟨s,m,_,⟨c.blended,fun x => blend_real _,fun x => ?_⟩⟩
  obtain ⟨i,w⟩ := t x
  exact ⟨i,blend_le w⟩

end Rati.Condensation.Law.Marginal.Consensus
