/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryReserve

/-!
# Passing from an arbitrary finite extension to a stochastic table
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S E : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype E]
    {x : Axis I} {y : Axis J} {ρ : Law E} {proj : E → I × J} {s : E → S}
    {T : Channel n I J S}

/-- The table reproduces the law of the reports and record together. -/
structure Represents (T : Channel n I J S) (ρ : Law E) (proj : E → I × J) (s : E → S) : Prop where
  push : ρ.Push (Axis.table n T.x T.y) proj
  atom : ∀ k w, T.piece k w = ρ.mass (fun e => (s e,proj e)) (k,w)

theorem represent (push : ρ.Push (Axis.table n x y) proj) (s : E → S) (z : S) :
    ∃ T : Channel n I J S, T.x = x ∧ T.y = y ∧ T.z = z ∧ T.Represents ρ proj s := by
  classical
  let ν := Axis.table n x y
  have sum (w : I × J) : ∑ k, ρ.mass (fun e => (s e,proj e)) (k,w) = ν.p w := by
    rw [← show ρ.mass proj w = ν.p w from push w]
    unfold Law.mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : proj e = w <;> simp [h]
  let cell (w : I × J) : ProbDist S ℝ := {
    prob := fun k => ρ.mass (fun e => (s e,proj e)) (k,w) / ν.p w
    nonneg := fun _ => div_nonneg (ρ.mass_nonneg _ _) (ν.p.nonneg _)
    sum_eq_one := by rw [← Finset.sum_div,sum,div_self (ν.pos w).ne'] }
  exact ⟨⟨x,y,z,cell⟩,rfl,rfl,rfl,push,fun k w => mul_div_cancel₀ _ (ν.pos w).ne'⟩

namespace Represents

variable (h : T.Represents ρ proj s)
include h

theorem flip : T.swap.Represents ρ (Prod.swap ∘ proj) s := by
  classical
  refine ⟨h.push.comp (Axis.swap n T.x T.y),?_⟩
  intro k w
  have eq : T.swap.P w = T.P w.swap := by
    change T.grid.swap.P w.swap.swap = T.grid.P w.swap
    rw [RareEvent.P_eq,RareEvent.P_eq,RareEvent.ratio_swap,Prod.fst_swap,Prod.snd_swap]
    rw [mul_comm (T.grid.swap.x.marginal.p _)]
    rfl
  rw [piece,eq]
  change T.piece k w.swap = _
  rw [h.atom]
  apply Finset.sum_congr rfl
  intro e _
  simp [Prod.ext_iff,and_comm]

theorem total (k : S) : T.total k = ρ.mass s k := by
  classical
  rw [← T.pieces]
  simp only [h.atom,Law.mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : s e = k <;> simp [a]

theorem row (k : S) (i : I) : T.x.marginal.p i * T.line i k =
    ρ.mass (fun e => (s e,(proj e).1)) (k,i) := by
  classical
  rw [T.line_eq]
  change ∑ j, T.piece k (i,j) = _
  simp only [h.atom,Law.mass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : s e = k <;> by_cases b : (proj e).1 = i <;> simp [a,b,Prod.ext_iff]

theorem cost : T.cost = ρ.given s (Prod.fst ∘ proj) := by
  have m := h.push.comp (Axis.fst n T.x T.y)
  rw [Law.given,ρ.H_sum,ρ.H_sum,Fintype.sum_prod_type,Finset.sum_comm,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,← h.row,negMulLog_mul,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,ProbDist.sum_eq_one,one_mul,m i,entropy]
  ring

theorem record : entropy T.total = ρ.H s := by
  simp only [entropy,h.total,Law.H_sum]

end Represents

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
