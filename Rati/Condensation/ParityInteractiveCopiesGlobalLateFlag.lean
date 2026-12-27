/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateCover

/-!
# Using the observed rare disagreement to improve the simulation
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

/-- The unique disagreement exposed by the source's rare reply,
expressed in target coordinates. Its swap is the target label
that can be simulated more accurately. -/
def exposed (o j : Bool) : Quad := if o = j then (true,false) else (false,true)

theorem other_order : ∀ u j (i : Quad),
    state u j i = state (!u) (!j) (!i.2,!i.1) := by decide

/-- The last column of the source's two-bit report occurs only
on the exposed row. -/
theorem column {μ : Law Bool} {r : Bool} {q : ℝ} (e : μ.p r = q)
    (u o j : Bool) (i : Quad) :
    let K := Dialogue.signal μ μ (short r (!u,o,.rare))
    K (state u j i) base = quiet q i ∧
    K (state u j i) (true,true) = if i = exposed o j then q^2 else 0 := by
  dsimp only
  by_cases v : o = j
  · subst o
    rw [complement u j i,rows μ _ _ r (by decide),rows μ _ _ r (by decide),e]
    obtain ⟨x,y⟩ := i
    cases x <;> cases y <;> simp [base,quiet,table,four,agree,differ,exposed,sq]
  obtain rfl : o = !j := by cases o <;> cases j <;> simp_all
  rw [other_order u j i,rows μ _ _ r (by decide),rows μ _ _ r (by decide),e]
  obtain ⟨x,y⟩ := i
  cases x <;> cases y <;> simp [base,quiet,table,four,agree,differ,exposed,v,sq]

namespace LawData
variable (l : LawData)

def residual := l.q-l.t*l.low
def useRate := 1/(1+l.t*l.t)

theorem residual_eq : l.q^2*l.useRate = l.residual := by
  rw [residual,l.left_slack,useRate]
  ring

theorem residual_nonneg : 0 ≤ l.residual := by
  rw [residual,l.left_slack]
  have := l.tpos
  positivity

theorem use_mem : l.useRate ∈ Icc (0 : ℝ) 1 := by
  have := l.tpos
  rw [useRate,mem_Icc]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith only [mul_self_nonneg l.t])⟩

/-- On the extra source flag, simulate the corresponding target
mark with probability 1/(1+t²). Other nonempty answers map to
the empty answer. -/
def improved (P : ProbDist Quad ℝ) (i : Quad) : Channel Quad Quad ℝ :=
  ⟨fun j => if j = base then P else if j = (true,true) then
    ProbDist.mix l.useRate l.use_mem.1 l.use_mem.2 (ProbDist.dirac base)
      (ProbDist.dirac i.swap) else ProbDist.dirac base⟩

theorem redistribute {K : Channel Quad Quad ℝ} {x i : Quad}
    (z : K x base = l.t) (w : K x (true, true) = l.q ^ 2)
    (P : ProbDist Quad ℝ) (j : Quad) :
    (l.improved P i).comp K x j = l.t*P j +
      (if j = base then l.q-l.residual else 0) +
      (if j = i.swap then l.residual else 0) := by
  have h := (K x).sum_eq_one
  rw [sum_four,w] at h
  unfold base at z
  rw [z] at h
  rw [Channel.comp_apply,sum_four]
  simp only [improved,base,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
    and_self,false_and,true_and,↓reduceIte,z,w,ProbDist.mix_apply,ProbDist.dirac_apply]
  split_ifs <;> linarith only [l.sum,l.residual_eq,h]

theorem unchanged {K : Channel Quad Quad ℝ} {x : Quad} {p : ℝ}
    (z : K x base = p) (w : K x (true, true) = 0)
    (P : ProbDist Quad ℝ) (i j : Quad) :
    (l.improved P i).comp K x j = p*P j + (if j = base then 1-p else 0) := by
  have h := (K x).sum_eq_one
  rw [sum_four,w] at h
  unfold base at z
  rw [z] at h
  rw [Channel.comp_apply,sum_four]
  simp only [improved,base,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,
    and_self,false_and,true_and,↓reduceIte,z,w,zero_mul,ProbDist.dirac_apply]
  split_ifs <;> linarith only [h]

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
