/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExperimentPrice
import Rati.Condensation.BlockStability
import Rati.Condensation.ObservationProjection

/-!
# What one reader's past can reveal

Replace the past states in the sampled forecast by just one
reader's earlier reports. Its own report entropy still telescopes.
The price of less accurate prediction on the other side is covered
by the drop in information. Pinning the first coordinate bounds
that drop by the excess above the limiting price.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function
variable {E F X S : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    {n : ℕ} {z : F → Fin n → E} (x : Bool → E → X)
    (h : ν.Push (μ.iid n) z) (s : F → S)

variable [NeZero n]

/-- Both pasts can be replaced by either one in the price converse. -/
theorem sampled_own (i : Bool) :
    let a := sampledHistory (fun j w => x i (z w j)) s
    let b := sampledHistory (fun j w => z w j) s
    let y := fun w : F × Fin n => z w.1 w.2
    let ρ := ν.prod (position n)
    let d := n * (ρ.given y a - ρ.given y b)
    n * price x h.atPosition a ≤ price (words n x) h s ∧
      n * help ρ (fun j => x j ∘ y) a i + d ≤ price (words n x) h s := by
  intro a b y ρ d
  let f := fun j => words n x j ∘ z
  have read : FactorsThrough a b := by
    rintro ⟨v,j⟩ ⟨w,k⟩ e
    obtain ⟨u,rfl⟩ := Prod.mk.inj e
    exact Prod.ext (history_mono (fun j w => x i (z w j)) s
      (y := fun j w => z w j) (fun _ _ _ p => congrArg (x i) p) j.val u) rfl
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have own : n * ρ.given (x i ∘ y) a = ν.given (f i) s :=
    ν.sampled_chain (fun j w => x i (z w j)) s
  have base : n * (μ.H id - ρ.given y a) + d = (μ.iid n).H id - ν.given z s := by
    have c : n * ρ.given y b = ν.given z s := ν.sampled_chain (fun j w => z w j) s
    have e : (μ.iid n).H id = n * μ.H id := μ.iid_H n id
    unfold d
    linarith only [c,e]
  have priv (j : Bool) : n * ρ.given (x j ∘ y) a ≤ ν.given (f j) s + d := by
    have k : n * ρ.given (x j ∘ y) b ≤ ν.given (f j) s :=
      ν.sampled_le (fun l w => z w l) s (y := fun l w => x j (z w l))
        (fun _ _ _ e => congrArg (x j) e)
    unfold d
    linarith only [k,mul_le_mul_of_nonneg_left (ρ.given_gap (x := x j ∘ y)
      (z := y) (fun _ _ w => congrArg (x j) w) read) pos.le]
  have g (j) : (μ.iid n).H (words n x j) = n * μ.H (x j) := μ.iid_H n (x j)
  obtain ⟨l,r,u⟩ := (price_iff (words n x) h s).mp le_rfl
  constructor
  · rw [mul_comm,← le_div_iff₀ pos,price_iff]
    refine ⟨(le_div_iff₀ pos).mpr ?_,(le_div_iff₀ pos).mpr ?_,(le_div_iff₀ pos).mpr ?_⟩
    · linarith only [l,g false,priv false,base]
    · linarith only [r,g true,priv true,base]
    · cases i
      · linarith only [u,reports_words μ x n,own,priv true,base]
      · linarith only [u,reports_words μ x n,own,priv false,base]
  have f1 : ρ.H (x i ∘ y) = μ.H (x i) := h.atPosition.H (x i)
  have f2 : ρ.H y = μ.H id := h.atPosition.H id
  have k : ρ.given a y ≤ hiddenEntropy ρ (fun j => x j ∘ y) a :=
    ρ.given_le _ fun _ _ e => congrArg (reports x) e
  have j : help ρ (fun j => x j ∘ y) a i ≤ ρ.given (x i ∘ y) a +
      (μ.H id - ρ.given y a) - μ.H (x i) := by
    unfold help
    linarith only [k,f1,f2,ρ.given_swap a (x i ∘ y),ρ.given_swap a y]
  have m := mul_le_mul_of_nonneg_left j pos.le
  cases i
  · linarith only [m,own,base,l,g false]
  · linarith only [m,own,base,r,g true]

/-- The total information about the current state gained by
adding the missing past to one reader's past. -/
def historyLoss (ν : Law F) (z : F → Fin n → E) (f : E → X) (s : F → S) :=
  ∑ j, (ν.given (fun w => z w j) (history (fun l w => f (z w l)) s j.val) -
    ν.given (fun w => z w j) (history (fun l w => z w l) s j.val))

theorem history_loss (i : Bool) {v : ℝ} (c : price (words n x) h s ≤ n * v) :
    singleRate μ x * historyLoss ν z (x i) s ≤
      (n * v - n * singleRate μ x) * μ.given (x (!i)) (x i) := by
  let a := sampledHistory (fun j w => x i (z w j)) s
  let b := sampledHistory (fun j w => z w j) s
  let y := fun w : F × Fin n => z w.1 w.2
  let ρ := ν.prod (position n)
  have e : historyLoss ν z (x i) s = n * (ρ.given y a - ρ.given y b) := by
    unfold a b ρ sampledHistory historyLoss
    rw [mul_sub,sampled_given,sampled_given,Finset.sum_sub_distrib]
  obtain ⟨g,l⟩ := sampled_own x h s i
  have pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have t : price x h.atPosition a ≤ v := le_of_mul_le_mul_left (g.trans c) pos
  have r := (tension_slack x h.atPosition ((tension_le_price x h.atPosition a).trans t)).1 i
  rw [h.atPosition.given (x (!i)) (x i)] at r
  have k : historyLoss ν z (x i) s ≤ n * (v - help ρ (fun j => x j ∘ y) a i) := by
    rw [e]
    linarith only [l,c]
  exact (mul_le_mul_of_nonneg_left k (singleRate_nonneg μ x)).trans
    (by linarith only [mul_le_mul_of_nonneg_left r pos.le])

end Rati.Condensation.TwoReader.Experiment
