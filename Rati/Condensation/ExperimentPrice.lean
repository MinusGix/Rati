/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GroupChoice

/-!
# Pricing an experiment about the full source state
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X F B D : Type} [Fintype E] [Fintype F]
  {μ : Law E} {ν : Law F} {p : F → E} (x : Bool → E → X)
  (h : ν.Push μ p) (q : F → B)

/-- Charge for information about the source, even when the two
reports together forget some part of that state. -/
def price (_ : ν.Push μ p) (q : F → B) :=
  objective ν (fun i => x i ∘ p) q - ν.given q p

theorem price_le : price x h q ≤ objective ν (fun i => x i ∘ p) q :=
  sub_le_self _ (ν.given_nonneg _ _)

theorem tension_le_price : tension ν (fun i => x i ∘ p) q ≤ price x h q := by
  rw [price,le_sub_iff_add_le,objective_eq_tension]
  exact add_le_add le_rfl (ν.given_le q (fun _ _ e => congrArg (reports x) e))

theorem price_nonneg : 0 ≤ price x h q :=
  (tension_nonneg _ _ _).trans (tension_le_price x h q)

/-- When the state is identified by the pair of reports this is
precisely the original tension. -/
theorem price_eq (i : Function.Injective (reports x)) :
    price x h q = tension ν (fun k => x k ∘ p) q := by
  have a : ν.given q p = hiddenEntropy ν (fun k => x k ∘ p) q :=
    ν.given_congr q (fun _ _ => i.eq_iff.symm)
  rw [price,objective_eq_tension,a,add_sub_cancel_right]

theorem price_rates :
    price x h q =
      let c := μ.H id - ν.given p q
      let a := fun i => ν.given (x i ∘ p) q
      max (max (a false + c - μ.H (x false)) (a true + c - μ.H (x true)))
        (a false + a true + c - μ.H (reports x)) := by
  let y := fun i => x i ∘ p
  have r : ν.H (reports y) = μ.H (reports x) := h.H (reports x)
  have f : ν.H p = μ.H id := h.H id
  have g (i : Bool) : ν.H (y i) = μ.H (x i) := h.H (x i)
  have a := ν.given_swap q (y false)
  have b := ν.given_swap q (y true)
  have d := ν.given_swap q p
  change objective ν y q - ν.given q p = _
  rw [objective,info,joint_reports,r,← max_sub_sub_right,← max_sub_sub_right]
  dsimp only
  change _ = max (max (ν.given (y false) q + _ - _) (ν.given (y true) q + _ - _))
    (ν.given (y false) q + ν.given (y true) q + _ - _)
  congr 1
  · congr 1 <;> linarith only [a,b,d,f,g false,g true]
  linarith only [a,b,d,f,g false,g true]

theorem price_iff {v : ℝ} :
    price x h q ≤ v ↔
      let c := μ.H id - ν.given p q
      let a := fun i => ν.given (x i ∘ p) q
      a false + c - μ.H (x false) ≤ v ∧ a true + c - μ.H (x true) ≤ v ∧
      a false + a true + c - μ.H (reports x) ≤ v := by
  rw [price_rates]
  simp only [max_le_iff,and_assoc]

variable {G A : Type} [Fintype G] {ρ : Law G} {k : ℕ} {z : G → Fin k → E}

/-- Convert allowances for common and private entropy to one bound
on the old two-reader objective. -/
theorem word_bound (a : ρ.Push (μ.iid k) z) (s : G → A) {u d : ℝ} (hd : 0 ≤ d)
    (common : ρ.H s ≤ k * (μ.H id - ν.given p q) + u)
    (priv : ∀ i, ρ.given (words k x i ∘ z) s ≤ k * ν.given (x i ∘ p) q + d) :
    objective ρ (fun i => words k x i ∘ z) s ≤ k * price x h q + (u + 2 * d) := by
  have m (i) : ρ.H (words k x i ∘ z) = k * μ.H (x i) :=
    (a.H _).trans (μ.iid_H k (x i))
  have j : ρ.H (reports (fun i => words k x i ∘ z)) = k * μ.H (reports x) :=
    (a.H (reports (words k x))).trans (reports_words μ x k)
  refine (objective_le_of_rates ρ (fun i => words k x i ∘ z) s
    (priv false) (priv true) common).trans ?_
  rw [m,m,j,max_le_iff,max_le_iff]
  obtain ⟨l,r,b⟩ := (price_iff x h q).mp le_rfl
  have nn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  exact ⟨⟨by linarith only [hd,mul_le_mul_of_nonneg_left l nn],
    by linarith only [hd,mul_le_mul_of_nonneg_left r nn]⟩,
    by linarith only [mul_le_mul_of_nonneg_left b nn]⟩

/-- The converse uses the past of the underlying states. In
particular it still applies when the reports lose information. -/
theorem sampled [NeZero k] (a : ρ.Push (μ.iid k) z) (s : G → A) :
    k * price x a.atPosition (sampledHistory (fun i w => z w i) s) ≤
      price (words k x) a s := by
  let t := sampledHistory (fun i w => z w i) s
  let b := ρ.prod (position k)
  let y := fun w : G × Fin k => z w.1 w.2
  let f := fun i => words k x i ∘ z
  have a₀ : k * (μ.H id - b.given y t) = ρ.H z - ρ.given z s := by
    have e : ρ.H z = k * μ.H id := (a.H id).trans (μ.iid_H k id)
    rw [mul_sub,e]
    exact congrArg (_ - ·) (ρ.sampled_chain (fun i w => z w i) s)
  have p' (i : Bool) : k * b.given (x i ∘ y) t ≤ ρ.given (f i) s :=
    ρ.sampled_le (fun j w => z w j) s (y := fun j w => x i (z w j))
      (fun _ _ _ e => congrArg (x i) e)
  have pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos _)
  rw [mul_comm,← le_div_iff₀ pos,price_iff]
  obtain ⟨l,r,u⟩ := (price_iff (words k x) a s).mp le_rfl
  have hz : ρ.H z = (μ.iid k).H id := a.H id
  have g' (i) : (μ.iid k).H (words k x i) = k * μ.H (x i) := μ.iid_H k (x i)
  exact ⟨(le_div_iff₀ pos).mpr
    (by linarith only [l,g' false,p' false,hz,a₀]),
    (le_div_iff₀ pos).mpr (by linarith only [r,g' true,p' true,hz,a₀]),
    (le_div_iff₀ pos).mpr (by linarith only [u,reports_words μ x k,p' false,p' true,hz,a₀])⟩

end Rati.Condensation.TwoReader.Experiment
