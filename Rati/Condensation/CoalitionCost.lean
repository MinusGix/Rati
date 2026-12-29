/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.SharedWeights

/-!
# From a block code to its three separate resource costs

A random position, both prefixes and the whole public file
give a single-letter experiment. The three charges are bounded
simultaneously by the corresponding bills in the original code.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F X S : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    {p : F → E} {n : ℕ} {z : F → Fin n → E}

/-- Read the existing triple in the order used by costs. -/
def account (t : ℝ × ℝ × ℝ) : Option Bool → ℝ
  | some false => t.1
  | some true => t.2.1
  | none => t.2.2

theorem account_mono : Monotone account := by
  rintro u v h (_|(_|_))
  · exact h.2.2
  · exact h.1
  exact h.2.1

theorem account_le {t : ℝ × ℝ × ℝ} {c : ℝ} :
    account t ≤ (fun _ => c) ↔ maxExcess t ≤ c := by
  rw [maxExcess_le]
  refine ⟨fun h => ⟨h (some false),h (some true),h none⟩,fun h i => ?_⟩
  have k := account_mono h i
  rcases i with _|(_|_) <;> exact k

theorem account_shared (μ : Law E) (x : Bool → E → X) (s : E → S) (i : Option Bool) :
    account (sharedCosts μ x s) i =
      (match i with
      | some j => μ.given (x j) s + μ.H s - μ.H (x j)
      | none => μ.given (x false) s + μ.given (x true) s + μ.H s - μ.H (reports x)) := by
  rcases i with _|(_|_) <;> simp only [account,sharedCosts,info,joint_reports] <;>
    linarith only [μ.given_swap s (x false),μ.given_swap s (x true)]

theorem account_costs (h : ν.Push μ p) (x : Bool → E → X) (s : F → S) (i : Option Bool) :
    account (sharedCosts ν (fun j => x j ∘ p) s) i = costs x h s i + ν.given s p := by
  have k : ν.H (reports (fun j => x j ∘ p)) = μ.H (reports x) := h.H (reports x)
  have f : ν.H p = μ.H id := h.H id
  rw [account_shared]
  cases i <;> simp only [costs,k,h.H] <;> linarith only [ν.given_swap s p,f]

theorem sampled_costs [NeZero n] (x : Bool → E → X) (h : ν.Push (μ.iid n) z)
    (s : F → S) (i : Option Bool) :
    n * costs x h.atPosition (sampledHistory (fun j w => z w j) s) i ≤
      costs (words n x) h s i := by
  let q := sampledHistory (fun j w => z w j) s
  let y := fun w : F × Fin n => z w.1 w.2
  let ρ := ν.prod (position n)
  have c : n * ρ.given y q = ν.given z s := ν.sampled_chain (fun j w => z w j) s
  have l (j) : n * ρ.given (x j ∘ y) q ≤ ν.given (words n x j ∘ z) s :=
    ν.sampled_le (fun i w => z w i) s (y:=fun i w => x j (z w i))
      (fun _ _ _ e => congrArg (x j) e)
  have a (j) : (μ.iid n).H (words n x j) = n * μ.H (x j) := μ.iid_H n (x j)
  have d : (μ.iid n).H id = n * μ.H id := μ.iid_H n id
  cases i with
  | none =>
    rw [costs,costs,d,reports_words]
    linarith! only [l false,l true,c]
  | some j =>
    rw [costs,costs,a,d]
    linarith! only [l j,c]

end Rati.Condensation.TwoReader.Experiment
