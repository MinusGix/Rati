/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.LayerCover
import Rati.Condensation.GrossAccount
import Rati.Condensation.TaggedSignals

/-!
# Reassembling the private and common costs

The public file includes a key. Optimize the remaining labels
under the conditional laws. Averaging the conditional objectives
and paying for the key suffices, regardless of the mixture weights.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E X B I K : Type} [Fintype E] [Fintype K] {A : K → Type}
    [∀ k, Fintype (A k)] {μ : Law E} {w : Law K} {ρ : ∀ k, Law (A k)}
    {e : (Σ k, A k) → E} {q : E → I}

theorem price_iff (μ : Law E) (x : Bool → E → X) (s : E → B) {v : ℝ} :
    objective μ x s ≤ v ↔
      μ.given (x false) s + μ.H s - μ.H (x false) ≤ v ∧
      μ.given (x true) s + μ.H s - μ.H (x true) ≤ v ∧
      μ.given (x false) s + μ.given (x true) s + μ.H s - μ.H (reports x) ≤ v := by
  rw [objective,info,joint_reports,max_le_iff,max_le_iff,and_assoc]
  refine and_congr ?_ (and_congr ?_ ?_) <;> constructor <;> intro h <;>
    linarith only [h,μ.given_swap s (x false),μ.given_swap s (x true)]

open Experiment

theorem gross_mixture (push : (w.compound ρ).Push μ e)
    (key : ∀ a b, (q ∘ e) a = (q ∘ e) b ↔ a.1 = b.1)
    (x : Bool → E → X) (f : E → B) (i : Option Bool) :
    grossCost μ x (fun a => (f a,q a)) i = μ.H q +
      w.p.expect (fun k => grossCost (ρ k) (fun j a => x j (e ⟨k, a⟩))
        (fun a => f (e ⟨k, a⟩)) i) := by
  have priv (j : Bool) := w.split_given ρ push key (x j) f
  have avg : w.p.expect (fun k => (ρ k).H (fun a => f (e ⟨k, a⟩))) = μ.given f q := by
    rw [← push.given, (w.compound ρ).given_congr _ key,compound_given]
    rfl
  cases i <;> simp only [grossCost_eq,expect_add,priv,avg,given.eq_def μ f q] <;> ring

/-- A public key costs exactly its conditional entropy given a coalition's
own report, in addition to the expected conditional bill. -/
theorem mixture_account_eq (push : (w.compound ρ).Push μ e)
    (key : ∀ a b, (q ∘ e) a = (q ∘ e) b ↔ a.1 = b.1)
    (x : Bool → E → X) (f : E → B) (i : Option Bool) :
    account (sharedCosts μ x (fun a => (f a,q a))) i = keyCost μ x q i +
      w.p.expect (fun k => account (sharedCosts (ρ k) (fun j a => x j (e ⟨k, a⟩))
        (fun a => f (e ⟨k, a⟩))) i) := by
  have avg {Z : Type} (g : E → Z) :
      w.p.expect (fun k => (ρ k).H (fun a => g (e ⟨k, a⟩))) = μ.given g q := by
    rw [← push.given, (w.compound ρ).given_congr _ key,compound_given]
    rfl
  have base : μ.H q +
      w.p.expect (fun k => accountBase (ρ k) (fun j a => x j (e ⟨k, a⟩)) i) =
      keyCost μ x q i + accountBase μ x i := by
    cases i with
    | some j =>
      simp only [accountBase,keyCost,avg (x j)]
      linarith only [μ.given_swap q (x j)]
    | none =>
      change μ.H q + w.p.expect (fun k => (ρ k).H (fun a => reports x (e ⟨k,a⟩))) =
        μ.given q (reports x) + μ.H (reports x)
      rw [avg]
      linarith only [μ.given_swap q (reports x)]
  have h := gross_mixture push key x f i
  simp only [grossCost,expect_add] at h
  linarith only [h,base]

theorem mixture_account (push : (w.compound ρ).Push μ e)
    (key : ∀ a b, (q ∘ e) a = (q ∘ e) b ↔ a.1 = b.1)
    (x : Bool → E → X) (f : E → B) (i : Option Bool) (v : K → ℝ)
    (cost : ∀ k, account (sharedCosts (ρ k) (fun j a => x j (e ⟨k, a⟩))
        (fun a => f (e ⟨k, a⟩))) i ≤ v k) :
    account (sharedCosts μ x (fun a => (f a,q a))) i ≤ μ.H q + w.p.expect v := by
  rw [mixture_account_eq push key]
  exact add_le_add (keyCost_le μ x q i) (w.p.expect_mono cost)

theorem mixture_bound (push : (w.compound ρ).Push μ e)
    (key : ∀ a b, (q ∘ e) a = (q ∘ e) b ↔ a.1 = b.1)
    (x : Bool → E → X) (f : E → B) (v : K → ℝ)
    (cost : ∀ k, objective (ρ k) (fun i a => x i (e ⟨k, a⟩))
        (fun a => f (e ⟨k, a⟩)) ≤ v k) :
    objective μ x (fun a => (f a,q a)) ≤ μ.H q + w.p.expect v := by
  exact account_le.mp fun i => mixture_account push key x f i v
    (fun k => account_le.mpr (cost k) i)

end Rati.Condensation.TwoReader.Histogram
