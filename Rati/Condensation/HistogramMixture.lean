/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.LayerCover
import Rati.Condensation.BlockUpper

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

theorem mixture_bound (push : (w.compound ρ).Push μ e)
    (key : ∀ a b, (q ∘ e) a = (q ∘ e) b ↔ a.1 = b.1)
    (x : Bool → E → X) (f : E → B) (v : K → ℝ)
    (cost : ∀ k, objective (ρ k) (fun i a => x i (e ⟨k, a⟩)) (fun a => f (e ⟨k, a⟩)) ≤ v k) :
    objective μ x (fun a => (f a,q a)) ≤ μ.H q + w.p.expect v := by
  have avg {Z : Type} (g : E → Z) :
      w.p.expect (fun k => (ρ k).H (fun a => g (e ⟨k, a⟩))) = μ.given g q := by
    rw [← push.given, (w.compound ρ).given_congr _ key,compound_given]
    rfl
  have priv (i : Bool) :
      w.p.expect (fun k => (ρ k).given (fun a => x i (e ⟨k, a⟩)) (fun a => f (e ⟨k, a⟩))) =
        μ.given (x i) (fun a => (f a,q a)) := by
    simp only [given,expect_sub]
    rw [avg (fun a => (x i a,f a)),avg f,given,given,
      μ.H_congr (f:=fun a => ((x i a,f a),q a)) (g:=fun a => (x i a,f a,q a))
        (by simp [and_assoc])]
    ring
  have a := w.p.expect_mono fun k => ((price_iff _ _ _).mp (cost k)).1
  have b := w.p.expect_mono fun k => ((price_iff _ _ _).mp (cost k)).2.1
  have j := w.p.expect_mono fun k => ((price_iff _ _ _).mp (cost k)).2.2
  simp only [expect_sub,expect_add] at a b j
  rw [priv false,avg f,avg (x false)] at a
  rw [priv true,avg f,avg (x true)] at b
  rw [priv false,priv true,avg f,show
    (fun k => (ρ k).H (reports (fun i a => x i (e ⟨k, a⟩)))) =
    (fun k => (ρ k).H (fun a => reports x (e ⟨k, a⟩))) from rfl,avg (reports x)] at j
  rw [price_iff]
  rw [given.eq_def μ f q] at a b j
  exact ⟨by linarith only [a,μ.given_le_H (x false) q],
    by linarith only [b,μ.given_le_H (x true) q],
    by linarith only [j,μ.given_le_H (reports x) q]⟩

end Rati.Condensation.TwoReader.Histogram
