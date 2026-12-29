/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramWords
import Rati.Condensation.BlockLimit

/-!
# One deterministic table for all positive laws on a finite source

The shared record includes the histogram and the label from a
table chosen on that histogram. The error bound uses only the
alphabet size and block length.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E X : Type} [Fintype E]

abbrev Sample (E : Type) (n : ℕ) := Fin n → E
abbrev Label (E : Type) [Fintype E] (n : ℕ) := (Fin n → Labels E) × (E → Fin (n+1))

def allowance (d n : ℕ) :=
  Law.overhead (d*(d+2) + 2*d) (d+2) n + 2 * √((n:ℝ) * ↑(d*(d+2)))

theorem flat (μ : Law E) (n : ℕ) : Function.FactorsThrough (μ.iid n).p (counts n) := by
  intro v w h
  apply log_injOn_pos ((μ.iid n).pos v) ((μ.iid n).pos w)
  change log ((μ.iid n).p.prob v) = log ((μ.iid n).p.prob w)
  rw [Law.iid_apply,Law.iid_apply,
    log_prod (fun i _ => (μ.pos (v i)).ne'),
    log_prod (fun i _ => (μ.pos (w i)).ne'),← counts_sum n v (fun a => log (μ.p a)),
    ← counts_sum n w (fun a => log (μ.p a)),h]

theorem Selects.fit {x : Bool → E → X} {n : ℕ} {f : Sample E n → Fin n → Labels E}
    (h : Selects (counts n) (words n x) f) (μ : Law E) :
    objective (μ.iid n) (words n x) (fun a => (f a,counts n a)) ≤
      n * singleRate μ x + allowance (Fintype.card E) n := by
  obtain ⟨F,_,ν,p,q,size,push,rate⟩ := singleRate_attained x μ
  obtain ⟨r,b,e⟩ := competitor x n push q
  refine (h.global _ (flat μ n) _ b).trans ((add_le_add e
    (mul_le_mul_of_nonneg_left (μ.counts_entropy n) (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  rw [rate,show Fintype.card (Labels E) = Fintype.card E + 2 from Fintype.card_fin _]
  have l : 0 ≤ log (n+1:ℝ) := log_nonneg (by simp)
  have t := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size : (Fintype.card F:ℝ) ≤ _) l
  have u := sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size)
    (Nat.cast_nonneg (α:=ℝ) n))
  simp only [allowance,Law.overhead,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at t u ⊢
  linarith only [t,u]

theorem fit (x : Bool → E → X) (n : ℕ) :
    ∃ f : Sample E n → Fin n → Labels E, ∀ μ : Law E,
      objective (μ.iid n) (words n x) (fun a => (f a,counts n a)) ≤
        n * singleRate μ x + allowance (Fintype.card E) n := by
  obtain ⟨f,h⟩ := select (Fin n → Labels E) (counts n) (words n x)
  exact ⟨f,h.fit⟩

end Rati.Condensation.TwoReader.Histogram
