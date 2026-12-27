/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ShellSymmetry

/-!
# Exact one-position observations after changing the count distribution
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set Rati.Learning

open Marginal

variable {n m : ℕ} {γ q R : ℝ} {ρ ν : Law Bool} {d : ℕ → ℕ → ℝ}
variable {i : Fin n}

theorem Bounded.conditional (a : Bounded ν n R d) (f : ∀ x, ν.p x = 1 / 2)
    (i : Fin n) (g : Bool → Bool → ℝ) (z : Fin n → Bool) :
    (ν.iid n).p.expect (fun x => weights d z x * g (z i) (x i)) =
      (if z i then g true false else ν.p.expect (g false)) +
      (ν.iid n).p.expect (fun x => weights d z x * if z i ∧ x i then (1:ℝ) else 0) *
        (g true true - g true false) := by
  cases h : z i with
  | false =>
    have l : i ∉ active z := by simp [active,h]
    simp only [Bool.false_eq_true,false_and,↓reduceIte,mul_zero,ProbDist.expect_const,
      zero_mul,add_zero]
    exact (outside f (d (active z).card) l (g false)).trans (by
      change (ν.iid n).p.expect (weights d z) * _ = _
      rw [a.normalized,one_mul])
  | true =>
    have j (x : Fin n → Bool) : weights d z x * g true (x i) =
        weights d z x * g true false + (weights d z x * if x i then (1:ℝ) else 0) *
          (g true true - g true false) := by
      cases x i <;> simp
      ring
    simp only [j,true_and,↓reduceIte,ProbDist.expect_add]
    rw [ProbDist.expect_mul_const,a.normalized,one_mul,ProbDist.expect_mul_const]

theorem Bounded.letter (a : Bounded ν n R d) (f : ∀ x, ν.p x = 1 / 2)
    (e : reward ρ ν n d = n * (ρ.p true * q)) (i : Fin n) (g : Bool → Bool → ℝ) :
    (ρ.iid n).p.expect (fun z =>
      (ν.iid n).p.expect (fun x => weights d z x * g (z i) (x i))) =
      ρ.p true * (q * g true true + (1-q) * g true false) +
      ρ.p false * ((1/2) * g false true + (1/2) * g false false) := by
  have h := expect_letter (fun _ => ρ) i
    (fun y : Bool => if y then g true false else ν.p.expect (g false))
  rw [tensor_const] at h
  have k := success_eq e i
  unfold success at k
  simp only [a.conditional f,ProbDist.expect_add,ProbDist.expect_mul_const,h,k]
  simp [ProbDist.expect,f]
  ring

theorem Bounded.total (a : Bounded ν n R d) (ρ : Law Bool) :
    (ρ.iid n).p.expect (fun z => (ν.iid n).p.expect (weights d z)) = 1 := by
  simp only [a.normalized,ProbDist.expect_const]

end Rati.Condensation.Law.Shell
