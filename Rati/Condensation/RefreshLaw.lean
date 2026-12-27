/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.HiddenSample

/-!
# Redrawing selected letters without changing a product law

The auxiliary draws in this argument are a proof device. The
sampler itself will only read the symbols already present.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

variable {E U : Type} [Fintype E] [Fintype U] {μ : Law E} {ν : Law U} {n m k : ℕ}

/-- Restrict a centered test to any set of distinct source positions. -/
theorem on_subword {v : (Fin m → E) → ℝ} (h : OrthogonalBelow μ k v) (j : Fin m ↪ Fin n) :
    OrthogonalBelow μ k (fun w => v (view j w)) := by
  have a : (μ.iid 1).Push μ (fun x => x 0) := by
    classical
    intro y
    have f := expect_letter (fun _ : Fin 1 => μ) 0 (fun e => if e = y then 1 else 0)
    simpa [ProbDist.expect,tensor_const,mass,mul_ite] using f
  let ι (i : Fin m) (_ : Fin 1) := j i
  have b : Injective (uncurry ι) := fun x y w => Prod.ext (j.injective w) (Subsingleton.elim _ _)
  intro A l z u
  obtain ⟨w,e,t⟩ := (IsolatedDraw.zero a).pull_test b u
  have c : (exposed ι 0 A).card ≤ A.card := by simpa using exposed_card (r := 0) (A := A) b
  exact (t v).trans (h (c.trans_lt l) w e)

theorem iid_pair_mean (μ : Law E) (ν : Law U) (g : (Fin n → E × U) → ℝ) :
    ((μ.prod ν).iid n).p.expect g =
    (μ.iid n).p.expect (fun x => (ν.iid n).p.expect (fun y => g (fun i => (x i,y i)))) := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E) (fun _ => U)).symm
  rw [ProbDist.expect,← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [ProbDist.expect,iid_apply,prod_apply,prod_mul_distrib,mul_sum,mul_assoc]
  rfl

structure Refresh (μ : Law E) (ν : Law U) where
  active : E → Bool
  read : E → U
  replace : E → U → E
  stable : ∀ x u, active (replace x u) = active x
  recover : ∀ x u, active x = true → read (replace x u) = u
  same : (μ.prod ν).Push μ (uncurry replace)

namespace Refresh

variable (R : Refresh μ ν)

def redraw (x : Fin n → E) (y : Fin n → U) (i : Fin n) := R.replace (x i) (y i)

theorem redraw_mean (g : (Fin n → E) → ℝ) :
    (μ.iid n).p.expect g =
    (μ.iid n).p.expect (fun x => (ν.iid n).p.expect (fun y => g (R.redraw x y))) := by
  exact ((R.same.iid n).mean g).symm.trans (iid_pair_mean μ ν _)

theorem redraw_uses (x : Fin n → E) {A : Finset (Fin n)} {v : (Fin n → E) → ℝ}
    (t : Uses A v) : Uses A (fun y => v (R.redraw x y)) := by
  exact fun _ _ h => t fun i m => congrArg (R.replace (x i)) (h i m)

theorem redraw_active (x : Fin n → E) (y : Fin n → U) :
    R.active ∘ R.redraw x y = R.active ∘ x :=
  funext fun i => R.stable (x i) (y i)

end Refresh

end Rati.Condensation.Law.Marginal.Table
